/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanConstants
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ExpanderTwelveMaps
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.RowSampleRank
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.XORCircuitToolkit
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Spielman Linear Encoder and Explicit Transpose Circuit

Proves Theorem 7.1 (`log_depth_linear_size_good_code_and_transpose`): for `m₀ = spielmanM0 = 544029`
and every `k : ℕ`, setting `m = 2^k * m₀`, there exists a systematic binary linear encoder
`E = [I_m; P] ∈ (ZMod 2)^{(2m) × m}` of relative minimum distance `≥ spielmanDelta0` such that:

* `E` is computed by a fan-in-2 XOR circuit of size `< 48 * m` and depth `≤ 10 * k`.
* `Eᵀ` is computed by a fan-in-2 XOR circuit of size `< 51 * m` and depth `≤ 10 * k + 1`.

The construction iterates the 12-map unique-neighbor expander from `ExpanderTwelveMaps`, factoring
both the encoder `E` and the adjoint `Pᵀ` into constant-depth stages assembled via wire-folding
composition (`XORCircuitToolkit`).

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.log_depth_linear_size_good_code_and_transpose`:
  Theorem 7.1, linear-size log-depth binary error-correcting encoder together with its explicit
  linear-size log-depth transpose circuit.

## References

* [M. Sipser and D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Block-Matrix and Block-Vector Algebra over `ZMod 2` -/

private def vpair {h c : ℕ} (M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2)) :
    Matrix (Fin (2 * h)) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => if hi : i.val < h then M₁ ⟨i.val, hi⟩ j else M₂ ⟨i.val - h, by omega⟩ j

private def hpair {r h : ℕ} (M₁ M₂ : Matrix (Fin r) (Fin h) (ZMod 2)) :
    Matrix (Fin r) (Fin (2 * h)) (ZMod 2) :=
  Matrix.of fun i j => if hj : j.val < h then M₁ i ⟨j.val, hj⟩ else M₂ i ⟨j.val - h, by omega⟩

private lemma hammingWeight_pos_of_ne_zero {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    1 ≤ hammingWeight v := by
  unfold hammingWeight
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv (funext hno)
  rcases hex with ⟨i, hi⟩
  refine Finset.card_pos.mpr ⟨i, ?_⟩
  simp [hi]

private lemma fin_two_mul_univ_sum {h : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin (2 * h) → β) :
    ∑ i : Fin (2 * h), f i =
      (∑ i : Fin h, f ⟨i.val, by omega⟩) + (∑ i : Fin h, f ⟨h + i.val, by omega⟩) := by
  let e : Fin h ⊕ Fin h ≃ Fin (2 * h) := finSumFinEquiv.trans (finCongr (two_mul h).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => rfl) (Finset.sum_congr rfl fun _ _ => rfl)

private def vecPair {h : ℕ} (u v : Fin h → ZMod 2) : Fin (2 * h) → ZMod 2 :=
  fun i => if hi : i.val < h then u ⟨i.val, hi⟩ else v ⟨i.val - h, by omega⟩

private def vecPairL {h : ℕ} (w : Fin (2 * h) → ZMod 2) : Fin h → ZMod 2 :=
  fun i => w ⟨i.val, by omega⟩

private def vecPairR {h : ℕ} (w : Fin (2 * h) → ZMod 2) : Fin h → ZMod 2 :=
  fun i => w ⟨h + i.val, by omega⟩

private lemma vecPair_eta {h : ℕ} (w : Fin (2 * h) → ZMod 2) :
    vecPair (vecPairL w) (vecPairR w) = w := by
  ext i
  dsimp [vecPair, vecPairL, vecPairR]
  split_ifs with hi
  · rfl
  · congr 1
    ext
    dsimp
    omega

private lemma vecPair_left {h : ℕ} (u v : Fin h → ZMod 2) (i : Fin h) :
    vecPair u v ⟨i.val, by omega⟩ = u i := by
  simp [vecPair, i.isLt]

private lemma vecPair_right {h : ℕ} (u v : Fin h → ZMod 2) (i : Fin h) :
    vecPair u v ⟨h + i.val, by omega⟩ = v i := by
  have hnot : ¬ (h + i.val < h) := by omega
  have hsub : h + i.val - h = i.val := by omega
  simp [vecPair, hnot, hsub]

private lemma hammingWeight_vecPair {h : ℕ} (u v : Fin h → ZMod 2) :
    hammingWeight (vecPair u v) = hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  simp only [Finset.card_filter, fin_two_mul_univ_sum, vecPair_left, vecPair_right]
  convert rfl

private lemma vpair_mulVec {h c : ℕ} (M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2))
    (x : Fin c → ZMod 2) :
    (vpair M₁ M₂).mulVec x = vecPair (M₁.mulVec x) (M₂.mulVec x) := by
  ext i
  dsimp [vecPair, Matrix.mulVec, dotProduct, vpair]
  split_ifs <;> rfl

private lemma hammingWeight_vpair_mulVec {h c : ℕ}
    (M₁ M₂ : Matrix (Fin h) (Fin c) (ZMod 2)) (x : Fin c → ZMod 2) :
    hammingWeight ((vpair M₁ M₂).mulVec x) =
      hammingWeight (M₁.mulVec x) + hammingWeight (M₂.mulVec x) := by
  rw [vpair_mulVec, hammingWeight_vecPair]

private lemma dotProduct_vecPair {h : ℕ} (a b c d : Fin h → ZMod 2) :
    dotProduct (vecPair a b) (vecPair c d) = dotProduct a c + dotProduct b d := by
  simp only [dotProduct, fin_two_mul_univ_sum, vecPair_left, vecPair_right]

private lemma matrix_eq_of_mulVec {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : ∀ x : Fin n → ZMod 2, M₁.mulVec x = M₂.mulVec x) : M₁ = M₂ := by
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

private lemma matrix_eq_transpose_of_dotProduct {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (Q : Matrix (Fin n) (Fin m) (ZMod 2))
    (h : ∀ (u : Fin m → ZMod 2) (x : Fin n → ZMod 2),
      dotProduct u (P.mulVec x) = dotProduct (Q.mulVec u) x) :
    Q = P.transpose := by
  ext j i
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
  simpa [Matrix.mulVec_single, dotProduct_single, single_dotProduct] using h1.symm

private def vecAppend {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    Fin (a + b) → ZMod 2 :=
  fun i => if hi : i.val < a then u ⟨i.val, hi⟩ else v ⟨i.val - a, by omega⟩

private lemma vecAppend_left {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) (i : Fin a) :
    vecAppend u v ⟨i.val, by omega⟩ = u i := by
  simp [vecAppend, i.isLt]

private lemma vecAppend_right {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) (i : Fin b) :
    vecAppend u v ⟨a + i.val, by omega⟩ = v i := by
  have hnot : ¬ (a + i.val < a) := by omega
  have hsub : a + i.val - a = i.val := by omega
  simp [vecAppend, hnot, hsub]

/-! ## Shared Block-Projection, Stacking, and Pair-Addition Circuit Helpers -/

private def projSlice (a b c : ℕ) : Matrix (Fin b) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => if j.val = a + i.val then 1 else 0

private lemma dotProduct_indicator_single {n : ℕ} (k : Fin n) (x : Fin n → ZMod 2) :
    dotProduct (fun j : Fin n => if j.val = k.val then (1 : ZMod 2) else 0) x = x k := by
  unfold dotProduct
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    have : j.val ≠ k.val := fun h => hne (Fin.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma projSlice_mulVec {a b c : ℕ} (hab : a + b ≤ c) (w : Fin c → ZMod 2) :
    (projSlice a b c).mulVec w = fun i : Fin b => w ⟨a + i.val, by omega⟩ := by
  ext i
  exact dotProduct_indicator_single ⟨a + i.val, by omega⟩ w

private lemma projSlice_mulVec_append {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    (projSlice a b (a + b)).mulVec (vecAppend u v) = v := by
  rw [projSlice_mulVec le_rfl]
  exact funext fun i => vecAppend_right u v i

private lemma projSlice_mulVec_pairR {h : ℕ} (u v : Fin h → ZMod 2) :
    (projSlice h h (2 * h)).mulVec (vecPair u v) = v := by
  rw [projSlice_mulVec (by omega)]
  ext i
  exact vecPair_right u v i

private lemma exists_projSlice_circuit {a b c : ℕ} (hab : a + b ≤ c) :
    ∃ C : XORCircuit c, C.Computes (projSlice a b c) ∧ C.size = 0 ∧ C.depth = 0 := by
  refine exists_zeroGateCircuit (projSlice a b c) fun i => ?_
  refine le_trans (hammingWeight_of_supported {⟨a + i.val, by omega⟩} (projSlice a b c i)
    fun j hj => ?_) (by simp)
  have hne : j.val ≠ a + i.val := fun h => hj (Finset.mem_singleton.mpr (Fin.ext h))
  simp [projSlice, hne]

private def stackPrefixId {p q n r : ℕ} (hr : r = p + q)
    (F : Matrix (Fin q) (Fin n) (ZMod 2)) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if hi : i.val < p then (if j.val = i.val then 1 else 0)
    else F ⟨i.val - p, by omega⟩ j

private lemma stackPrefixId_computes {p q n r : ℕ} (hr : r = p + q) (hp : p ≤ n)
    {F : Matrix (Fin q) (Fin n) (ZMod 2)} {C : XORCircuit n} (hC : C.Computes F) :
    C.Computes (stackPrefixId hr F) := by
  refine computes_of_rows_in hC fun i => ?_
  by_cases hi : i.val < p
  · right
    left
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    ext j
    simp [stackPrefixId, hi, Pi.single_apply, Fin.ext_iff]
  · right
    right
    refine ⟨⟨i.val - p, by omega⟩, ?_⟩
    ext j
    simp [stackPrefixId, hi]

private lemma stackPrefixId_mulVec_lt {p q n r : ℕ} (hr : r = p + q) (hp : p ≤ n)
    (F : Matrix (Fin q) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2)
    (i : Fin r) (hi : i.val < p) :
    (stackPrefixId hr F).mulVec x i = x ⟨i.val, by omega⟩ := by
  simpa only [Matrix.mulVec, stackPrefixId, Matrix.of_apply, hi, ↓reduceDIte] using
    dotProduct_indicator_single ⟨i.val, by omega⟩ x

private lemma stackPrefixId_mulVec_ge {p q n r : ℕ} (hr : r = p + q)
    (F : Matrix (Fin q) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2)
    (i : Fin r) (hi : ¬ i.val < p) :
    (stackPrefixId hr F).mulVec x i = F.mulVec x ⟨i.val - p, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, stackPrefixId, Matrix.of_apply, hi, ↓reduceDIte]

private lemma exists_stackPrefixId_slice {p q a b n r : ℕ}
    (hr : r = p + q) (hp : p ≤ n) (hab : a + b ≤ n)
    {F : Matrix (Fin q) (Fin b) (ZMod 2)} {CF : XORCircuit b} (hCF : CF.Computes F) :
    ∃ C : XORCircuit n,
      C.Computes (stackPrefixId hr (F * projSlice a b n)) ∧
      C.size ≤ CF.size ∧ C.depth ≤ CF.depth := by
  obtain ⟨Cp, hCp_comp, hCp_size, hCp_dep⟩ := exists_projSlice_circuit hab
  obtain ⟨C, hC_comp, hC_size, hC_dep⟩ := exists_wireFoldingCompose hCp_comp hCF
  exact ⟨C, stackPrefixId_computes hr hp hC_comp, by omega, by omega⟩

private lemma exists_applyRight_circuit {h : ℕ}
    {F : Matrix (Fin h) (Fin h) (ZMod 2)} {CF : XORCircuit h} (hCF : CF.Computes F) :
    ∃ (M : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) (C : XORCircuit (2 * h)),
      C.Computes M ∧ C.size ≤ CF.size ∧ C.depth ≤ CF.depth ∧
      ∀ u v : Fin h → ZMod 2, M.mulVec (vecPair u v) = vecPair u (F.mulVec v) := by
  let M := stackPrefixId (r := 2 * h) (p := h) (by omega) (F * projSlice h h (2 * h))
  obtain ⟨C, hC_comp, hC_size, hC_dep⟩ :=
    exists_stackPrefixId_slice (r := 2 * h) (p := h) (a := h) (n := 2 * h)
      (by omega) (by omega) (by omega) hCF
  refine ⟨M, C, hC_comp, hC_size, hC_dep, fun u v => ?_⟩
  ext i
  by_cases hi : i.val < h
  · rw [stackPrefixId_mulVec_lt _ (by omega) _ _ i hi]
    simp [vecPair, hi]
  · rw [stackPrefixId_mulVec_ge _ _ _ i hi, ← Matrix.mulVec_mulVec, projSlice_mulVec_pairR]
    simp [vecPair, hi]

private lemma exists_addPair_circuit (h : ℕ) :
    ∃ C : XORCircuit (2 * h),
      C.Computes (hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2))
        (1 : Matrix (Fin h) (Fin h) (ZMod 2))) ∧
      C.size ≤ h ∧ C.depth ≤ 1 := by
  let M := hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) (1 : Matrix (Fin h) (Fin h) (ZMod 2))
  have hrow : ∀ i : Fin h, hammingWeight (M i) ≤ 2 := by
    intro i
    refine le_trans (hammingWeight_of_supported {⟨i.val, by omega⟩, ⟨h + i.val, by omega⟩}
      (M i) fun j hj => ?_) Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
    simp only [M, hpair, Matrix.of_apply, Matrix.one_apply]
    split_ifs with hjlt heq1 heq2
    · exact absurd (congrArg Fin.val heq1).symm hj.1
    · rfl
    · have hval := congrArg Fin.val heq2
      dsimp at hval
      exact absurd (by omega) hj.2
    · rfl
  obtain ⟨C, hcomp, hsize, hdep⟩ := exists_ofSparseMatrix M 1 (fun i => by simpa using hrow i)
  refine ⟨C, hcomp, ?_, hdep⟩
  calc C.size ≤ ∑ i : Fin h, (hammingWeight (M i) - 1) := hsize
    _ ≤ ∑ _i : Fin h, 1 := Finset.sum_le_sum fun i _ => by
          have := hrow i
          omega
    _ = h := by simp

private lemma addPair_mulVec {h : ℕ} (a b : Fin h → ZMod 2) :
    (hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2))
      (1 : Matrix (Fin h) (Fin h) (ZMod 2))).mulVec (vecPair a b) = a + b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, fin_two_mul_univ_sum, hpair, Matrix.of_apply,
    vecPair_left, vecPair_right, Pi.add_apply, Fin.isLt, ↓reduceDIte,
    show ∀ j : Fin h, ¬ (h + j.val < h) from fun _ => by omega,
    show ∀ j : Fin h, (⟨h + j.val - h, by omega⟩ : Fin h) = j from fun j => Fin.ext (by
      dsimp
      omega),
    Matrix.one_apply]
  simp

private lemma exists_transpose_expander_circuit {h : ℕ}
    (M : Matrix (Fin h) (Fin (2 * h)) (ZMod 2))
    (hcol : ∀ v : Fin (2 * h), hammingWeight (M.transpose v) ≤ 12) :
    ∃ C : XORCircuit h, C.Computes M.transpose ∧ C.size ≤ 12 * (2 * h) ∧ C.depth ≤ 4 := by
  have hnnz : matrixNNZ M.transpose ≤ 12 * (2 * h) := by
    rw [← sum_row_hammingWeight_eq_matrixNNZ M.transpose]
    calc ∑ v : Fin (2 * h), hammingWeight (M.transpose v)
        ≤ ∑ _v : Fin (2 * h), 12 := Finset.sum_le_sum fun v _ => hcol v
      _ = 12 * (2 * h) := by simp [mul_comm]
  obtain ⟨C, hcomp, hsize, hdep⟩ :=
    exists_ofSparseMatrix_nnz M.transpose 4 fun v => le_trans (hcol v) (by decide)
  exact ⟨C, hcomp, le_trans hsize hnnz, hdep⟩

/-! ## Recursive Spielman Construction and Headline Theorem 7.1 -/

private noncomputable def pow2m0 : ℕ → ℕ
  | 0 => spielmanM0
  | k + 1 => 2 * pow2m0 k

private lemma pow2m0_eq (k : ℕ) : pow2m0 k = 2 ^ k * spielmanM0 := by
  induction k with
  | zero => simp [pow2m0]
  | succ k ih =>
    simp only [pow2m0, ih, pow_succ]
    ring

private lemma pow2m0_pos (k : ℕ) : 1 ≤ pow2m0 k := by
  rw [pow2m0_eq, spielmanM0_eq]
  exact le_trans Nat.one_le_two_pow (Nat.le_mul_of_pos_right _ (by omega))

private lemma exists_recursive_spielman_code (k : ℕ) :
    let m := pow2m0 k
    ∃ P : Matrix (Fin m) (Fin m) (ZMod 2),
      let E := vpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) P
      (∀ x : Fin m → ZMod 2, x ≠ 0 →
        spielmanDelta0 * (m : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ)) ∧
      (∃ C : XORCircuit m, C.Computes E ∧ C.size < 48 * m ∧ C.depth ≤ 10 * k) ∧
      (∃ CP : XORCircuit m, CP.Computes P.transpose ∧ CP.size < 50 * m ∧ CP.depth ≤ 10 * k) := by
  induction k with
  | zero =>
    have hm_pos : 1 ≤ pow2m0 0 := pow2m0_pos 0
    refine ⟨0, ?_, ?_, ?_⟩
    · intro x hx
      have hwt : 1 ≤ hammingWeight x := hammingWeight_pos_of_ne_zero hx
      rw [hammingWeight_vpair_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
        show hammingWeight (0 : Fin (pow2m0 0) → ZMod 2) = 0 by simp [hammingWeight], add_zero]
      have hle1 : spielmanDelta0 * (pow2m0 0 : ℝ) ≤ 1 := spielmanDelta0_mul_m0_le_one
      have h1le : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast hwt
      linarith
    · refine ⟨emptyCircuit (pow2m0 0), fun i => ?_,
        by simpa [emptyCircuit] using Nat.mul_pos (by decide : 0 < 48) hm_pos,
        by rw [emptyCircuit_depth]⟩
      by_cases hi : i.val < pow2m0 0
      · refine Or.inr ⟨⟨i.val, by simpa [emptyCircuit] using hi⟩, ?_⟩
        rw [wireVec_input _ _ hi]
        ext j
        simp [vpair, hi, Pi.single_apply, Matrix.one_apply, Fin.ext_iff, eq_comm]
      · exact Or.inl (funext fun j => by simp [vpair, hi])
    · exact ⟨emptyCircuit (pow2m0 0), fun _ => Or.inl rfl,
        by simpa [emptyCircuit] using Nat.mul_pos (by decide : 0 < 50) hm_pos,
        by rw [emptyCircuit_depth]⟩
  | succ k ih =>
    dsimp only [pow2m0]
    set h := pow2m0 k
    have hh : 1 ≤ h := pow2m0_pos k
    obtain ⟨Pk, hdist_k, ⟨Ck, hCk_comp, hCk_size, hCk_dep⟩,
      ⟨CPk, hCPk_comp, hCPk_size, hCPk_dep⟩⟩ := ih
    obtain ⟨A, hA_row, hA_col, hA_nnz, hA_wt, hA_exp⟩ := exists_expander_matrix h hh
    obtain ⟨B, hB_row, hB_col, hB_nnz, _, hB_exp⟩ := exists_expander_matrix h hh
    let P : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2) :=
      vpair (Pk * A) (B * vpair A (Pk * A))
    let E := vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) P
    refine ⟨P, ?_, ?_, ?_⟩
    · -- Distance bound for `E`
      intro x hx
      let z := A.mulVec x
      let p := Pk.mulVec z
      let zp := (vpair A (Pk * A)).mulVec x
      have hzp_wt : hammingWeight zp = hammingWeight z + hammingWeight p := by
        simp only [zp, p, z, hammingWeight_vpair_mulVec, ← Matrix.mulVec_mulVec]
      have hE_wt :
          hammingWeight ((vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) P).mulVec x) =
            hammingWeight x + (hammingWeight p + hammingWeight (B.mulVec zp)) := by
        simp only [P, zp, p, z, hammingWeight_vpair_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec]
      change spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤
        (hammingWeight ((vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) P).mulVec x) : ℝ)
      rw [hE_wt]
      by_cases hx_big : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight x : ℝ)
      · exact le_trans hx_big (Nat.cast_le.mpr (by omega))
      push Not at hx_big
      have hx1 : 1 ≤ hammingWeight x := hammingWeight_pos_of_ne_zero hx
      have hαm_pos : 0 < spielmanAlpha * ((2 * h : ℕ) : ℝ) :=
        mul_pos spielmanAlpha_pos (Nat.cast_pos.mpr (by omega))
      have hxα : (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) := by
        unfold spielmanDelta0 at hx_big
        linarith
      have hz_gt : 6 * hammingWeight x < hammingWeight z := hA_exp x hx1 hxα
      have hz_ne : z ≠ 0 := fun hz0 => by
        have : hammingWeight z = 0 := by simp [hz0, hammingWeight]
        omega
      have hzp_dist :
          spielmanDelta0 * (h : ℝ) ≤ (hammingWeight z : ℝ) + (hammingWeight p : ℝ) := by
        have hdk := hdist_k z hz_ne
        rwa [hammingWeight_vpair_mulVec, Matrix.one_mulVec, Nat.cast_add] at hdk
      by_cases hp_big : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight p : ℝ)
      · exact le_trans hp_big (Nat.cast_le.mpr (by omega))
      push Not at hp_big
      have hzpα : (hammingWeight zp : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) := by
        have hz_le : (hammingWeight z : ℝ) ≤ 12 * (hammingWeight x : ℝ) := by
          exact_mod_cast hA_wt x
        have hadd : (hammingWeight zp : ℝ) = (hammingWeight z : ℝ) + (hammingWeight p : ℝ) := by
          exact_mod_cast hzp_wt
        unfold spielmanDelta0 at hx_big hp_big
        linarith
      have hq_gt : 6 * hammingWeight zp < hammingWeight (B.mulVec zp) :=
        hB_exp zp (by omega) hzpα
      have hq_real :
          spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight (B.mulVec zp) : ℝ) := by
        have h1 : 6 * ((hammingWeight z : ℝ) + (hammingWeight p : ℝ)) <
            (hammingWeight (B.mulVec zp) : ℝ) := by
          exact_mod_cast (by omega : 6 * (hammingWeight z + hammingWeight p) <
            hammingWeight (B.mulVec zp))
        have hpos := mul_pos spielmanDelta0_pos (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < h))
        cast_linarith
      exact le_trans hq_real (Nat.cast_le.mpr (by omega))
    · -- Circuit for `E = vpair 1 P` (size `< 48 * (2 * h)`, depth `≤ 10 * (k + 1)`)
      obtain ⟨CA, hCA_comp, hCA_size, hCA_dep⟩ :=
        exists_ofSparseMatrix_nnz A 5 fun r => le_trans (hA_row r) (by decide)
      let M₁ := stackPrefixId (r := 2 * h + h) (p := 2 * h) rfl A
      have hCA_M1 : CA.Computes M₁ := stackPrefixId_computes rfl le_rfl hCA_comp
      have hM1_mv : ∀ x : Fin (2 * h) → ZMod 2, M₁.mulVec x = vecAppend x (A.mulVec x) := by
        intro x
        ext i
        by_cases hi : i.val < 2 * h
        · rw [stackPrefixId_mulVec_lt rfl le_rfl A x i hi]
          simp [vecAppend, hi]
        · rw [stackPrefixId_mulVec_ge rfl A x i hi]
          simp [vecAppend, hi]
      have hCk_Pk : Ck.Computes Pk := computes_of_rows_in hCk_comp fun i =>
        Or.inr <| Or.inr ⟨⟨h + i.val, by omega⟩, funext fun j => by
          simp [vpair, show ¬ (h + i.val < h) by omega, show h + i.val - h = i.val by omega]⟩
      let M₂ := stackPrefixId (r := 2 * h + 2 * h) (p := 2 * h + h) (by omega)
        (Pk * projSlice (2 * h) h (2 * h + h))
      obtain ⟨C2, hC2_M2, hC2_size, hC2_dep⟩ :=
        exists_stackPrefixId_slice (r := 2 * h + 2 * h) (p := 2 * h + h) (a := 2 * h)
          (by omega) le_rfl le_rfl hCk_Pk
      have hM2_mv : ∀ (x : Fin (2 * h) → ZMod 2) (z : Fin h → ZMod 2),
          M₂.mulVec (vecAppend x z) = vecAppend x (vecPair z (Pk.mulVec z)) := by
        intro x z
        ext i
        by_cases hi' : i.val < 2 * h + h
        · rw [stackPrefixId_mulVec_lt _ le_rfl _ _ i hi']
          by_cases hi : i.val < 2 * h
          · simp [vecAppend, hi]
          · simp [vecAppend, vecPair, hi, show i.val - 2 * h < h by omega]
        · rw [stackPrefixId_mulVec_ge _ _ _ i hi', ← Matrix.mulVec_mulVec,
            projSlice_mulVec_append]
          have hidx : (⟨i.val - (2 * h + h), by omega⟩ : Fin h) =
              ⟨i.val - 2 * h - h, by omega⟩ := Fin.ext (by
            dsimp
            omega)
          simp only [vecAppend, vecPair, show ¬ i.val < 2 * h by omega,
            show ¬ i.val - 2 * h < h by omega, ↓reduceDIte, hidx]
      obtain ⟨CB, hCB_comp, hCB_size, hCB_dep⟩ :=
        exists_ofSparseMatrix_nnz B 5 fun r => le_trans (hB_row r) (by decide)
      obtain ⟨Cpzp, hCpzp_comp, hCpzp_size, hCpzp_dep⟩ :=
        exists_projSlice_circuit (a := 2 * h) (b := 2 * h) (c := 2 * h + 2 * h) le_rfl
      obtain ⟨C3, hC3_comp, hC3_size, hC3_dep⟩ := exists_wireFoldingCompose hCpzp_comp hCB_comp
      let M₃ : Matrix (Fin (2 * (2 * h))) (Fin (2 * h + 2 * h)) (ZMod 2) :=
        Matrix.of fun i j =>
          if hi : i.val < 2 * h then (if j.val = i.val then 1 else 0)
          else if hi2 : i.val < 3 * h then (if j.val = i.val + h then 1 else 0)
          else (B * projSlice (2 * h) (2 * h) (2 * h + 2 * h)) ⟨i.val - 3 * h, by omega⟩ j
      have hC3_M3 : C3.Computes M₃ := computes_of_rows_in hC3_comp fun i => by
        by_cases hi : i.val < 2 * h
        · exact Or.inr <| Or.inl ⟨⟨i.val, by omega⟩, funext fun j => by
            simp [M₃, hi, Pi.single_apply, Fin.ext_iff]⟩
        · by_cases hi2 : i.val < 3 * h
          · exact Or.inr <| Or.inl ⟨⟨i.val + h, by omega⟩, funext fun j => by
              simp [M₃, hi, hi2, Pi.single_apply, Fin.ext_iff]⟩
          · exact Or.inr <| Or.inr ⟨⟨i.val - 3 * h, by omega⟩, funext fun j => by
              simp [M₃, hi, hi2]⟩
      have hM3_mv : ∀ (x : Fin (2 * h) → ZMod 2) (z p : Fin h → ZMod 2),
          M₃.mulVec (vecAppend x (vecPair z p)) =
            vecPair x (vecPair p (B.mulVec (vecPair z p))) := by
        intro x z p
        ext i
        by_cases hi : i.val < 2 * h
        · simpa [Matrix.mulVec, M₃, vecPair, hi, vecAppend_left x (vecPair z p) ⟨i.val, hi⟩] using
            dotProduct_indicator_single ⟨i.val, by omega⟩ (vecAppend x (vecPair z p))
        · by_cases hi2 : i.val < 3 * h
          · have hsub : i.val - 2 * h < h := by omega
            have h1 :=
              dotProduct_indicator_single ⟨i.val + h, by omega⟩ (vecAppend x (vecPair z p))
            have hv : vecAppend x (vecPair z p) ⟨i.val + h, by omega⟩ =
                p ⟨i.val - 2 * h, hsub⟩ := by
              rw [show (⟨i.val + h, by omega⟩ : Fin (2 * h + 2 * h)) =
                  ⟨2 * h + (⟨h + (i.val - 2 * h), by omega⟩ : Fin (2 * h)).val, by omega⟩ from
                Fin.ext (by
                  dsimp
                  omega),
                vecAppend_right, vecPair_right z p ⟨i.val - 2 * h, hsub⟩]
            simpa [Matrix.mulVec, M₃, vecPair, hi, hi2, hsub, hv] using h1
          · have hmv : ((B * projSlice (2 * h) (2 * h) (2 * h + 2 * h)).mulVec
                (vecAppend x (vecPair z p))) ⟨i.val - 3 * h, by omega⟩ =
                B.mulVec (vecPair z p) ⟨i.val - 3 * h, by omega⟩ := by
              rw [← Matrix.mulVec_mulVec, projSlice_mulVec_append]
            have hidx : (⟨i.val - 3 * h, by omega⟩ : Fin h) =
                ⟨i.val - 2 * h - h, by omega⟩ := Fin.ext (by
              dsimp
              omega)
            simp only [Matrix.mulVec, dotProduct, M₃, Matrix.of_apply, vecPair,
              hi, hi2, show ¬ (i.val - 2 * h < h) by omega, ↓reduceDIte]
            rw [← hidx]
            exact hmv
      have hprod_eq : M₃ * (M₂ * M₁) = E := matrix_eq_of_mulVec _ _ fun x => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM1_mv, hM2_mv, hM3_mv]
        simp only [E, P, vpair_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      obtain ⟨C12, hC12_comp, hC12_size, hC12_dep⟩ := exists_wireFoldingCompose hCA_M1 hC2_M2
      obtain ⟨C123, hC123_comp, hC123_size, hC123_dep⟩ := exists_wireFoldingCompose hC12_comp hC3_M3
      rw [hprod_eq] at hC123_comp
      exact ⟨C123, hC123_comp, by omega, by omega⟩
    · -- Circuit for `Pᵀ` (size `< 50 * (2 * h)`, depth `≤ 10 * (k + 1)`)
      obtain ⟨CBT, hCBT_comp, hCBT_size, hCBT_dep⟩ := exists_transpose_expander_circuit B hB_col
      let T₁ := stackPrefixId (r := h + 2 * h) (p := h) rfl
        (B.transpose * projSlice h h (2 * h))
      obtain ⟨CT1, hCT1_T1, hCT1_size, hCT1_dep⟩ :=
        exists_stackPrefixId_slice (r := h + 2 * h) (p := h) (a := h) (n := 2 * h)
          rfl (by omega) (by omega) hCBT_comp
      have hT1_mv : ∀ (up uq : Fin h → ZMod 2),
          T₁.mulVec (vecPair up uq) = vecAppend up (B.transpose.mulVec uq) := by
        intro up uq
        ext i
        by_cases hi : i.val < h
        · rw [stackPrefixId_mulVec_lt _ (by omega) _ _ i hi]
          simp [vecPair, vecAppend, hi]
        · rw [stackPrefixId_mulVec_ge _ _ _ i hi, ← Matrix.mulVec_mulVec, projSlice_mulVec_pairR]
          simp [vecAppend, hi]
      let T₂ : Matrix (Fin (2 * h)) (Fin (h + 2 * h)) (ZMod 2) :=
        Matrix.of fun i j =>
          if i.val < h then (if j.val = h + i.val then 1 else 0)
          else if j.val = i.val - h ∨ j.val = 2 * h + (i.val - h) then 1 else 0
      have hT2_row : ∀ i : Fin (2 * h), hammingWeight (T₂ i) ≤ if i.val < h then 1 else 2 := by
        intro i
        by_cases hi : i.val < h
        · simp only [hi, ↓reduceIte]
          refine le_trans (hammingWeight_of_supported {⟨h + i.val, by omega⟩} (T₂ i) fun j hj => ?_)
            (by simp)
          have hne : j.val ≠ h + i.val := fun h => hj (Finset.mem_singleton.mpr (Fin.ext h))
          simp [T₂, hi, hne]
        · simp only [hi, ↓reduceIte]
          refine le_trans (hammingWeight_of_supported
            {⟨i.val - h, by omega⟩, ⟨2 * h + (i.val - h), by omega⟩} (T₂ i) fun j hj => ?_)
            Finset.card_le_two
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
          simp [T₂, hi, hj.1, hj.2]
      obtain ⟨CT2, hCT2_comp, hCT2_size_raw, hCT2_dep⟩ :=
        exists_ofSparseMatrix T₂ 1 fun i => le_trans (hT2_row i) (by split_ifs <;> decide)
      have hCT2_size : CT2.size ≤ h := by
        calc CT2.size ≤ ∑ i : Fin (2 * h), (hammingWeight (T₂ i) - 1) := hCT2_size_raw
          _ ≤ ∑ i : Fin (2 * h), (if i.val < h then 0 else 1) :=
              Finset.sum_le_sum fun i _ => by
                have := hT2_row i
                split_ifs at this ⊢ <;> omega
          _ = h := by
              rw [fin_two_mul_univ_sum]
              simp [show ∀ i : Fin h, ¬ (h + i.val < h) from fun _ => by omega]
      have hT2_mv : ∀ (up wz wp : Fin h → ZMod 2),
          T₂.mulVec (vecAppend up (vecPair wz wp)) = vecPair wz (up + wp) := by
        intro up wz wp
        ext i
        by_cases hi : i.val < h
        · have hv := dotProduct_indicator_single ⟨h + i.val, by omega⟩
            (vecAppend up (vecPair wz wp))
          have hidx : vecAppend up (vecPair wz wp) ⟨h + i.val, by omega⟩ = wz ⟨i.val, hi⟩ := by
            rw [show (⟨h + i.val, by omega⟩ : Fin (h + 2 * h)) =
                ⟨h + (⟨i.val, by omega⟩ : Fin (2 * h)).val, by omega⟩ from rfl,
              vecAppend_right, vecPair_left wz wp ⟨i.val, hi⟩]
          simpa [Matrix.mulVec, T₂, vecPair, hi, hidx] using hv
        · let r : Fin h := ⟨i.val - h, by omega⟩
          let j1 : Fin (h + 2 * h) := ⟨r.val, by omega⟩
          let j2 : Fin (h + 2 * h) := ⟨h + (⟨h + r.val, by omega⟩ : Fin (2 * h)).val, by omega⟩
          have hsplit : ∀ j : Fin (h + 2 * h),
              (if j.val = i.val - h ∨ j.val = 2 * h + (i.val - h) then (1 : ZMod 2) else 0) *
                vecAppend up (vecPair wz wp) j =
              (if j.val = j1.val then 1 else 0) * vecAppend up (vecPair wz wp) j +
              (if j.val = j2.val then 1 else 0) * vecAppend up (vecPair wz wp) j := by
            intro j
            have hj1 : j1.val = i.val - h := rfl
            have hj2 : j2.val = 2 * h + (i.val - h) := by
              dsimp [j2, r]
              omega
            rw [hj1, hj2]
            have hh0 : h ≠ 0 := by omega
            by_cases h1 : j.val = i.val - h
            · simp [h1, hh0]
            · by_cases h2 : j.val = 2 * h + (i.val - h) <;> simp [h1, h2, hh0]
          simp only [Matrix.mulVec, dotProduct, T₂, Matrix.of_apply, vecPair, hi, ↓reduceIte,
            ↓reduceDIte, Pi.add_apply, hsplit, Finset.sum_add_distrib]
          rw [show (∑ j : Fin (h + 2 * h),
                (if j.val = j1.val then (1 : ZMod 2) else 0) * vecAppend up (vecPair wz wp) j) =
              up r from (dotProduct_indicator_single j1 _).trans (vecAppend_left up _ r),
            show (∑ j : Fin (h + 2 * h),
                (if j.val = j2.val then (1 : ZMod 2) else 0) * vecAppend up (vecPair wz wp) j) =
              wp r from (dotProduct_indicator_single j2 _).trans
                ((vecAppend_right up _ _).trans (vecPair_right wz wp r))]
      obtain ⟨T₃, CT3, hCT3_T3, hCT3_size, hCT3_dep, hT3_mv⟩ :=
        exists_applyRight_circuit hCPk_comp
      let T₄ := hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) (1 : Matrix (Fin h) (Fin h) (ZMod 2))
      obtain ⟨CT4, hCT4_comp, hCT4_size, hCT4_dep⟩ := exists_addPair_circuit h
      obtain ⟨CT5, hCT5_comp, hCT5_size, hCT5_dep⟩ := exists_transpose_expander_circuit A hA_col
      have hT_eq : A.transpose * (T₄ * (T₃ * (T₂ * T₁))) = P.transpose :=
        matrix_eq_transpose_of_dotProduct P _ fun u x => by
          let up := vecPairL u
          let uq := vecPairR u
          have hu : u = vecPair up uq := (vecPair_eta u).symm
          let wz := vecPairL (B.transpose.mulVec uq)
          let wp := vecPairR (B.transpose.mulVec uq)
          have hBw : B.transpose.mulVec uq = vecPair wz wp := (vecPair_eta _).symm
          have hQ : (A.transpose * (T₄ * (T₃ * (T₂ * T₁)))).mulVec u =
              A.transpose.mulVec (wz + Pk.transpose.mulVec (up + wp)) := by
            rw [hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec, hT1_mv, hBw, hT2_mv, hT3_mv, addPair_mulVec]
          rw [hQ, hu]
          let z := A.mulVec x
          have hPx : P.mulVec x = vecPair (Pk.mulVec z) (B.mulVec (vecPair z (Pk.mulVec z))) := by
            simp only [P, z, vpair_mulVec, ← Matrix.mulVec_mulVec]
          rw [hPx, dotProduct_vecPair, Matrix.dotProduct_mulVec uq B, ← Matrix.mulVec_transpose,
            hBw, dotProduct_vecPair, Matrix.mulVec_transpose A, ← Matrix.dotProduct_mulVec,
            add_dotProduct, Matrix.mulVec_transpose Pk, ← Matrix.dotProduct_mulVec, add_dotProduct]
          ring
      obtain ⟨C12, h12c, h12s, h12d⟩ := exists_wireFoldingCompose hCT1_T1 hCT2_comp
      obtain ⟨C123, h123c, h123s, h123d⟩ := exists_wireFoldingCompose h12c hCT3_T3
      obtain ⟨C1234, h1234c, h1234s, h1234d⟩ := exists_wireFoldingCompose h123c hCT4_comp
      obtain ⟨C12345, h12345c, h12345s, h12345d⟩ := exists_wireFoldingCompose h1234c hCT5_comp
      rw [hT_eq] at h12345c
      exact ⟨C12345, h12345c, by omega, by omega⟩

/-- **Theorem 7.1 (Log-Depth Linear-Size Good Binary Code and Explicit Recursive Transpose):**
With `m₀ = spielmanM0 = 544029` and `δ₀ = spielmanDelta0`, for every `k : ℕ` and `m = 2^k * m₀`,
there exists a linear encoder `E ∈ F_2^{(2m) × m}` of minimum distance `≥ δ₀ m` such that `E` has
a fan-in-2 XOR circuit of size `< 48 m` and depth `≤ 10 k`, and `Eᵀ` has a fan-in-2 XOR circuit of
size `< 51 m` and depth `≤ 10 k + 1`. -/
theorem log_depth_linear_size_good_code_and_transpose (k : ℕ) :
    let m := 2 ^ k * spielmanM0
    spielmanM0 = 544029 ∧
      ∃ E : Matrix (Fin (2 * m)) (Fin m) (ZMod 2),
        (∀ x : Fin m → ZMod 2, x ≠ 0 →
          spielmanDelta0 * (m : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ)) ∧
        (∃ C : XORCircuit m, C.Computes E ∧ C.size < 48 * m ∧ C.depth ≤ 10 * k) ∧
        (∃ CT : XORCircuit (2 * m),
          CT.Computes E.transpose ∧ CT.size < 51 * m ∧ CT.depth ≤ 10 * k + 1) := by
  dsimp only
  rw [← pow2m0_eq k]
  refine ⟨spielmanM0_eq, ?_⟩
  let m := pow2m0 k
  obtain ⟨P, hdist, ⟨C, hC_comp, hC_size, hC_dep⟩, ⟨CP, hCP_comp, hCP_size, hCP_dep⟩⟩ :=
    exists_recursive_spielman_code k
  let E := vpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) P
  refine ⟨E, hdist, ⟨C, hC_comp, hC_size, hC_dep⟩, ?_⟩
  obtain ⟨U₁, CU1, hCU1_U1, hCU1_size, hCU1_dep, hU1_mv⟩ := exists_applyRight_circuit hCP_comp
  let U₂ := hpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (1 : Matrix (Fin m) (Fin m) (ZMod 2))
  obtain ⟨CU2, hCU2_comp, hCU2_size, hCU2_dep⟩ := exists_addPair_circuit m
  have hU_eq : U₂ * U₁ = E.transpose := by
    refine matrix_eq_transpose_of_dotProduct E _ fun u x => ?_
    have hu : u = vecPair (vecPairL u) (vecPairR u) := (vecPair_eta u).symm
    rw [hu, ← Matrix.mulVec_mulVec, hU1_mv, addPair_mulVec]
    dsimp only [E]
    rw [vpair_mulVec, Matrix.one_mulVec, dotProduct_vecPair, add_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  obtain ⟨CT, hCT_comp, hCT_size, hCT_dep⟩ := exists_wireFoldingCompose hCU1_U1 hCU2_comp
  rw [hU_eq] at hCT_comp
  exact ⟨CT, hCT_comp, by omega, by omega⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
