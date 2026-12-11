/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanConstants
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.XORCircuitToolkit
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ExpanderTwelveMaps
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

* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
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

private lemma hammingWeight_le_card_of_subset {n : ℕ} (v : Fin n → ZMod 2)
    (S : Finset (Fin n)) (h : ∀ j : Fin n, v j ≠ 0 → j ∈ S) :
    hammingWeight v ≤ S.card := by
  unfold hammingWeight
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact h j hj

private lemma hammingWeight_zero {n : ℕ} : hammingWeight (0 : Fin n → ZMod 2) = 0 := by
  unfold hammingWeight
  simp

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
  let eL : Fin h ↪ Fin (2 * h) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ hab => Fin.ext (congrArg (Fin.val : Fin (2 * h) → ℕ) hab)⟩
  let eR : Fin h ↪ Fin (2 * h) :=
    ⟨fun i => ⟨h + i.val, by omega⟩,
      fun _ _ hab => Fin.ext (by
        have hval := congrArg (Fin.val : Fin (2 * h) → ℕ) hab
        dsimp at hval
        omega)⟩
  have hsplit : (Finset.univ : Finset (Fin (2 * h))) =
      (Finset.univ : Finset (Fin h)).map eL ∪ (Finset.univ : Finset (Fin h)).map eR := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    by_cases hi : i.val < h
    · left
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · right
      refine ⟨⟨i.val - h, by omega⟩, Fin.ext ?_⟩
      change h + (i.val - h) = i.val
      omega
  have hdisj : Disjoint ((Finset.univ : Finset (Fin h)).map eL)
      ((Finset.univ : Finset (Fin h)).map eR) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_map] at hi1 hi2
    rcases hi1 with ⟨x, _, rfl⟩
    rcases hi2 with ⟨y, _, heq⟩
    have := congrArg (Fin.val : Fin (2 * h) → ℕ) heq
    change h + y.val = x.val at this
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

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

private lemma dotProduct_mulVec_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (u : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    dotProduct u (M.mulVec x) = dotProduct (M.transpose.mulVec u) x := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma matrix_eq_transpose_of_dotProduct {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) (ZMod 2)) (Q : Matrix (Fin n) (Fin m) (ZMod 2))
    (h : ∀ (u : Fin m → ZMod 2) (x : Fin n → ZMod 2),
      dotProduct u (P.mulVec x) = dotProduct (Q.mulVec u) x) :
    Q = P.transpose := by
  ext j i
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [dotProduct_mulVec_transpose] at h1
  simpa [Matrix.mulVec_single, dotProduct_single, single_dotProduct] using h1.symm

private def vecAppend {a b : ℕ} (u : Fin a → ZMod 2) (v : Fin b → ZMod 2) :
    Fin (a + b) → ZMod 2 :=
  fun i => if hi : i.val < a then u ⟨i.val, hi⟩ else v ⟨i.val - a, by omega⟩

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
  rw [projSlice_mulVec (le_refl _)]
  ext i
  have hnot : ¬ (a + i.val < a) := by omega
  have hsub : a + i.val - a = i.val := by omega
  simp [vecAppend, hnot, hsub]

private lemma projSlice_mulVec_pairR {h : ℕ} (u v : Fin h → ZMod 2) :
    (projSlice h h (2 * h)).mulVec (vecPair u v) = v := by
  rw [projSlice_mulVec (by omega)]
  ext i
  exact vecPair_right u v i

private lemma exists_projSlice_circuit {a b c : ℕ} (hab : a + b ≤ c) :
    ∃ C : XORCircuit c, C.Computes (projSlice a b c) ∧ C.size = 0 ∧ C.depth = 0 := by
  refine exists_zeroGateCircuit (projSlice a b c) fun i => ?_
  refine le_trans (hammingWeight_le_card_of_subset (projSlice a b c i)
    {⟨a + i.val, by omega⟩} ?_) (by simp)
  intro j hne
  simp only [projSlice, Matrix.of_apply] at hne
  split_ifs at hne with hjeq
  · simp [Fin.ext_iff, hjeq]
  · exact absurd rfl hne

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
    refine le_trans (hammingWeight_le_card_of_subset (M i)
      {⟨i.val, by omega⟩, ⟨h + i.val, by omega⟩} ?_) Finset.card_le_two
    intro j hne
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    simp only [M, hpair, Matrix.of_apply, Matrix.one_apply] at hne
    split_ifs at hne with hjlt heq1 heq2
    · left
      exact (congrArg Fin.val heq1).symm
    · exact absurd rfl hne
    · right
      have hval := congrArg Fin.val heq2
      dsimp at hval
      omega
    · exact absurd rfl hne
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
  simp only [Matrix.mulVec, dotProduct, hpair, Matrix.of_apply, Matrix.one_apply, Pi.add_apply]
  let j1 : Fin (2 * h) := ⟨i.val, by omega⟩
  let j2 : Fin (2 * h) := ⟨h + i.val, by omega⟩
  have hne12 : j1 ≠ j2 := fun heq => by
    have hval := congrArg Fin.val heq
    dsimp [j1, j2] at hval
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin (2 * h))))]
  · rw [Finset.sum_pair hne12]
    have h1 : j1.val < h := by
      dsimp [j1]
      omega
    have h2 : ¬ (j2.val < h) := by
      dsimp [j2]
      omega
    simp [j1, j2, vecPair, h1, h2]
  · intro j _ hjnot
    split_ifs with hjlt heq1 heq2
    · exact absurd (Finset.mem_insert.mpr
        (Or.inl (show j = j1 from Fin.ext (congrArg Fin.val heq1).symm))) hjnot
    · simp
    · have hjval : j.val = h + i.val := by
        have hval := congrArg Fin.val heq2
        dsimp at hval
        omega
      exact absurd
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hjval)))) hjnot
    · simp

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

private def spielmanStepP {h : ℕ} (Pk : Matrix (Fin h) (Fin h) (ZMod 2))
    (A B : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)) :
    Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2) :=
  vpair (Pk * A) (B * vpair A (Pk * A))

private lemma exists_recursive_spielman_code_base :
    let m := pow2m0 0
    ∃ P : Matrix (Fin m) (Fin m) (ZMod 2),
      let E := vpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) P
      (∀ x : Fin m → ZMod 2, x ≠ 0 →
        spielmanDelta0 * (m : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ)) ∧
      (∃ C : XORCircuit m, C.Computes E ∧ C.size < 48 * m ∧ C.depth ≤ 0) ∧
      (∃ CP : XORCircuit m, CP.Computes P.transpose ∧ CP.size < 50 * m ∧ CP.depth ≤ 0) := by
  have hm_pos : 1 ≤ pow2m0 0 := pow2m0_pos 0
  refine ⟨0, ?_, ?_, ?_⟩
  · intro x hx
    have hwt : 1 ≤ hammingWeight x := hammingWeight_pos_of_ne_zero hx
    rw [hammingWeight_vpair_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, hammingWeight_zero,
      add_zero]
    have hle1 : spielmanDelta0 * (pow2m0 0 : ℝ) ≤ 1 := spielmanDelta0_mul_m0_le_one
    have h1le : (1 : ℝ) ≤ (hammingWeight x : ℝ) := by exact_mod_cast hwt
    linarith
  · refine ⟨emptyCircuit (pow2m0 0), ?_, ?_, by rw [emptyCircuit_depth]⟩
    · intro i
      by_cases hi : i.val < pow2m0 0
      · right
        refine ⟨⟨i.val, by
          dsimp [emptyCircuit]
          omega⟩, ?_⟩
        rw [wireVec_input _ _ hi]
        ext j
        simp [vpair, hi, Pi.single_apply, Matrix.one_apply, Fin.ext_iff, eq_comm]
      · left
        ext j
        simp [vpair, hi]
    · dsimp [emptyCircuit]
      omega
  · refine ⟨emptyCircuit (pow2m0 0), ?_, ?_, by rw [emptyCircuit_depth]⟩
    · intro i
      left
      ext j
      simp
    · dsimp [emptyCircuit]
      omega

private lemma spielmanStep_distance {h : ℕ} (hh : 1 ≤ h)
    {Pk : Matrix (Fin h) (Fin h) (ZMod 2)}
    {A B : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)}
    (hdist_k : ∀ z : Fin h → ZMod 2, z ≠ 0 →
      spielmanDelta0 * (h : ℝ) ≤
        (hammingWeight ((vpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) Pk).mulVec z) : ℝ))
    (hA_wt : ∀ x : Fin (2 * h) → ZMod 2, hammingWeight (A.mulVec x) ≤ 12 * hammingWeight x)
    (hA_exp : ∀ x : Fin (2 * h) → ZMod 2,
      1 ≤ hammingWeight x → (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) →
      6 * hammingWeight x < hammingWeight (A.mulVec x))
    (hB_exp : ∀ x : Fin (2 * h) → ZMod 2,
      1 ≤ hammingWeight x → (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) →
      6 * hammingWeight x < hammingWeight (B.mulVec x)) :
    let E := vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) (spielmanStepP Pk A B)
    ∀ x : Fin (2 * h) → ZMod 2, x ≠ 0 →
      spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ) := by
  intro E x hx
  have hE_wt : hammingWeight (E.mulVec x) =
      hammingWeight x + (hammingWeight ((Pk * A).mulVec x) +
        hammingWeight ((B * vpair A (Pk * A)).mulVec x)) := by
    dsimp only [E, spielmanStepP]
    rw [hammingWeight_vpair_mulVec, Matrix.one_mulVec, hammingWeight_vpair_mulVec]
  by_cases hx_big : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight x : ℝ)
  · exact le_trans hx_big (Nat.cast_le.mpr (by omega))
  push Not at hx_big
  have hx1 : 1 ≤ hammingWeight x := hammingWeight_pos_of_ne_zero hx
  have hm_pos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαm_pos : 0 < spielmanAlpha * ((2 * h : ℕ) : ℝ) := mul_pos spielmanAlpha_pos hm_pos
  have hxα : (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) := by
    unfold spielmanDelta0 at hx_big
    linarith
  let z := A.mulVec x
  have hz_gt : 6 * hammingWeight x < hammingWeight z := hA_exp x hx1 hxα
  have hz_ne : z ≠ 0 := fun hz0 => by
    have h0 : hammingWeight z = 0 := hz0 ▸ hammingWeight_zero
    omega
  let p := Pk.mulVec z
  have hp_eq : (Pk * A).mulVec x = p := (Matrix.mulVec_mulVec x Pk A).symm
  have hzp_dist : spielmanDelta0 * (h : ℝ) ≤ (hammingWeight z : ℝ) + (hammingWeight p : ℝ) := by
    have hdk := hdist_k z hz_ne
    rwa [hammingWeight_vpair_mulVec, Matrix.one_mulVec, Nat.cast_add] at hdk
  by_cases hp_big : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight p : ℝ)
  · exact le_trans hp_big (Nat.cast_le.mpr (by
      rw [hE_wt, hp_eq]
      omega))
  push Not at hp_big
  let zp := (vpair A (Pk * A)).mulVec x
  have hzp_wt : hammingWeight zp = hammingWeight z + hammingWeight p := by
    dsimp only [zp]
    rw [hammingWeight_vpair_mulVec, hp_eq]
  have hzpα : (hammingWeight zp : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) := by
    have hz_le : (hammingWeight z : ℝ) ≤ 12 * (hammingWeight x : ℝ) := by exact_mod_cast hA_wt x
    have hadd : (hammingWeight zp : ℝ) = (hammingWeight z : ℝ) + (hammingWeight p : ℝ) := by
      exact_mod_cast hzp_wt
    unfold spielmanDelta0 at hx_big hp_big
    linarith
  have hq_gt : 6 * hammingWeight zp < hammingWeight (B.mulVec zp) := hB_exp zp (by omega) hzpα
  have hq_eq : (B * vpair A (Pk * A)).mulVec x = B.mulVec zp :=
    (Matrix.mulVec_mulVec x B (vpair A (Pk * A))).symm
  have hq_real : spielmanDelta0 * ((2 * h : ℕ) : ℝ) ≤ (hammingWeight (B.mulVec zp) : ℝ) := by
    have h1 : 6 * ((hammingWeight z : ℝ) + (hammingWeight p : ℝ)) <
        (hammingWeight (B.mulVec zp) : ℝ) := by
      exact_mod_cast (by omega : 6 * (hammingWeight z + hammingWeight p) <
        hammingWeight (B.mulVec zp))
    have hpos := mul_pos spielmanDelta0_pos (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < h))
    push_cast
    linarith
  exact le_trans hq_real (Nat.cast_le.mpr (by
    rw [hE_wt, hq_eq]
    omega))

private def spielmanStage3Matrix {h : ℕ} (B : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)) :
    Matrix (Fin (2 * (2 * h))) (Fin (2 * h + 2 * h)) (ZMod 2) :=
  Matrix.of fun i j =>
    if hi : i.val < 2 * h then (if j.val = i.val then 1 else 0)
    else if hi2 : i.val < 3 * h then (if j.val = i.val + h then 1 else 0)
    else (B * projSlice (2 * h) (2 * h) (2 * h + 2 * h)) ⟨i.val - 3 * h, by omega⟩ j

private lemma exists_spielmanStage3_circuit {h : ℕ}
    (B : Matrix (Fin h) (Fin (2 * h)) (ZMod 2))
    (hB_row : ∀ r : Fin h, hammingWeight (B r) ≤ 24) :
    ∃ C3 : XORCircuit (2 * h + 2 * h),
      C3.Computes (spielmanStage3Matrix B) ∧
      C3.size ≤ matrixNNZ B ∧ C3.depth ≤ 5 ∧
      ∀ (x : Fin (2 * h) → ZMod 2) (z p : Fin h → ZMod 2),
        (spielmanStage3Matrix B).mulVec (vecAppend x (vecPair z p)) =
          vecPair x (vecPair p (B.mulVec (vecPair z p))) := by
  obtain ⟨CB, hCB_comp, hCB_size, hCB_dep⟩ :=
    exists_ofSparseMatrix_nnz B 5 fun r => le_trans (hB_row r) (by decide)
  obtain ⟨Cpzp, hCpzp_comp, hCpzp_size, hCpzp_dep⟩ :=
    exists_projSlice_circuit (a := 2 * h) (b := 2 * h) (c := 2 * h + 2 * h) le_rfl
  obtain ⟨C3, hC3_comp, hC3_size, hC3_dep⟩ := exists_wireFoldingCompose hCpzp_comp hCB_comp
  refine ⟨C3, ?_, by omega, by omega, ?_⟩
  · refine computes_of_rows_in hC3_comp fun i => ?_
    by_cases hi : i.val < 2 * h
    · right
      left
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      ext j
      simp [spielmanStage3Matrix, hi, Pi.single_apply, Fin.ext_iff]
    · by_cases hi2 : i.val < 3 * h
      · right
        left
        refine ⟨⟨i.val + h, by omega⟩, ?_⟩
        ext j
        simp [spielmanStage3Matrix, hi, hi2, Pi.single_apply, Fin.ext_iff]
      · right
        right
        refine ⟨⟨i.val - 3 * h, by omega⟩, ?_⟩
        ext j
        simp [spielmanStage3Matrix, hi, hi2]
  · intro x z p
    ext i
    by_cases hi : i.val < 2 * h
    · have h1 := dotProduct_indicator_single ⟨i.val, by omega⟩ (vecAppend x (vecPair z p))
      simpa [Matrix.mulVec, spielmanStage3Matrix, vecPair, vecAppend, hi] using h1
    · by_cases hi2 : i.val < 3 * h
      · have hsub : i.val - 2 * h < h := by omega
        have h1 := dotProduct_indicator_single ⟨i.val + h, by omega⟩ (vecAppend x (vecPair z p))
        have hnot1 : ¬ (i.val + h < 2 * h) := by omega
        have hnot2 : ¬ (i.val + h - 2 * h < h) := by omega
        have heq : (⟨i.val + h - 2 * h - h, by omega⟩ : Fin h) = ⟨i.val - 2 * h, hsub⟩ :=
          Fin.ext (by
            dsimp
            omega)
        simpa [Matrix.mulVec, spielmanStage3Matrix, vecPair, vecAppend, hi, hi2, hsub, hnot1,
          hnot2, heq] using h1
      · have hsub_not : ¬ (i.val - 2 * h < h) := by omega
        have hmv : ((B * projSlice (2 * h) (2 * h) (2 * h + 2 * h)).mulVec
            (vecAppend x (vecPair z p))) ⟨i.val - 3 * h, by omega⟩ =
            B.mulVec (vecPair z p) ⟨i.val - 3 * h, by omega⟩ := by
          rw [← Matrix.mulVec_mulVec, projSlice_mulVec_append]
        have hidx : (⟨i.val - 3 * h, by omega⟩ : Fin h) =
            ⟨i.val - 2 * h - h, by omega⟩ := Fin.ext (by
          dsimp
          omega)
        simp only [Matrix.mulVec, dotProduct, spielmanStage3Matrix, Matrix.of_apply, vecPair,
          hi, hi2, hsub_not, ↓reduceDIte]
        rw [← hidx]
        exact hmv

private lemma spielmanStep_encoder_circuit {h k : ℕ}
    {Pk : Matrix (Fin h) (Fin h) (ZMod 2)} {Ck : XORCircuit h}
    (hCk_comp : Ck.Computes (vpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) Pk))
    (hCk_size : Ck.size < 48 * h) (hCk_dep : Ck.depth ≤ 10 * k)
    {A B : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)}
    (hA_row : ∀ r : Fin h, hammingWeight (A r) ≤ 24) (hA_nnz : matrixNNZ A ≤ 12 * (2 * h))
    (hB_row : ∀ r : Fin h, hammingWeight (B r) ≤ 24) (hB_nnz : matrixNNZ B ≤ 12 * (2 * h)) :
    ∃ C : XORCircuit (2 * h),
      C.Computes (vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2))
        (spielmanStepP Pk A B)) ∧
      C.size < 48 * (2 * h) ∧ C.depth ≤ 10 * (k + 1) := by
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
  have hCk_Pk : Ck.Computes Pk := by
    refine computes_of_rows_in hCk_comp fun i => ?_
    right
    right
    refine ⟨⟨h + i.val, by omega⟩, ?_⟩
    ext j
    have hnot : ¬ (h + i.val < h) := by omega
    have hsub : h + i.val - h = i.val := by omega
    simp [vpair, hnot, hsub]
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
      · have hsub : i.val - 2 * h < h := by omega
        simp [vecAppend, vecPair, hi, hsub]
    · rw [stackPrefixId_mulVec_ge _ _ _ i hi', ← Matrix.mulVec_mulVec, projSlice_mulVec_append]
      have hi : ¬ i.val < 2 * h := by omega
      have hsub_not : ¬ i.val - 2 * h < h := by omega
      have hidx : (⟨i.val - (2 * h + h), by omega⟩ : Fin h) =
          ⟨i.val - 2 * h - h, by omega⟩ := Fin.ext (by
        dsimp
        omega)
      simp only [vecAppend, vecPair, hi, hsub_not, ↓reduceDIte, hidx]
  obtain ⟨C3, hC3_M3, hC3_size, hC3_dep, hM3_mv⟩ := exists_spielmanStage3_circuit B hB_row
  have hprod_eq : spielmanStage3Matrix B * (M₂ * M₁) =
      vpair (1 : Matrix (Fin (2 * h)) (Fin (2 * h)) (ZMod 2)) (spielmanStepP Pk A B) := by
    refine matrix_eq_of_mulVec _ _ fun x => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM1_mv, hM2_mv, hM3_mv]
    dsimp only [spielmanStepP]
    rw [vpair_mulVec, Matrix.one_mulVec, vpair_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, vpair_mulVec, ← Matrix.mulVec_mulVec]
  obtain ⟨C12, hC12_comp, hC12_size, hC12_dep⟩ := exists_wireFoldingCompose hCA_M1 hC2_M2
  obtain ⟨C123, hC123_comp, hC123_size, hC123_dep⟩ := exists_wireFoldingCompose hC12_comp hC3_M3
  rw [hprod_eq] at hC123_comp
  exact ⟨C123, hC123_comp, by omega, by omega⟩

private def spielmanTransposeStage2 (h : ℕ) :
    Matrix (Fin (2 * h)) (Fin (h + 2 * h)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val < h then (if j.val = h + i.val then 1 else 0)
    else if j.val = i.val - h ∨ j.val = 2 * h + (i.val - h) then 1 else 0

private lemma exists_spielmanTransposeStage2_circuit (h : ℕ) :
    ∃ CT2 : XORCircuit (h + 2 * h),
      CT2.Computes (spielmanTransposeStage2 h) ∧ CT2.size ≤ h ∧ CT2.depth ≤ 1 := by
  have hT2_row : ∀ i : Fin (2 * h),
      hammingWeight (spielmanTransposeStage2 h i) ≤ if i.val < h then 1 else 2 := by
    intro i
    by_cases hi : i.val < h
    · simp only [hi, ↓reduceIte]
      refine le_trans (hammingWeight_le_card_of_subset (spielmanTransposeStage2 h i)
        {⟨h + i.val, by omega⟩} fun j hne => ?_) (by simp)
      simp only [spielmanTransposeStage2, Matrix.of_apply, hi, ↓reduceIte] at hne
      split_ifs at hne with hjeq
      · simp [Fin.ext_iff, hjeq]
      · exact absurd rfl hne
    · simp only [hi, ↓reduceIte]
      refine le_trans (hammingWeight_le_card_of_subset (spielmanTransposeStage2 h i)
        {⟨i.val - h, by omega⟩, ⟨2 * h + (i.val - h), by omega⟩} fun j hne => ?_)
        Finset.card_le_two
      simp only [spielmanTransposeStage2, Matrix.of_apply, hi, ↓reduceIte] at hne
      split_ifs at hne with hjeq
      · rcases hjeq with hjeq | hjeq <;> simp [Fin.ext_iff, hjeq]
      · exact absurd rfl hne
  obtain ⟨CT2, hCT2_comp, hCT2_size_raw, hCT2_dep⟩ :=
    exists_ofSparseMatrix (spielmanTransposeStage2 h) 1 fun i =>
      le_trans (hT2_row i) (by split_ifs <;> decide)
  refine ⟨CT2, hCT2_comp, ?_, hCT2_dep⟩
  calc CT2.size ≤ ∑ i : Fin (2 * h), (hammingWeight (spielmanTransposeStage2 h i) - 1) :=
        hCT2_size_raw
    _ ≤ ∑ i : Fin (2 * h), (if i.val < h then 0 else 1) :=
        Finset.sum_le_sum fun i _ => by
          have hi := hT2_row i
          split_ifs at hi ⊢ <;> omega
    _ = h := by
        rw [fin_two_mul_univ_sum]
        have h1 : ∑ i : Fin h, (if (⟨i.val, by omega⟩ : Fin (2 * h)).val < h then 0 else 1) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [i.isLt]
        have h2 : ∑ i : Fin h,
            (if (⟨h + i.val, by omega⟩ : Fin (2 * h)).val < h then 0 else 1) = h := by
          have : ∀ i : Fin h, ¬ (h + i.val < h) := fun _ => by omega
          simp [this]
        rw [h1, h2, zero_add]

private lemma spielmanTransposeStage2_mulVec {h : ℕ} (up wz wp : Fin h → ZMod 2) :
    (spielmanTransposeStage2 h).mulVec (vecAppend up (vecPair wz wp)) = vecPair wz (up + wp) := by
  ext i
  by_cases hi : i.val < h
  · have hnot : ¬ (h + i.val < h) := by omega
    simpa [Matrix.mulVec, spielmanTransposeStage2, vecPair, vecAppend, hnot, hi] using
      dotProduct_indicator_single ⟨h + i.val, by omega⟩ (vecAppend up (vecPair wz wp))
  · simp only [Matrix.mulVec, dotProduct, spielmanTransposeStage2, Matrix.of_apply, vecPair, hi,
      ↓reduceIte, ↓reduceDIte, Pi.add_apply]
    let j1 : Fin (h + 2 * h) := ⟨i.val - h, by omega⟩
    let j2 : Fin (h + 2 * h) := ⟨2 * h + (i.val - h), by omega⟩
    have hne12 : j1 ≠ j2 := fun heq => by
      have hval := congrArg Fin.val heq
      dsimp [j1, j2] at hval
      omega
    rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin (h + 2 * h))))]
    · rw [Finset.sum_pair hne12]
      have h1 : j1.val < h := by
        dsimp [j1]
        omega
      have h2a : ¬ (j2.val < h) := by
        dsimp [j2]
        omega
      have h2b : ¬ (j2.val - h < h) := by
        dsimp [j2]
        omega
      have heq1 : (⟨j1.val, h1⟩ : Fin h) = ⟨i.val - h, by omega⟩ := Fin.ext rfl
      have heq2 : (⟨j2.val - h - h, by omega⟩ : Fin h) = ⟨i.val - h, by omega⟩ := Fin.ext (by
        dsimp [j2]
        omega)
      simp [j1, j2, vecAppend, vecPair, h1, h2a, h2b, heq1, heq2]
    · intro j _ hjnot
      have hne1 : j.val ≠ i.val - h := fun h =>
        hjnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hne2 : j.val ≠ 2 * h + (i.val - h) := fun h =>
        hjnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      simp [hne1, hne2]

private lemma spielmanStep_transpose_circuit {h k : ℕ}
    {Pk : Matrix (Fin h) (Fin h) (ZMod 2)} {CPk : XORCircuit h}
    (hCPk_comp : CPk.Computes Pk.transpose) (hCPk_size : CPk.size < 50 * h)
    (hCPk_dep : CPk.depth ≤ 10 * k)
    {A B : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)}
    (hA_col : ∀ v : Fin (2 * h), hammingWeight (A.transpose v) ≤ 12)
    (hB_col : ∀ v : Fin (2 * h), hammingWeight (B.transpose v) ≤ 12) :
    ∃ CP : XORCircuit (2 * h),
      CP.Computes (spielmanStepP Pk A B).transpose ∧
      CP.size < 50 * (2 * h) ∧ CP.depth ≤ 10 * (k + 1) := by
  obtain ⟨CBT, hCBT_comp, hCBT_size, hCBT_dep⟩ := exists_transpose_expander_circuit B hB_col
  let T₁ := stackPrefixId (r := h + 2 * h) (p := h) rfl (B.transpose * projSlice h h (2 * h))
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
  obtain ⟨CT2, hCT2_comp, hCT2_size, hCT2_dep⟩ := exists_spielmanTransposeStage2_circuit h
  obtain ⟨T₃, CT3, hCT3_T3, hCT3_size, hCT3_dep, hT3_mv⟩ := exists_applyRight_circuit hCPk_comp
  let T₄ := hpair (1 : Matrix (Fin h) (Fin h) (ZMod 2)) (1 : Matrix (Fin h) (Fin h) (ZMod 2))
  obtain ⟨CT4, hCT4_comp, hCT4_size, hCT4_dep⟩ := exists_addPair_circuit h
  obtain ⟨CT5, hCT5_comp, hCT5_size, hCT5_dep⟩ := exists_transpose_expander_circuit A hA_col
  have hT_eq : A.transpose * (T₄ * (T₃ * (spielmanTransposeStage2 h * T₁))) =
      (spielmanStepP Pk A B).transpose := by
    refine matrix_eq_transpose_of_dotProduct (spielmanStepP Pk A B) _ fun u x => ?_
    let up := vecPairL u
    let uq := vecPairR u
    have hu : u = vecPair up uq := (vecPair_eta u).symm
    let wz := vecPairL (B.transpose.mulVec uq)
    let wp := vecPairR (B.transpose.mulVec uq)
    have hBw : B.transpose.mulVec uq = vecPair wz wp := (vecPair_eta _).symm
    have hQ : (A.transpose * (T₄ * (T₃ * (spielmanTransposeStage2 h * T₁)))).mulVec u =
        A.transpose.mulVec (wz + Pk.transpose.mulVec (up + wp)) := by
      rw [hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hT1_mv, hBw, spielmanTransposeStage2_mulVec, hT3_mv, addPair_mulVec]
    rw [hQ, hu]
    let z := A.mulVec x
    let p := Pk.mulVec z
    have hPx : (spielmanStepP Pk A B).mulVec x = vecPair p (B.mulVec (vecPair z p)) := by
      dsimp only [spielmanStepP]
      rw [vpair_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vpair_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [hPx, dotProduct_vecPair, dotProduct_mulVec_transpose B uq (vecPair z p),
      hBw, dotProduct_vecPair,
      ← dotProduct_mulVec_transpose A (wz + Pk.transpose.mulVec (up + wp)) x,
      add_dotProduct, ← dotProduct_mulVec_transpose Pk (up + wp) z, add_dotProduct]
    ring
  obtain ⟨C12, h12c, h12s, h12d⟩ := exists_wireFoldingCompose hCT1_T1 hCT2_comp
  obtain ⟨C123, h123c, h123s, h123d⟩ := exists_wireFoldingCompose h12c hCT3_T3
  obtain ⟨C1234, h1234c, h1234s, h1234d⟩ := exists_wireFoldingCompose h123c hCT4_comp
  obtain ⟨C12345, h12345c, h12345s, h12345d⟩ := exists_wireFoldingCompose h1234c hCT5_comp
  rw [hT_eq] at h12345c
  exact ⟨C12345, h12345c, by omega, by omega⟩

private lemma exists_recursive_spielman_code (k : ℕ) :
    let m := pow2m0 k
    ∃ P : Matrix (Fin m) (Fin m) (ZMod 2),
      let E := vpair (1 : Matrix (Fin m) (Fin m) (ZMod 2)) P
      (∀ x : Fin m → ZMod 2, x ≠ 0 →
        spielmanDelta0 * (m : ℝ) ≤ (hammingWeight (E.mulVec x) : ℝ)) ∧
      (∃ C : XORCircuit m, C.Computes E ∧ C.size < 48 * m ∧ C.depth ≤ 10 * k) ∧
      (∃ CP : XORCircuit m, CP.Computes P.transpose ∧ CP.size < 50 * m ∧ CP.depth ≤ 10 * k) := by
  induction k with
  | zero => exact exists_recursive_spielman_code_base
  | succ k ih =>
    dsimp only [pow2m0]
    set h := pow2m0 k
    have hh : 1 ≤ h := pow2m0_pos k
    obtain ⟨Pk, hdist_k, ⟨Ck, hCk_comp, hCk_size, hCk_dep⟩,
      ⟨CPk, hCPk_comp, hCPk_size, hCPk_dep⟩⟩ := ih
    obtain ⟨A, hA_row, hA_col, hA_nnz, hA_wt, hA_exp⟩ := exists_expander_matrix h hh
    obtain ⟨B, hB_row, hB_col, hB_nnz, _, hB_exp⟩ := exists_expander_matrix h hh
    exact ⟨spielmanStepP Pk A B,
      spielmanStep_distance hh hdist_k hA_wt hA_exp hB_exp,
      spielmanStep_encoder_circuit hCk_comp hCk_size hCk_dep hA_row hA_nnz hB_row hB_nnz,
      spielmanStep_transpose_circuit hCPk_comp hCPk_size hCPk_dep hA_col hB_col⟩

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
      dotProduct_mulVec_transpose]
  obtain ⟨CT, hCT_comp, hCT_size, hCT_dep⟩ := exists_wireFoldingCompose hCU1_U1 hCU2_comp
  rw [hU_eq] at hCT_comp
  exact ⟨CT, hCT_comp, by omega, by omega⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
