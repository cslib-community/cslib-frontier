/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p = 2` and `p = 4` Schatten Adversary Ceilings, Even-Word Involution, and `PARITY_n` Tightness

This module formalizes exact algebraic Schatten-`2m` trace powers `Tr((Mᵀ * M) ^ m)` over
commutative semirings/rings, proves complete matrix adversary upper bounds for `p = 2` and `p = 4`
via binary-trie unitary involution and `S_4` block-pinching contraction, proves the general
even-word trace sign-cancellation identity for arbitrary `m`, and establishes asymptotic tightness
on `Cslib.parity n` for all `n ≥ 4`. General matrix upper bounds for `m ≥ 3` (`p ≥ 6`) are not
formalized here.

1. **Exact algebraic Schatten-`2m` trace powers (`schattenTracePow`, `frobeniusSq`)**:
   Defined via `Matrix.trace ((Mᵀ * M) ^ m)` on `Cslib.BitString` fibers (`parityOnes`,
   `parityZeros` using `Cslib.parity`). Proves nonnegativity, definiteness
   (`schattenTracePow m M = 0 ↔ M = 0` for `m ≥ 1`), transpose symmetry, diagonal-sign unitary
   invariance, orthogonal block-sum additivity, Frobenius restriction monotonicity, and `p = 2`
   block submodularity with explicit Frobenius slack.
2. **Sharpness counterexamples**:
   * Failure of `restrictRect` block submodularity for `p = 4` at `α = 2` (`2 √7 < 6`) and at
     `α = 4` (`8 < 10`).
   * Exact trace power `schattenTracePow m (fun _ _ => 1) = |α| ^ m * |β| ^ m` for all-ones
     matrices.
   * Invalidation of `ADV_{S_{2m}}^{2m}` for `m ≥ 2` on `OR_n` (`n ^ m > n` for `n ≥ 2` with
     every leaf restriction `≤ 1`).
3. **Binary-trie involution, even-word trace collapse, and `p = 2`, `p = 4` ceilings**:
   * Binary-trie filtration `trieX` and difference layers `trieDiff`, with telescoping
     `Γ = ∑ i, trieDiff Γ i` and diagonal `±1` unitary involution
     `schattenTracePow m (X + d) = schattenTracePow m (X - d)` for every `m : ℕ`.
   * Hermitian dilation `hermDilation` (`Tr((hermDilation M)^(2m)) = 2 * schattenTracePow m M`) and
     odd-word trace cancellation (`trace_pow_even_eq_sum_even_words`).
   * Complete self-contained matrix ceilings at `p = 2` (`frobeniusSq Γ ≤ 2 * n * M₀`) and at
     `p = 4` (`schattenTracePow 2 Γ ≤ 18 * n ^ 2 * M₀`).
4. **Exact `2n` matching tightness for `Cslib.parity n`**:
   * General injective partial-matching lemma (`matchingMatrix`) giving exact
     `schattenTracePow m = Fintype.card ι` (for `m ≥ 1`) and `Matrix.rank = Fintype.card ι`.
   * Explicit `2n × 2n` cyclic Hamming-distance-1 matching `parityCyclicMat` for every `n ≥ 5`
     (with `schattenTracePow m = 2 * n`, `rank = 2 * n`, and unit leaf restrictions), combined with
     an internal `8 × 8` perfect matching for `n = 4` in `parity_exact_frobenius_two_mul_n`.
   * Explicit `2 × 2` Hadamard witness `parityTwoHadamard` on `PARITY_2` (`H₂ᵀ * H₂ = 2 • 1`,
     `2 ^ (m + 1)` trace power, and unit leaf powers).

The Lean formalization and elementary `p = 2, 4` binary-trie proofs are original (compare the
seminorm counterpart `seminorm_le_mul_sum_hadamard_of_signDiag` in
`CslibFrontier/Computability/Circuit/Formula/SpectralAdversaryFormula.lean`); background on
Karchmer–Wigderson games, Khrapchenko's method, and matrix/rank formula lower bounds appears in
[KarchmerWigderson1990], [Khrapchenko1971], [Razborov1990], and [Jukna2012].

## Main definitions

* `Cslib.Circuits.Boolean.parityOnes`,
  `Cslib.Circuits.Boolean.parityZeros`: the `true`- and `false`-fibers of `Cslib.parity n`.
* `Cslib.Circuits.Boolean.schattenTracePow`,
  `Cslib.Circuits.Boolean.frobeniusSq`: exact algebraic Schatten-`2m` trace power and squared
  Frobenius norm.
* `Cslib.Circuits.Boolean.restrictRect`,
  `Cslib.Circuits.Boolean.restrictLeaf`,
  `Cslib.Circuits.Boolean.disagreementMask`: subrectangle, leaf-rectangle, and
  coordinate-disagreement matrix restrictions.
* `Cslib.Circuits.Boolean.signDiag`: diagonal `±1` matrix indexed by a Boolean predicate.
* `Cslib.Circuits.Boolean.trieX`,
  `Cslib.Circuits.Boolean.trieDiff`,
  `Cslib.Circuits.Boolean.hermDilation`,
  `Cslib.Circuits.Boolean.wordProd`,
  `Cslib.Circuits.Boolean.wordYCount`,
  `Cslib.Circuits.Boolean.blockPinch`: binary-trie filtration, Hermitian dilation, non-commutative
  word products, and diagonal-block pinching.
* `Cslib.Circuits.Boolean.matchingMatrix`,
  `Cslib.Circuits.Boolean.parityCyclicMat`,
  `Cslib.Circuits.Boolean.parityTwoHadamard`: injective partial matching and Hadamard adversary
  matrices.

## Main results

* `Cslib.Circuits.Boolean.schattenTracePow_nonneg`,
  `Cslib.Circuits.Boolean.schattenTracePow_eq_zero_iff`,
  `Cslib.Circuits.Boolean.schattenTracePow_diag_sign_mul`: core algebraic properties and
  diagonal-sign unitary invariance of `schattenTracePow`.
* `Cslib.Circuits.Boolean.frobeniusSq_block_submodular_slack`: exact `p = 2` block submodularity
  identity with Frobenius slack `‖S₁‖_F² + ‖S₂‖_F²`.
* `Cslib.Circuits.Boolean.schatten4_submodularity_counterexample`,
  `Cslib.Circuits.Boolean.schatten4_alpha4_submodularity_counterexample`: exact `p = 4`
  `restrictRect` block-submodularity violations for `α = 2` and `α = 4`.
* `Cslib.Circuits.Boolean.or_invalidation_even_schatten`: `OR_n` invalidation of
  `ADV_{S_{2m}}^{2m}` for `m ≥ 2`, `n ≥ 2`.
* `Cslib.Circuits.Boolean.schattenTracePow_trie_involution`,
  `Cslib.Circuits.Boolean.trace_pow_even_eq_sum_even_words`: binary-trie unitary involution and
  odd-word trace sign cancellation.
* `Cslib.Circuits.Boolean.frobeniusSq_le_two_mul_n_mul_max_leaf`: exact `2 * n` upper bound on the
  Frobenius (`p = 2`) adversary.
* `Cslib.Circuits.Boolean.schatten4_le_eighteen_mul_sq_mul_max_leaf`: self-contained `p = 4`
  collapse `schattenTracePow 2 Γ ≤ 18 * n ^ 2 * M₀`.
* `Cslib.Circuits.Boolean.parityCyclicMat_schattenTracePow`,
  `Cslib.Circuits.Boolean.parityCyclicMat_restrictLeaf_schattenTracePow`,
  `Cslib.Circuits.Boolean.parityCyclicMat_rank`: exact `2 * n` cyclic matching witness on
  `Cslib.parity n` for all `n ≥ 5`.
* `Cslib.Circuits.Boolean.parityTwoHadamard_transpose_mul_self`,
  `Cslib.Circuits.Boolean.parityTwoHadamard_schattenTracePow`: `H₂ᵀ * H₂ = 2 • 1` orthogonality
  and exact `PARITY_2` Hadamard trace powers.
* `Cslib.Circuits.Boolean.parity_exact_frobenius_two_mul_n`: combined exact `p = 2` tightness
  (`2 * n`) for all `n ≥ 4`.

## References

* [M. Karchmer, A. Wigderson, *Monotone circuits for connectivity require super-logarithmic depth*]
  [KarchmerWigderson1990]
* [V. M. Khrapchenko, *A method of determining lower bounds for the complexity of Π-schemes*]
  [Khrapchenko1971]
* [A. A. Razborov, *Applications of matrix methods to the theory of lower bounds in computational
  complexity*][Razborov1990]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString
open scoped Matrix BigOperators

/-! ### Section 1: Parity Fibers and Matrix Restrictions -/

/-- The `true`-inputs of `Cslib.parity n` (odd Hamming weight). -/
@[expose] def parityOnes (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => Cslib.parity n x = true

/-- The `false`-inputs of `Cslib.parity n` (even Hamming weight). -/
@[expose] def parityZeros (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => Cslib.parity n x = false

/-- The `1`- and `0`-fibers of `PARITY_n` are disjoint. -/
theorem disjoint_parityOnes_parityZeros (n : ℕ) :
    Disjoint (parityOnes n) (parityZeros n) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx0
  simp only [parityOnes, parityZeros, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx0
  rw [hx1] at hx0
  exact Bool.noConfusion hx0

/-- Entrywise restriction of a matrix `M` to rows satisfying `P` and columns satisfying `Q`. -/
@[expose] def restrictRect {α β R : Type*} [Zero R] (M : Matrix α β R)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] : Matrix α β R :=
  fun a b => if P a ∧ Q b then M a b else 0

/-- Restriction of a matrix `Γ` on `A × B` to the leaf rectangle `X_{i, c}`. -/
@[expose] def restrictLeaf {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (i : Fin n) (c : Bool) : Matrix A B R :=
  fun a b => if a.val i = c ∧ b.val i = !c then Γ a b else 0

/-- Restriction of `Γ` to pairs `(a, b)` that disagree at coordinate `i`. -/
@[expose] def disagreementMask {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (i : Fin n) : Matrix A B R :=
  fun a b => if a.val i ≠ b.val i then Γ a b else 0

/-- `disagreementMask Γ i` decomposes as the sum of the two leaf restrictions `X_{i, false}` and
`X_{i, true}`. -/
theorem disagreementMask_eq_add {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [AddZeroClass R]
    (Γ : Matrix A B R) (i : Fin n) :
    disagreementMask Γ i = restrictLeaf Γ i false + restrictLeaf Γ i true := by
  ext a b
  simp only [disagreementMask, restrictLeaf, Matrix.add_apply]
  cases ha : a.val i <;> cases hb : b.val i <;> simp

/-- Diagonal `±1` matrix indexed by a predicate `P`. -/
@[expose] def signDiag {α R : Type*} [DecidableEq α] [Ring R] (P : α → Bool) : Matrix α α R :=
  Matrix.diagonal fun a => if P a then (-1 : R) else 1

/-- Every entry of `signDiag P` squares to `1`. -/
theorem signDiag_mul_self {α R : Type*} [Fintype α] [DecidableEq α] [Ring R] (P : α → Bool) :
    signDiag (R := R) P * signDiag P = 1 := by
  ext a b
  simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    cases P a <;> simp
  · simp [hab]

/-- `signDiag P` is symmetric. -/
theorem signDiag_transpose {α R : Type*} [DecidableEq α] [Ring R] (P : α → Bool) :
    (signDiag (R := R) P)ᵀ = signDiag P := by
  simp only [signDiag, Matrix.diagonal_transpose]

/-! ### Section 2: Exact Algebraic Schatten-`2m` Trace Power -/

/-- Exact algebraic Schatten-`2m` trace power `‖M‖_{S_{2m}}^{2m} = Tr((Mᵀ * M) ^ m)`. -/
@[expose] def schattenTracePow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R]
    (m : ℕ) (M : Matrix α β R) : R :=
  Matrix.trace ((Mᵀ * M) ^ m)

/-- Squared Frobenius norm `‖M‖_F² = Tr(Mᵀ * M)`, i.e. `schattenTracePow 1 M`. -/
abbrev frobeniusSq {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (M : Matrix α β R) : R :=
  schattenTracePow 1 M

/-- `Tr(Aᵀ * B)` expands as the entrywise inner product `∑ a, ∑ b, A a b * B a b`. -/
private theorem trace_transpose_mul_eq_sum {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (A B : Matrix α β R) :
    Matrix.trace (Aᵀ * B) = ∑ a : α, ∑ b : β, A a b * B a b := by
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- `frobeniusSq M` equals the sum of squared entries `∑ a, ∑ b, (M a b) ^ 2`. -/
theorem frobeniusSq_eq_sum_sq {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] (M : Matrix α β R) :
    frobeniusSq M = ∑ a : α, ∑ b : β, (M a b) ^ 2 := by
  simp only [frobeniusSq, schattenTracePow, pow_one, trace_transpose_mul_eq_sum, sq]

/-- `schattenTracePow m 0 = 0` for every `m ≥ 1`. -/
theorem schattenTracePow_zero_mat {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (0 : Matrix α β R) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  simp [schattenTracePow, pow_succ]

/-- For `m ≥ 1`, `schattenTracePow m Mᵀ = schattenTracePow m M`. -/
theorem schattenTracePow_transpose {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] {m : ℕ} (hm : m ≠ 0) (M : Matrix α β R) :
    schattenTracePow m Mᵀ = schattenTracePow m M := by
  simp only [schattenTracePow, Matrix.transpose_transpose]
  exact Matrix.trace_mul_pow_comm_of_ne_zero M Mᵀ hm

/-- Nonnegativity of `Tr(Aᵀ * A)` over any linearly ordered commutative ring. -/
private theorem trace_transpose_mul_self_nonneg {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix α β R) :
    0 ≤ Matrix.trace (Aᵀ * A) := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b)

/-- `Tr(Aᵀ * A) = 0` iff `A = 0` over any linearly ordered commutative ring. -/
private theorem trace_transpose_mul_self_eq_zero_iff {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix α β R) :
    Matrix.trace (Aᵀ * A) = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [trace_transpose_mul_eq_sum] at h
    have hrow : ∀ a ∈ (Finset.univ : Finset α), ∑ b : β, A a b * A a b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b)).mp h
    ext a b
    have hcol : ∀ b' ∈ (Finset.univ : Finset β), A a b' * A a b' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => mul_self_nonneg (A a b')).mp
        (hrow a (Finset.mem_univ a))
    exact mul_self_eq_zero.mp (hcol b (Finset.mem_univ b))
  · rintro rfl
    simp

/-- Transpose of a power of a symmetric matrix is the same power. -/
private theorem transpose_pow_of_symm {β R : Type*} [Fintype β] [DecidableEq β] [CommSemiring R]
    {G : Matrix β β R} (hG : Gᵀ = G) (k : ℕ) : (G ^ k)ᵀ = G ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, hG, ← pow_succ', pow_succ]

/-- `schattenTracePow m M` is nonnegative for every `m : ℕ` over any linearly ordered commutative
ring (including `ℚ` and `ℝ`), proved elementarily without spectral decomposition. -/
theorem schattenTracePow_nonneg {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (m : ℕ) (M : Matrix α β R) :
    0 ≤ schattenTracePow m M := by
  set G : Matrix β β R := Mᵀ * M
  have hG : Gᵀ = G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hpow : G ^ (2 * k) = (G ^ k)ᵀ * (G ^ k) := by
      rw [transpose_pow_of_symm hG k, two_mul, pow_add]
    rw [schattenTracePow]
    change 0 ≤ Matrix.trace (G ^ (2 * k))
    rw [hpow]
    exact trace_transpose_mul_self_nonneg (G ^ k)
  · have hpow : G ^ (2 * k + 1) = (M * G ^ k)ᵀ * (M * G ^ k) := by
      rw [Matrix.transpose_mul, transpose_pow_of_symm hG k, Matrix.mul_assoc,
        ← Matrix.mul_assoc Mᵀ M (G ^ k)]
      change G ^ (2 * k + 1) = G ^ k * (G * G ^ k)
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [schattenTracePow]
    change 0 ≤ Matrix.trace (G ^ (2 * k + 1))
    rw [hpow]
    exact trace_transpose_mul_self_nonneg (M * G ^ k)

/-- If a symmetric matrix `G` satisfies `G ^ r = 0` for `r ≥ 1`, then `G = 0`. -/
private theorem eq_zero_of_symm_pow_eq_zero {β R : Type*} [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {G : Matrix β β R} (hG : Gᵀ = G) :
    ∀ {r : ℕ}, 0 < r → G ^ r = 0 → G = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr hpow
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      have hsq : (G ^ k)ᵀ * (G ^ k) = 0 := by
        rw [transpose_pow_of_symm hG k, ← pow_add, ← two_mul]
        exact hpow
      have htr : Matrix.trace ((G ^ k)ᵀ * (G ^ k)) = 0 := by rw [hsq, Matrix.trace_zero]
      have hgk : G ^ k = 0 := (trace_transpose_mul_self_eq_zero_iff (G ^ k)).mp htr
      exact ih k (by omega) hk hgk
    · by_cases hk0 : k = 0
      · subst hk0
        simpa using hpow
      · have hsq : (G ^ (k + 1))ᵀ * (G ^ (k + 1)) = 0 := by
          rw [transpose_pow_of_symm hG (k + 1), ← pow_add]
          have hdeg : k + 1 + (k + 1) = (2 * k + 1) + 1 := by omega
          rw [hdeg, pow_succ, hpow, Matrix.zero_mul]
        have htr : Matrix.trace ((G ^ (k + 1))ᵀ * (G ^ (k + 1))) = 0 := by
          rw [hsq, Matrix.trace_zero]
        have hgk : G ^ (k + 1) = 0 := (trace_transpose_mul_self_eq_zero_iff _).mp htr
        exact ih (k + 1) (by omega) (by omega) hgk

/-- Exact definiteness: for `m ≥ 1`, `schattenTracePow m M = 0 ↔ M = 0`. -/
theorem schattenTracePow_eq_zero_iff {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {m : ℕ} (hm : 0 < m)
    (M : Matrix α β R) :
    schattenTracePow m M = 0 ↔ M = 0 := by
  constructor
  · intro h
    set G : Matrix β β R := Mᵀ * M
    have hG : Gᵀ = G := by
      simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hG0 : G = 0 := by
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hk : 0 < k := by omega
        have hpow : G ^ (2 * k) = (G ^ k)ᵀ * (G ^ k) := by
          rw [transpose_pow_of_symm hG k, two_mul, pow_add]
        have htr : Matrix.trace ((G ^ k)ᵀ * (G ^ k)) = 0 := by
          rw [← hpow]
          exact h
        have hgk : G ^ k = 0 := (trace_transpose_mul_self_eq_zero_iff (G ^ k)).mp htr
        exact eq_zero_of_symm_pow_eq_zero hG hk hgk
      · have hpow : G ^ (2 * k + 1) = (M * G ^ k)ᵀ * (M * G ^ k) := by
          rw [Matrix.transpose_mul, transpose_pow_of_symm hG k, Matrix.mul_assoc,
            ← Matrix.mul_assoc Mᵀ M (G ^ k)]
          change G ^ (2 * k + 1) = G ^ k * (G * G ^ k)
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have htr : Matrix.trace ((M * G ^ k)ᵀ * (M * G ^ k)) = 0 := by
          rw [← hpow]
          exact h
        have hmgk : M * G ^ k = 0 := (trace_transpose_mul_self_eq_zero_iff _).mp htr
        have hgk1 : G ^ (k + 1) = 0 := by
          rw [pow_succ']
          change (Mᵀ * M) * G ^ k = 0
          rw [Matrix.mul_assoc, hmgk, Matrix.mul_zero]
        exact eq_zero_of_symm_pow_eq_zero hG (Nat.succ_pos k) hgk1
    have htrM : Matrix.trace (Mᵀ * M) = 0 := by
      change Matrix.trace G = 0
      rw [hG0, Matrix.trace_zero]
    exact (trace_transpose_mul_self_eq_zero_iff M).mp htrM
  · rintro rfl
    exact schattenTracePow_zero_mat hm

/-- Conjugation invariance of matrix powers under an involutive matrix (`U * U = 1`). -/
private theorem conj_pow_of_involution {β R : Type*} [Fintype β] [DecidableEq β] [Ring R]
    {U A : Matrix β β R} (hU : U * U = 1) (m : ℕ) :
    (U * A * U) ^ m = U * (A ^ m) * U := by
  induction m with
  | zero => simp [hU]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      U * A ^ m * U * (U * A * U)
          = U * A ^ m * (U * U) * A * U := by simp only [Matrix.mul_assoc]
      _ = U * (A ^ m * A) * U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Trace invariance under conjugation by an involution `U` (`U * U = 1`). -/
private theorem trace_conj_of_involution {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    {U A : Matrix β β R} (hU : U * U = 1) :
    Matrix.trace (U * A * U) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Diagonal-sign unitary invariance of `schattenTracePow m`. -/
theorem schattenTracePow_diag_sign_mul {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (m : ℕ) (P : α → Bool) (Q : β → Bool) (M : Matrix α β R) :
    schattenTracePow m (signDiag (R := R) P * M * signDiag (R := R) Q) = schattenTracePow m M := by
  set U : Matrix α α R := signDiag P
  set V : Matrix β β R := signDiag Q
  have hU : U * U = 1 := signDiag_mul_self P
  have hV : V * V = 1 := signDiag_mul_self Q
  have hUT : Uᵀ = U := signDiag_transpose P
  have hVT : Vᵀ = V := signDiag_transpose Q
  have hgram : (U * M * V)ᵀ * (U * M * V) = V * (Mᵀ * M) * V := by
    simp only [Matrix.transpose_mul, hUT, hVT, Matrix.mul_assoc]
    calc
      V * (Mᵀ * (U * (U * (M * V))))
          = V * (Mᵀ * ((U * U) * (M * V))) := by simp only [Matrix.mul_assoc]
      _ = V * (Mᵀ * (M * V)) := by rw [hU, Matrix.one_mul]
  simp only [schattenTracePow, hgram, conj_pow_of_involution hV]
  exact trace_conj_of_involution hV

/-- Power of a sum of two mutually annihilating matrices (`A * B = 0`, `B * A = 0`). -/
private theorem add_pow_of_mul_zero {β R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    {A B : Matrix β β R} (hAB : A * B = 0) (hBA : B * A = 0) {m : ℕ} (hm : 0 < m) :
    (A + B) ^ m = A ^ m + B ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  induction k with
  | zero => simp
  | succ k ih =>
    have hpowAB : A ^ (k + 1) * B = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hAB, Matrix.mul_zero]
    have hpowBA : B ^ (k + 1) * A = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hBA, Matrix.mul_zero]
    rw [pow_succ, ih (Nat.succ_pos k), Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hpowAB, hpowBA, add_zero, zero_add, ← pow_succ, ← pow_succ]

/-- Orthogonal direct-sum additivity of `schattenTracePow m` when `M₀` and `M₁` have orthogonal
columns and rows (`M₀ᵀ * M₁ = 0` and `M₀ * M₁ᵀ = 0`). -/
theorem schattenTracePow_add_of_orthogonal {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [CommSemiring R] {M₀ M₁ : Matrix α β R}
    (hcol : M₀ᵀ * M₁ = 0) (hrow : M₀ * M₁ᵀ = 0)
    {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (M₀ + M₁) = schattenTracePow m M₀ + schattenTracePow m M₁ := by
  have hcol10 : M₁ᵀ * M₀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hcol
  have hrow10 : M₁ * M₀ᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hrow
  have hgram : (M₀ + M₁)ᵀ * (M₀ + M₁) = M₀ᵀ * M₀ + M₁ᵀ * M₁ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hcol, hcol10, add_zero, zero_add]
  have hG01 : (M₀ᵀ * M₀) * (M₁ᵀ * M₁) = 0 := by
    calc
      (M₀ᵀ * M₀) * (M₁ᵀ * M₁) = M₀ᵀ * ((M₀ * M₁ᵀ) * M₁) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hrow, Matrix.zero_mul, Matrix.mul_zero]
  have hG10 : (M₁ᵀ * M₁) * (M₀ᵀ * M₀) = 0 := by
    calc
      (M₁ᵀ * M₁) * (M₀ᵀ * M₀) = M₁ᵀ * ((M₁ * M₀ᵀ) * M₀) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hrow10, Matrix.zero_mul, Matrix.mul_zero]
  simp only [schattenTracePow, hgram, add_pow_of_mul_zero hG01 hG10 hm, Matrix.trace_add]

/-- The two leaf restrictions `X_{i, false}` and `X_{i, true}` are mutually orthogonal, so
`schattenTracePow m (disagreementMask Γ i)` splits additively for every `m ≥ 1`. -/
theorem schattenTracePow_disagreementMask {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommSemiring R] (Γ : Matrix A B R) (i : Fin n) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (disagreementMask Γ i) =
      schattenTracePow m (restrictLeaf Γ i false) +
        schattenTracePow m (restrictLeaf Γ i true) := by
  rw [disagreementMask_eq_add]
  refine schattenTracePow_add_of_orthogonal ?_ ?_ hm
  · ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictLeaf, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    cases a.val i <;> simp
  · ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictLeaf, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    cases b.val i <;> simp

/-! ### Section 3: Frobenius Submodularity with Exact Slack & `p ≠ 2` Sharpness -/

/-- Entrywise restriction never increases `frobeniusSq`. -/
theorem frobeniusSq_restrictRect_le {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : Matrix α β R) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    frobeniusSq (restrictRect M P Q) ≤ frobeniusSq M := by
  simp only [frobeniusSq_eq_sum_sq, restrictRect]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases h : P a ∧ Q b
  · simp [h]
  · simp only [h, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg (M a b)

/-- **Exact `p = 2` Frobenius block submodularity with slack:**
For any subsets `A₁, A₂` of rows and `B₁, B₂` of columns, the submodularity gap equals the
exact nonnegative Frobenius slack `‖S₁‖_F² + ‖S₂‖_F²` on the two corner blocks
`S₁ = (A₁ \ A₂) × (B₁ \ B₂)` and `S₂ = (A₂ \ A₁) × (B₂ \ B₁)`. -/
theorem frobeniusSq_block_submodular_slack {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (M : Matrix α β R) (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∪ A₂) (fun b => b ∈ B₁ ∩ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∩ A₂) (fun b => b ∈ B₁ ∪ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₁ \ A₂) (fun b => b ∈ B₁ \ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₂ \ A₁) (fun b => b ∈ B₂ \ B₁)) =
      frobeniusSq (restrictRect M (fun a => a ∈ A₁) (fun b => b ∈ B₁)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₂) (fun b => b ∈ B₂)) := by
  simp only [frobeniusSq_eq_sum_sq, restrictRect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha1 : a ∈ A₁ <;> by_cases ha2 : a ∈ A₂ <;>
    by_cases hb1 : b ∈ B₁ <;> by_cases hb2 : b ∈ B₂ <;>
    simp [ha1, ha2, hb1, hb2]

/-- **Frobenius block submodularity inequality (`p = 2`):** -/
theorem frobeniusSq_block_submodular {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : Matrix α β R) (A₁ A₂ : Finset α) (B₁ B₂ : Finset β) :
    frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∪ A₂) (fun b => b ∈ B₁ ∩ B₂)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₁ ∩ A₂) (fun b => b ∈ B₁ ∪ B₂)) ≤
      frobeniusSq (restrictRect M (fun a => a ∈ A₁) (fun b => b ∈ B₁)) +
        frobeniusSq (restrictRect M (fun a => a ∈ A₂) (fun b => b ∈ B₂)) := by
  have hslack := frobeniusSq_block_submodular_slack M A₁ A₂ B₁ B₂
  have hs1 : 0 ≤ frobeniusSq (restrictRect M (fun a => a ∈ A₁ \ A₂) (fun b => b ∈ B₁ \ B₂)) :=
    schattenTracePow_nonneg 1 _
  have hs2 : 0 ≤ frobeniusSq (restrictRect M (fun a => a ∈ A₂ \ A₁) (fun b => b ∈ B₂ \ B₁)) :=
    schattenTracePow_nonneg 1 _
  linarith

/-- Exact Schatten-`2m` trace power of the all-ones matrix on `α × β`:
`Tr((Jᵀ * J) ^ m) = |α| ^ m * |β| ^ m` for every `m ≥ 1`. -/
theorem schattenTracePow_const_one {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (fun (_ : α) (_ : β) => (1 : R)) =
      (Fintype.card α : R) ^ m * (Fintype.card β : R) ^ m := by
  let J : Matrix α β R := fun _ _ => 1
  let Jβ : Matrix β β R := fun _ _ => 1
  have hgram : Jᵀ * J = (Fintype.card α : R) • Jβ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    simp [J, Jβ]
  have hJpow : ∀ k : ℕ, Jβ ^ (k + 1) = (Fintype.card β : R) ^ k • Jβ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul]
      ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply]
      simp [Jβ, pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  change Matrix.trace ((Jᵀ * J) ^ (k + 1)) = _
  rw [hgram, smul_pow, hJpow k, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have htrJ : Matrix.trace Jβ = (Fintype.card β : R) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp [Jβ]
  rw [htrJ, mul_assoc, ← pow_succ]

/-- **Sharpness of `p = 4` block submodularity (`α = 2` counterexample):**
On `M = [[1, 1, 1], [1, 0, 0], [1, 0, 0]]` with `A₁ = B₁ = {0, 1}`, `A₂ = B₂ = {0, 2}`, each
`A_j × B_j` restriction has `Tr((M_jᵀ M_j)^2) = 7` while the `(∪, ∩)` and `(∩, ∪)` restrictions
each have `Tr((·)^2) = 9`, giving `2 √7 < 3 + 3 = 6`. -/
theorem schatten4_submodularity_counterexample :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (A₁ A₂ B₁ B₂ : Finset (Fin 3)),
      Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ B₁))) +
          Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ B₂))) <
        Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ B₁ ∩ B₂))) +
          Real.sqrt (schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ B₁ ∪ B₂))) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 0, 0; 1, 0, 0]
  let A₁ : Finset (Fin 3) := {0, 1}
  let A₂ : Finset (Fin 3) := {0, 2}
  refine ⟨M, A₁, A₂, A₁, A₂, ?_⟩
  have h1 : schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ A₁)) = 7 := by
    simp only [schattenTracePow, restrictRect, M, A₁, sq, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    norm_num
  have h2 : schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ A₂)) = 7 := by
    simp only [schattenTracePow, restrictRect, M, A₂, sq, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    norm_num
  have hunion : schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ A₁ ∩ A₂)) = 9 := by
    simp only [schattenTracePow, restrictRect, M, A₁, A₂, sq, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    norm_num
  have hinter : schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ A₁ ∪ A₂)) = 9 := by
    simp only [schattenTracePow, restrictRect, M, A₁, A₂, sq, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    norm_num
  rw [h1, h2, hunion, hinter]
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have h7 : Real.sqrt (7 : ℝ) < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
    norm_num
  linarith

/-- **Failure of `p = 4, α = 4` block submodularity on the all-ones `3 × 1` column:**
With `A₁ = {0, 1}`, `A₂ = {0, 2}`, `B₁ = B₂ = {0}`, we get `2² + 2² = 8 < 10 = 3² + 1²`. -/
theorem schatten4_alpha4_submodularity_counterexample :
    ∃ (M : Matrix (Fin 3) (Fin 1) ℚ) (A₁ A₂ : Finset (Fin 3)) (B₁ B₂ : Finset (Fin 1)),
      schattenTracePow 2 (restrictRect M (· ∈ A₁) (· ∈ B₁)) +
          schattenTracePow 2 (restrictRect M (· ∈ A₂) (· ∈ B₂)) <
        schattenTracePow 2 (restrictRect M (· ∈ A₁ ∪ A₂) (· ∈ B₁ ∩ B₂)) +
          schattenTracePow 2 (restrictRect M (· ∈ A₁ ∩ A₂) (· ∈ B₁ ∪ B₂)) := by
  let M : Matrix (Fin 3) (Fin 1) ℚ := fun _ _ => 1
  let A₁ : Finset (Fin 3) := {0, 1}
  let A₂ : Finset (Fin 3) := {0, 2}
  let B : Finset (Fin 1) := {0}
  refine ⟨M, A₁, A₂, B, B, ?_⟩
  simp only [schattenTracePow, restrictRect, M, A₁, A₂, B, sq, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_one]
  norm_num

/-- **Invalidation of `ADV_{S_{2m}}^{2m}` for `m ≥ 2` on `OR_n`:**
On the disjoint `OR_n` fibers `A` (weight-1 inputs) and `B = {0^n}`, the all-ones `n × 1` matrix
`Γ` has `schattenTracePow m Γ = n ^ m > n` whenever `n ≥ 2` and `m ≥ 2`, while every leaf
restriction `restrictLeaf Γ i c` has trace power at most `1`. -/
theorem or_invalidation_even_schatten {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (A B : Finset (BitString n)) (Γ : Matrix A B ℚ),
      Disjoint A B ∧
        (∀ x ∈ A, ∃ i : Fin n, x i = true) ∧
        (∀ y ∈ B, ∀ i : Fin n, y i = false) ∧
        schattenTracePow m Γ = (n : ℚ) ^ m ∧
        (n : ℚ) < (n : ℚ) ^ m ∧
        ∀ (i : Fin n) (c : Bool), schattenTracePow m (restrictLeaf Γ i c) ≤ 1 := by
  let eVec : Fin n → BitString n := fun i j => decide (j = i)
  let zeroVec : BitString n := fun _ => false
  let A : Finset (BitString n) := Finset.univ.image eVec
  let B : Finset (BitString n) := {zeroVec}
  let Γ : Matrix A B ℚ := fun _ _ => 1
  have heInj : Function.Injective eVec := fun i₁ i₂ h => by
    simpa [eVec] using congrFun h i₁
  have hdisj : Disjoint A B := Finset.disjoint_singleton_right.mpr fun h => by
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    simpa [eVec, zeroVec] using congrFun hi i
  have hcardA : Fintype.card A = n := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ heInj, Finset.card_univ,
      Fintype.card_fin]
  have hcardB : Fintype.card B = 1 := by
    rw [Fintype.card_coe, Finset.card_singleton]
  have hm0 : 0 < m := by omega
  refine ⟨A, B, Γ, hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact ⟨i, by simp [eVec]⟩
  · intro y hy i
    rw [Finset.mem_singleton.mp hy]
  · simpa only [Γ, hcardA, hcardB, Nat.cast_one, one_pow, mul_one] using
      schattenTracePow_const_one (α := A) (β := B) (R := ℚ) hm0
  · exact_mod_cast (show n < n ^ 2 by nlinarith).trans_le (Nat.pow_le_pow_right (by omega) hm)
  · intro i c
    cases c
    · have hzero : restrictLeaf Γ i false = 0 := by
        ext a b
        simp [restrictLeaf, Finset.mem_singleton.mp b.property, zeroVec]
      rw [hzero, schattenTracePow_zero_mat hm0]
      norm_num
    · have hgram : (restrictLeaf Γ i true)ᵀ * restrictLeaf Γ i true = 1 := by
        ext b₁ b₂
        obtain rfl : b₁ = ⟨zeroVec, Finset.mem_singleton_self _⟩ :=
          Subtype.ext (Finset.mem_singleton.mp b₁.property)
        obtain rfl : b₂ = ⟨zeroVec, Finset.mem_singleton_self _⟩ :=
          Subtype.ext (Finset.mem_singleton.mp b₂.property)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
        let a₀ : A := ⟨eVec i, Finset.mem_image_of_mem eVec (Finset.mem_univ i)⟩
        rw [Finset.sum_eq_single a₀]
        · simp [a₀, restrictLeaf, Γ, eVec, zeroVec]
        · intro a _ hane
          rcases Finset.mem_image.mp a.property with ⟨j, _, hj⟩
          have hji : j ≠ i := fun h => hane (Subtype.ext (hj.symm.trans (h ▸ rfl)))
          simp [restrictLeaf, ← hj, eVec, hji.symm]
        · exact fun hnot => absurd (Finset.mem_univ a₀) hnot
      rw [schattenTracePow, hgram, one_pow, Matrix.trace_one, hcardB, Nat.cast_one]

/-! ### Section 4: Binary-Trie Filtration, Hermitian Dilation, and Sign Cancellation -/

/-- Binary-trie filtration `X_k`: restricts `Γ` to pairs `(a, b)` that agree
on the first `n - k` coordinates `0, 1, ..., n - k - 1`. -/
@[expose] def trieX {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (k : ℕ) : Matrix A B R :=
  fun a b => if ∀ j : Fin n, j.val < n - k → a.val j = b.val j then Γ a b else 0

/-- Binary-trie difference layer `B_i`: restricts `Γ` to pairs `(a, b)` that agree on all
coordinates `< i` and disagree at coordinate `i`. -/
@[expose] def trieDiff {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) (i : Fin n) : Matrix A B R :=
  fun a b =>
    if (∀ j : Fin n, j.val < i.val → a.val j = b.val j) ∧ a.val i ≠ b.val i then Γ a b else 0

/-- At `k = 0`, disjointness of `A` and `B` forces `trieX Γ 0 = 0`. -/
theorem trieX_zero {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) :
    trieX Γ 0 = 0 := by
  ext a b
  simp only [trieX, Nat.sub_zero, Matrix.zero_apply, ite_eq_right_iff]
  intro heq
  exfalso
  have hab : a.val = b.val := funext fun j => heq j j.isLt
  exact Finset.disjoint_left.mp hdisj a.property (hab ▸ b.property)

/-- At `k = n`, the prefix condition is vacuous, so `trieX Γ n = Γ`. -/
theorem trieX_full {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [Zero R]
    (Γ : Matrix A B R) :
    trieX Γ n = Γ := by
  ext a b
  simp [trieX]

/-- Exact filtration step: `trieX Γ (k + 1) = trieX Γ k + trieDiff Γ ⟨n - 1 - k, ...⟩`. -/
theorem trieX_succ {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [AddZeroClass R]
    (Γ : Matrix A B R) {k : ℕ} (hk : k < n) :
    trieX Γ (k + 1) = trieX Γ k + trieDiff Γ ⟨n - 1 - k, by omega⟩ := by
  ext a b
  simp only [trieX, trieDiff, Matrix.add_apply]
  set idx : Fin n := ⟨n - 1 - k, by omega⟩
  have hsub : n - (k + 1) = idx.val := by simp only [idx]; omega
  have hsub' : n - k = idx.val + 1 := by simp only [idx]; omega
  rw [hsub, hsub']
  by_cases hpref : ∀ j : Fin n, j.val < idx.val → a.val j = b.val j
  · by_cases hbit : a.val idx = b.val idx
    · have hall : ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hpref j hlt
        · have : j = idx := Fin.ext heq
          simpa only [this] using hbit
      rw [ite_eq_left hpref, ite_eq_left hall, ite_eq_right (fun h => h.2 hbit), add_zero]
    · have hnotall : ¬ ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j :=
        fun h => hbit (h idx (Nat.lt_succ_self _))
      rw [ite_eq_left hpref, ite_eq_right hnotall, ite_eq_left ⟨hpref, hbit⟩, zero_add]
  · have hnotall : ¬ ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j :=
      fun h => hpref fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [ite_eq_right hpref, ite_eq_right hnotall, ite_eq_right (fun h => hpref h.1), add_zero]

/-- **Exact binary-trie telescoping identity:** for disjoint `A, B`, `Γ = ∑ i, trieDiff Γ i`. -/
theorem sum_trieDiff_eq {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [AddCommMonoid R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) :
    ∑ i : Fin n, trieDiff Γ i = Γ := by
  ext a b
  have hne : a.val ≠ b.val := fun h =>
    Finset.disjoint_left.mp hdisj a.property (h ▸ b.property)
  have hex : ∃ i : Fin n, a.val i ≠ b.val i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let S : Finset (Fin n) := Finset.univ.filter fun i => a.val i ≠ b.val i
  have hSne : S.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin n := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₀_ne : a.val i₀ ≠ b.val i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_pref : ∀ j : Fin n, j.val < i₀.val → a.val j = b.val j := by
    intro j hj
    by_contra hjne
    have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    have hle : i₀ ≤ j := Finset.min'_le S j hjmem
    exact Nat.not_lt_of_ge hle hj
  rw [Matrix.sum_apply, Finset.sum_eq_single i₀]
  · simp only [trieDiff]; exact ite_eq_left ⟨hi₀_pref, hi₀_ne⟩
  · intro i _ hine
    simp only [trieDiff, ite_eq_right_iff, and_imp]
    intro hpref hne_i
    exfalso
    rcases lt_or_gt_of_ne hine with hlt | hgt
    · exact hne_i (hi₀_pref i hlt)
    · exact hi₀_ne (hpref i₀ hgt)
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

/-- **Unitary involution step:**
Conjugating `trieX Γ k + trieDiff Γ i` (with `i = n - 1 - k`) by the coordinate-`i` diagonal
`±1` matrices flips the sign of `trieDiff Γ i` while fixing `trieX Γ k`. -/
theorem trie_sign_involution {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [CommRing R]
    (Γ : Matrix A B R) {k : ℕ} (hk : k < n) :
    let idx : Fin n := ⟨n - 1 - k, by omega⟩
    signDiag (fun a : A => a.val idx) * (trieX Γ k + trieDiff Γ idx) *
        signDiag (fun b : B => b.val idx) =
      trieX Γ k - trieDiff Γ idx := by
  intro idx
  ext a b
  simp only [signDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.sub_apply, trieX, trieDiff]
  have hsub' : n - k = idx.val + 1 := by simp only [idx]; omega
  rw [hsub']
  by_cases hpref : ∀ j : Fin n, j.val < idx.val → a.val j = b.val j
  · by_cases hbit : a.val idx = b.val idx
    · have hall : ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hpref j hlt
        · have : j = idx := Fin.ext heq
          simpa only [this] using hbit
      have hnd : ¬ ((∀ j : Fin n, j.val < idx.val → a.val j = b.val j) ∧ a.val idx ≠ b.val idx) :=
        fun h => h.2 hbit
      rw [ite_eq_left hall, ite_eq_right hnd]
      rcases Bool.eq_false_or_eq_true (b.val idx) with hb | hb
      · simp [hbit, hb]
      · simp [hbit, hb]
    · have hnotall : ¬ ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j :=
        fun h => hbit (h idx (Nat.lt_succ_self _))
      have hd : (∀ j : Fin n, j.val < idx.val → a.val j = b.val j) ∧ a.val idx ≠ b.val idx :=
        ⟨hpref, hbit⟩
      rw [ite_eq_right hnotall, ite_eq_left hd]
      rcases Bool.eq_false_or_eq_true (a.val idx) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (b.val idx) with hb | hb
      · exact absurd (ha.trans hb.symm) hbit
      · simp [ha, hb]
      · simp [ha, hb]
      · exact absurd (ha.trans hb.symm) hbit
  · have hnotall : ¬ ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j :=
      fun h => hpref fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hnd : ¬ ((∀ j : Fin n, j.val < idx.val → a.val j = b.val j) ∧ a.val idx ≠ b.val idx) :=
      fun h => hpref h.1
    rw [ite_eq_right hnotall, ite_eq_right hnd]
    simp

/-- **Schatten-`2m` involution symmetry:** for every `m : ℕ` and every filtration step `k < n`,
`‖X_k + d_k‖_{S_{2m}}^{2m} = ‖X_k - d_k‖_{S_{2m}}^{2m}`. -/
theorem schattenTracePow_trie_involution {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommRing R] (m : ℕ) (Γ : Matrix A B R) {k : ℕ} (hk : k < n) :
    let idx : Fin n := ⟨n - 1 - k, by omega⟩
    schattenTracePow m (trieX Γ k + trieDiff Γ idx) =
      schattenTracePow m (trieX Γ k - trieDiff Γ idx) := by
  intro idx
  rw [← trie_sign_involution Γ hk]
  exact (schattenTracePow_diag_sign_mul m _ _ _).symm

/-- Hermitian (symmetric) dilation `[[0, M], [Mᵀ, 0]]` on `α ⊕ β`. -/
@[expose] def hermDilation {α β R : Type*} [Zero R] (M : Matrix α β R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- `hermDilation M` is symmetric. -/
theorem hermDilation_transpose {α β R : Type*} [Zero R] (M : Matrix α β R) :
    (hermDilation M)ᵀ = hermDilation M := by
  simp [hermDilation, Matrix.fromBlocks_transpose]

/-- `hermDilation` is additive. -/
private theorem hermDilation_add {α β R : Type*} [AddZeroClass R] (A B : Matrix α β R) :
    hermDilation (A + B) = hermDilation A + hermDilation B := by
  simp [hermDilation, Matrix.fromBlocks_add]

/-- `hermDilation` respects subtraction. -/
private theorem hermDilation_sub {α β R : Type*} [SubNegZeroMonoid R] (A B : Matrix α β R) :
    hermDilation (A - B) = hermDilation A - hermDilation B := by
  ext (a | b) (a' | b') <;> simp [hermDilation]

/-- `hermDilation` commutes with scalar multiplication. -/
private theorem hermDilation_smul {α β R S : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (M : Matrix α β R) :
    hermDilation (c • M) = c • hermDilation M := by
  ext (a | b) (a' | b') <;> simp [hermDilation]

/-- Square of `hermDilation M` is block-diagonal `diag(M * Mᵀ, Mᵀ * M)`. -/
private theorem hermDilation_sq {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (M : Matrix α β R) :
    hermDilation M * hermDilation M = Matrix.fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
  simp [hermDilation, Matrix.fromBlocks_multiply]

/-- Even powers of `hermDilation M` are block-diagonal `diag((M * Mᵀ)^m, (Mᵀ * M)^m)`. -/
theorem hermDilation_pow_two_mul {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Semiring R] (m : ℕ) (M : Matrix α β R) :
    (hermDilation M) ^ (2 * m) =
      Matrix.fromBlocks ((M * Mᵀ) ^ m) 0 0 ((Mᵀ * M) ^ m) := by
  induction m with
  | zero =>
    ext (a | b) (a' | b') <;> simp [Matrix.one_apply]
  | succ m ih =>
    have hdeg : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hdeg, pow_add, ih, sq, hermDilation_sq, Matrix.fromBlocks_multiply]
    simp [pow_succ]

/-- Exact trace doubling of Hermitian dilation: for `m ≥ 1`,
`Tr((hermDilation M)^(2m)) = 2 * schattenTracePow m M`. -/
theorem trace_hermDilation_pow_two_mul {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] {m : ℕ} (hm : m ≠ 0) (M : Matrix α β R) :
    Matrix.trace ((hermDilation M) ^ (2 * m)) = 2 * schattenTracePow m M := by
  rw [hermDilation_pow_two_mul]
  have htr : Matrix.trace (Matrix.fromBlocks ((M * Mᵀ) ^ m) 0 0 ((Mᵀ * M) ^ m)) =
      Matrix.trace ((M * Mᵀ) ^ m) + Matrix.trace ((Mᵀ * M) ^ m) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr, Matrix.trace_mul_pow_comm_of_ne_zero M Mᵀ hm, schattenTracePow, two_mul]

/-- Non-commutative word product over `{X, Y}` indexed by `w : Fin N → Bool` (`false ↦ X`,
`true ↦ Y`). -/
@[expose] def wordProd {γ R : Type*} [Fintype γ] [DecidableEq γ] [Semiring R]
    (X Y : Matrix γ γ R) : ∀ {N : ℕ}, (Fin N → Bool) → Matrix γ γ R
  | 0, _ => 1
  | _ + 1, w => wordProd X Y (fun j => w j.castSucc) * (if w (Fin.last _) then Y else X)

/-- Number of `true` (`Y`) letters in a word `w : Fin N → Bool`. -/
@[expose] def wordYCount {N : ℕ} (w : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => w j = true).card

/-- Exact non-commutative binomial expansion `(X + Y)^N = ∑ w, wordProd X Y w`. -/
private theorem add_pow_eq_sum_wordProd {γ R : Type*} [Fintype γ] [DecidableEq γ] [Semiring R]
    (X Y : Matrix γ γ R) (N : ℕ) :
    (X + Y) ^ N = ∑ w : Fin N → Bool, wordProd X Y w := by
  induction N with
  | zero =>
    simp [wordProd]
  | succ N ih =>
    rw [pow_succ, ih, Matrix.mul_add, Finset.sum_mul, Finset.sum_mul]
    have hsplit :
        (∑ w : Fin (N + 1) → Bool, wordProd X Y w) =
          (∑ w : Fin N → Bool, wordProd X Y (Fin.snoc w false)) +
            (∑ w : Fin N → Bool, wordProd X Y (Fin.snoc w true)) := by
      let e : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun w => (fun j => w j.castSucc, w (Fin.last N))
          left_inv := fun ⟨w, b⟩ => by
            ext j
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun w => by
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp [Fin.snoc_last]
            · intro i; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_equiv e (fun p => wordProd X Y (e p)) (fun w => wordProd X Y w)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
      rfl
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [wordProd, Fin.snoc_castSucc, Fin.snoc_last]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [wordProd, Fin.snoc_castSucc, Fin.snoc_last]

/-- Negating `Y` multiplies `wordProd X Y w` by `(-1) ^ (wordYCount w)`. -/
private theorem wordProd_neg_right {γ R : Type*} [Fintype γ] [DecidableEq γ] [CommRing R]
    (X Y : Matrix γ γ R) :
    ∀ {N : ℕ} (w : Fin N → Bool),
      wordProd X (-Y) w = (-1 : R) ^ wordYCount w • wordProd X Y w
  | 0, w => by
    simp [wordProd, wordYCount]
  | N + 1, w => by
    have hcnt :
        wordYCount w =
          wordYCount (fun j : Fin N => w j.castSucc) +
            (if w (Fin.last N) = true then 1 else 0) := by
      simp only [wordYCount]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rw [wordProd, wordProd, wordProd_neg_right X Y (fun j => w j.castSucc), hcnt, pow_add]
    cases hlast : w (Fin.last N)
    · simp
    · simp only [↓reduceIte, pow_one, mul_neg, mul_one, Matrix.smul_mul, neg_smul]

/-- **Exact odd-word sign-cancellation identity:**
Summing `(X + Y)^N` and `(X - Y)^N` annihilates every word with an odd number of `Y`s. -/
private theorem add_pow_add_sub_pow_eq_two_smul_even {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] (X Y : Matrix γ γ R) (N : ℕ) :
    (X + Y) ^ N + (X - Y) ^ N =
      (2 : R) • ∑ w ∈ Finset.univ.filter (fun w : Fin N → Bool => Even (wordYCount w)),
        wordProd X Y w := by
  have hsub : X - Y = X + (-Y) := sub_eq_add_neg X Y
  rw [hsub, add_pow_eq_sum_wordProd X Y N, add_pow_eq_sum_wordProd X (-Y) N,
    ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun w : Fin N → Bool => Even (wordYCount w))]
  have hodd :
      ∑ w ∈ Finset.univ.filter (fun w : Fin N → Bool => ¬ Even (wordYCount w)),
        (wordProd X Y w + wordProd X (-Y) w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot : ¬ Even (wordYCount w) := (Finset.mem_filter.mp hw).2
    have hodd' : Odd (wordYCount w) := Nat.not_even_iff_odd.mp hnot
    rw [wordProd_neg_right, hodd'.neg_one_pow, neg_smul, one_smul, add_neg_cancel]
  rw [hodd, add_zero]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hev : Even (wordYCount w) := (Finset.mem_filter.mp hw).2
  rw [wordProd_neg_right, hev.neg_one_pow, one_smul, two_smul]

/-- Under trace involution symmetry `Tr((X + Y)^N) = Tr((X - Y)^N)`, `Tr((X + Y)^N)` collapses
exactly to the sum of traces of words containing an even number of `Y`s. -/
theorem trace_pow_even_eq_sum_even_words {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [IsDomain R] [CharZero R] {X Y : Matrix γ γ R} {N : ℕ}
    (hinv : Matrix.trace ((X + Y) ^ N) = Matrix.trace ((X - Y) ^ N)) :
    Matrix.trace ((X + Y) ^ N) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin N → Bool => Even (wordYCount w)),
        Matrix.trace (wordProd X Y w) := by
  have hsum := congrArg Matrix.trace (add_pow_add_sub_pow_eq_two_smul_even X Y N)
  rw [Matrix.trace_add, ← hinv, ← two_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_sum] at hsum
  exact mul_left_cancel₀ (two_ne_zero : (2 : R) ≠ 0) hsum


/-! ### Section 5: Complete Elementary `p = 2` (`≤ 2n`) and `p = 4` (`≤ 18 n²`) Collapses -/

/-- Exact Frobenius (`p = 2`) identity: `frobeniusSq Γ = ∑ i, frobeniusSq (trieDiff Γ i)`. -/
theorem frobeniusSq_eq_sum_trieDiff {n : ℕ} {A B : Finset (BitString n)} {R : Type*} [CommRing R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) :
    frobeniusSq Γ = ∑ i : Fin n, frobeniusSq (trieDiff Γ i) := by
  have hstep : ∀ k ≤ n,
      frobeniusSq (trieX Γ k) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val), frobeniusSq (trieDiff Γ i) := by
    intro k hk
    induction k with
    | zero =>
      rw [trieX_zero hdisj]
      change schattenTracePow 1 (0 : Matrix A B R) = _
      rw [schattenTracePow_zero_mat one_pos]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge := (Finset.mem_filter.mp hi).2
      omega
    | succ k ih =>
      have hklt : k < n := by omega
      set idx : Fin n := ⟨n - 1 - k, by omega⟩
      rw [trieX_succ Γ hklt]
      have hadd :
          frobeniusSq (trieX Γ k + trieDiff Γ idx) =
            frobeniusSq (trieX Γ k) + frobeniusSq (trieDiff Γ idx) := by
        simp only [frobeniusSq_eq_sum_sq, Matrix.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [trieX, trieDiff]
        have hsub' : n - k = idx.val + 1 := by simp only [idx]; omega
        rw [hsub']
        by_cases h1 : ∀ j : Fin n, j.val < idx.val + 1 → a.val j = b.val j
        · have hnot : ¬ ((∀ j : Fin n, j.val < idx.val → a.val j = b.val j) ∧
              a.val idx ≠ b.val idx) := fun h => h.2 (h1 idx (Nat.lt_succ_self _))
          rw [ite_eq_left h1, ite_eq_right hnot]; ring
        · rw [ite_eq_right h1]; ring
      rw [hadd, ih (by omega)]
      have hfilt :
          (Finset.univ.filter fun i : Fin n => n - (k + 1) ≤ i.val) =
            insert idx (Finset.univ.filter fun i : Fin n => n - k ≤ i.val) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
        omega
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  have hfull := hstep n le_rfl
  rw [trieX_full] at hfull
  simpa using hfull

/-- **Exact `p = 2` adversary ceiling `ADV_{S_2}(A, B)² ≤ 2n`:**
For any disjoint `A, B ⊆ {0, 1}^n` and any matrix `Γ` whose leaf restrictions satisfy
`frobeniusSq (restrictLeaf Γ i c) ≤ M₀`, we have `frobeniusSq Γ ≤ 2 * n * M₀`. -/
theorem frobeniusSq_le_two_mul_n_mul_max_leaf {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisj : Disjoint A B) (Γ : Matrix A B R) (M₀ : R)
    (hM₀ : ∀ (i : Fin n) (c : Bool), frobeniusSq (restrictLeaf Γ i c) ≤ M₀) :
    frobeniusSq Γ ≤ 2 * (n : R) * M₀ := by
  rw [frobeniusSq_eq_sum_trieDiff hdisj]
  have hlayer : ∀ i : Fin n, frobeniusSq (trieDiff Γ i) ≤ 2 * M₀ := by
    intro i
    have hle : frobeniusSq (trieDiff Γ i) ≤ frobeniusSq (disagreementMask Γ i) := by
      simp only [frobeniusSq_eq_sum_sq, trieDiff, disagreementMask]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hne : a.val i ≠ b.val i
      · by_cases hp : ∀ j : Fin n, j.val < i.val → a.val j = b.val j
        · rw [ite_eq_left ⟨hp, hne⟩, ite_eq_left hne]
        · rw [ite_eq_right (fun h => hp h.1), ite_eq_left hne]; simp [sq_nonneg]
      · rw [ite_eq_right (fun h => hne h.2), ite_eq_right hne]
    have hsplit := schattenTracePow_disagreementMask Γ i one_pos
    change frobeniusSq (trieDiff Γ i) ≤ schattenTracePow 1 (disagreementMask Γ i) at hle
    rw [hsplit] at hle
    have h0 := hM₀ i false
    have h1 := hM₀ i true
    linarith
  calc
    ∑ i : Fin n, frobeniusSq (trieDiff Γ i)
        ≤ ∑ _i : Fin n, (2 * M₀) := Finset.sum_le_sum fun i _ => hlayer i
    _ = 2 * (n : R) * M₀ := by simp [Finset.sum_const]; ring

/-- Elementary Frobenius Cauchy-Schwarz inequality over any linearly ordered commutative ring:
`(Tr(Aᵀ * B))² ≤ Tr(Aᵀ * A) * Tr(Bᵀ * B)`. -/
private theorem trace_transpose_mul_sq_le {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (A B : Matrix α β R) :
    (Matrix.trace (Aᵀ * B)) ^ 2 ≤ Matrix.trace (Aᵀ * A) * Matrix.trace (Bᵀ * B) := by
  let f : α × β → R := fun p => A p.1 p.2
  let g : α × β → R := fun p => B p.1 p.2
  have hAB : Matrix.trace (Aᵀ * B) = ∑ p : α × β, f p * g p := by
    rw [trace_transpose_mul_eq_sum, Fintype.sum_prod_type]
  have hAA : Matrix.trace (Aᵀ * A) = ∑ p : α × β, f p * f p := by
    rw [trace_transpose_mul_eq_sum, Fintype.sum_prod_type]
  have hBB : Matrix.trace (Bᵀ * B) = ∑ p : α × β, g p * g p := by
    rw [trace_transpose_mul_eq_sum, Fintype.sum_prod_type]
  rw [hAB, hAA, hBB]
  have hlag :
      0 ≤ ∑ p : α × β, ∑ q : α × β, (f p * g q - f q * g p) ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  have hid :
      (∑ p : α × β, ∑ q : α × β, (f p * g q - f q * g p) ^ 2) =
        2 * ((∑ p : α × β, f p * f p) * (∑ q : α × β, g q * g q) -
          (∑ p : α × β, f p * g p) ^ 2) := by
    have hexp : ∀ p q : α × β,
        (f p * g q - f q * g p) ^ 2 =
          (f p * f p) * (g q * g q) + (f q * f q) * (g p * g p) -
            2 * ((f p * g p) * (f q * g q)) := fun p q => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hid] at hlag
  linarith

/-- Exact trace expansion of `(X + Y)^4 + (X - Y)^4` for any square matrices `X, Y`. -/
private theorem trace_add_four_add_sub_four {γ R : Type*} [Fintype γ] [DecidableEq γ] [CommRing R]
    (X Y : Matrix γ γ R) :
    Matrix.trace ((X + Y) ^ 4) + Matrix.trace ((X - Y) ^ 4) =
      2 * (Matrix.trace (X ^ 4) + 4 * Matrix.trace (X ^ 2 * Y ^ 2) +
        2 * Matrix.trace (X * Y * X * Y) + Matrix.trace (Y ^ 4)) := by
  have h4p : (X + Y) ^ 4 = (X + Y) * (X + Y) * ((X + Y) * (X + Y)) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have h4m : (X - Y) ^ 4 = (X - Y) * (X - Y) * ((X - Y) * (X - Y)) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have hX4 : X ^ 4 = X * X * X * X := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have hY4 : Y ^ 4 = Y * Y * Y * Y := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have hX2Y2 : X ^ 2 * Y ^ 2 = X * X * Y * Y := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have hc1 : Matrix.trace (X * Y * Y * X) = Matrix.trace (X * X * Y * Y) := by
    rw [Matrix.trace_mul_comm (X * Y * Y) X]
    simp only [Matrix.mul_assoc]
  have hc2 : Matrix.trace (Y * X * X * Y) = Matrix.trace (X * X * Y * Y) := by
    calc
      Matrix.trace (Y * X * X * Y)
          = Matrix.trace ((Y * (X * X)) * Y) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Y * (Y * (X * X))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Y * Y) * (X * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((X * X) * (Y * Y)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (X * X * Y * Y) := by simp only [Matrix.mul_assoc]
  have hc3 : Matrix.trace (Y * Y * X * X) = Matrix.trace (X * X * Y * Y) := by
    have : Y * Y * X * X = (Y * Y) * (X * X) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hc4 : Matrix.trace (Y * X * Y * X) = Matrix.trace (X * Y * X * Y) := by
    rw [Matrix.trace_mul_comm (Y * X * Y) X]
    simp only [Matrix.mul_assoc]
  rw [h4p, h4m, hX4, hY4, hX2Y2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.mul_assoc] at hc1 hc2 hc3 hc4 ⊢
  rw [hc1, hc2, hc3, hc4]
  ring

/-- For symmetric `X, Y`, `Tr(X^2 * Y^2) ≥ 0`. -/
private theorem trace_sq_mul_sq_nonneg {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    0 ≤ Matrix.trace (X ^ 2 * Y ^ 2) := by
  have heq : Matrix.trace ((X * Y)ᵀ * (X * Y)) = Matrix.trace (X ^ 2 * Y ^ 2) := by
    rw [Matrix.transpose_mul, hX, hY, sq, sq]
    calc
      Matrix.trace (Y * X * (X * Y))
          = Matrix.trace (Y * (X * X) * Y) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Y * Y * (X * X)) := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (X * X * (Y * Y)) := by rw [Matrix.trace_mul_comm]
  rw [← heq]
  exact trace_transpose_mul_self_nonneg (X * Y)

/-- For symmetric `X, Y`, `|Tr(X * Y * X * Y)| ≤ Tr(X^2 * Y^2)`. -/
private theorem abs_trace_xyxy_le {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    |Matrix.trace (X * Y * X * Y)| ≤ Matrix.trace (X ^ 2 * Y ^ 2) := by
  have hcs := trace_transpose_mul_sq_le (Y * X) (X * Y)
  have hl : (Y * X)ᵀ * (X * Y) = X * Y * X * Y := by
    rw [Matrix.transpose_mul, hX, hY]; simp only [Matrix.mul_assoc]
  have hr1 : Matrix.trace ((Y * X)ᵀ * (Y * X)) = Matrix.trace (X ^ 2 * Y ^ 2) := by
    rw [Matrix.transpose_mul, hX, hY, sq, sq]
    calc
      Matrix.trace (X * Y * (Y * X))
          = Matrix.trace (X * (Y * Y) * X) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (X * X * (Y * Y)) := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hr2 : Matrix.trace ((X * Y)ᵀ * (X * Y)) = Matrix.trace (X ^ 2 * Y ^ 2) := by
    rw [Matrix.transpose_mul, hX, hY, sq, sq]
    calc
      Matrix.trace (Y * X * (X * Y))
          = Matrix.trace (Y * (X * X) * Y) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Y * Y * (X * X)) := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (X * X * (Y * Y)) := by rw [Matrix.trace_mul_comm]
  rw [hl, hr1, hr2, ← sq] at hcs
  have hnn := trace_sq_mul_sq_nonneg hX hY
  exact abs_le_of_sq_le_sq hcs hnn

/-- For symmetric `X, Y`, `(Tr(X^2 * Y^2))² ≤ Tr(X^4) * Tr(Y^4)`. -/
private theorem trace_sq_mul_sq_sq_le {γ R : Type*} [Fintype γ] [DecidableEq γ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {X Y : Matrix γ γ R} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (Matrix.trace (X ^ 2 * Y ^ 2)) ^ 2 ≤ Matrix.trace (X ^ 4) * Matrix.trace (Y ^ 4) := by
  have hcs := trace_transpose_mul_sq_le (X ^ 2) (Y ^ 2)
  rw [transpose_pow_of_symm hX 2, transpose_pow_of_symm hY 2] at hcs
  have hX4 : X ^ 2 * X ^ 2 = X ^ 4 := by rw [← pow_add]
  have hY4 : Y ^ 2 * Y ^ 2 = Y ^ 4 := by rw [← pow_add]
  rw [hX4, hY4] at hcs
  exact hcs

/-- Midpoint convexity of `M ↦ schattenTracePow 2 M` over any linearly ordered field. -/
theorem schatten4_midpoint_convex {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Matrix α β R) :
    schattenTracePow 2 ((1 / 2 : R) • (A + B)) ≤
      (1 / 2 : R) * (schattenTracePow 2 A + schattenTracePow 2 B) := by
  classical
  let X : Matrix (α ⊕ β) (α ⊕ β) R := (1 / 2 : R) • hermDilation (A + B)
  let Y : Matrix (α ⊕ β) (α ⊕ β) R := (1 / 2 : R) • hermDilation (A - B)
  have hX : Xᵀ = X := by
    simp only [X, Matrix.transpose_smul, hermDilation_transpose]
  have hY : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_smul, hermDilation_transpose]
  have hXYp : X + Y = hermDilation A := by
    ext i j
    simp only [X, Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hermDilation_add, hermDilation_sub, Matrix.sub_apply]
    ring
  have hXYm : X - Y = hermDilation B := by
    ext i j
    simp only [X, Y, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hermDilation_add, hermDilation_sub, Matrix.add_apply]
    ring
  have hexp := trace_add_four_add_sub_four X Y
  rw [hXYp, hXYm] at hexp
  have htrA : Matrix.trace ((hermDilation A) ^ 4) = 2 * schattenTracePow 2 A :=
    trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) A
  have htrB : Matrix.trace ((hermDilation B) ^ 4) = 2 * schattenTracePow 2 B :=
    trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) B
  have htrX : Matrix.trace (X ^ 4) = 2 * schattenTracePow 2 ((1 / 2 : R) • (A + B)) := by
    have : X = hermDilation ((1 / 2 : R) • (A + B)) := by
      simp only [X, hermDilation_smul]
    rw [this]
    exact trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) _
  have htrY : 0 ≤ Matrix.trace (Y ^ 4) := by
    have : Y = hermDilation ((1 / 2 : R) • (A - B)) := by
      simp only [Y, hermDilation_smul]
    rw [this, trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0)]
    linarith [schattenTracePow_nonneg 2 ((1 / 2 : R) • (A - B))]
  have hsqnn := trace_sq_mul_sq_nonneg hX hY
  have habs := abs_trace_xyxy_le hX hY
  have hlo : -Matrix.trace (X ^ 2 * Y ^ 2) ≤ Matrix.trace (X * Y * X * Y) := (abs_le.mp habs).1
  linarith

/-- Diagonal-block pinching onto pairs `(a, b)` sharing the same `r`-bit tag. -/
@[expose] def blockPinch {α β R : Type*} [Zero R] (r : ℕ)
    (tagA : α → Fin r → Bool) (tagB : β → Fin r → Bool) (M : Matrix α β R) : Matrix α β R :=
  fun a b => if tagA a = tagB b then M a b else 0

/-- **Exact `S_4` diagonal-block pinching inequality:**
Proved by peeling one tag bit at a time via midpoint convexity and diagonal-sign invariance. -/
theorem schatten4_blockPinch_le {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ (r : ℕ) (tagA : α → Fin r → Bool) (tagB : β → Fin r → Bool) (M : Matrix α β R),
      schattenTracePow 2 (blockPinch r tagA tagB M) ≤ schattenTracePow 2 M
  | 0, tagA, tagB, M => by
    have heq : blockPinch 0 tagA tagB M = M := by
      ext a b
      simp [blockPinch, Subsingleton.elim (tagA a) (tagB b)]
    rw [heq]
  | r + 1, tagA, tagB, M => by
    classical
    let tagA' : α → Fin r → Bool := fun a j => tagA a j.castSucc
    let tagB' : β → Fin r → Bool := fun b j => tagB b j.castSucc
    let M' : Matrix α β R := blockPinch r tagA' tagB' M
    let PA : α → Bool := fun a => tagA a (Fin.last r)
    let PB : β → Bool := fun b => tagB b (Fin.last r)
    have hstep :
        blockPinch (r + 1) tagA tagB M =
          (1 / 2 : R) • (M' + signDiag PA * M' * signDiag PB) := by
      ext a b
      simp only [blockPinch, M', tagA', tagB', PA, PB, signDiag, Matrix.smul_apply,
        Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
      by_cases hp : (fun j : Fin r => tagA a j.castSucc) = (fun j : Fin r => tagB b j.castSucc)
      · by_cases hbit : tagA a (Fin.last r) = tagB b (Fin.last r)
        · have hall : tagA a = tagB b :=
            funext fun j => Fin.lastCases hbit (fun i => congrFun hp i) j
          rw [ite_eq_left hall, ite_eq_left hp]
          rcases Bool.eq_false_or_eq_true (tagB b (Fin.last r)) with hb | hb
          · simp [hbit, hb]
            ring
          · simp [hbit, hb]
            ring
        · have hne : tagA a ≠ tagB b := fun h => hbit (congrFun h (Fin.last r))
          rw [ite_eq_right hne, ite_eq_left hp]
          rcases Bool.eq_false_or_eq_true (tagA a (Fin.last r)) with ha | ha <;>
            rcases Bool.eq_false_or_eq_true (tagB b (Fin.last r)) with hb | hb
          · exact absurd (ha.trans hb.symm) hbit
          · simp [ha, hb]
          · simp [ha, hb]
          · exact absurd (ha.trans hb.symm) hbit
      · have hne : tagA a ≠ tagB b := fun h => hp (funext fun j => congrFun h j.castSucc)
        rw [ite_eq_right hne, ite_eq_right hp]
        simp
    rw [hstep]
    have hconv := schatten4_midpoint_convex M' (signDiag PA * M' * signDiag PB)
    rw [schattenTracePow_diag_sign_mul] at hconv
    have hih := schatten4_blockPinch_le r tagA' tagB' M
    linarith

/-- Each binary-trie difference layer `trieDiff Γ i` is a diagonal-block pinching of
`disagreementMask Γ i`, so `‖trieDiff Γ i‖_{S_4}^4 ≤ ‖disagreementMask Γ i‖_{S_4}^4`. -/
theorem schatten4_trieDiff_le {n : ℕ} {A B : Finset (BitString n)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (Γ : Matrix A B R) (i : Fin n) :
    schattenTracePow 2 (trieDiff Γ i) ≤ schattenTracePow 2 (disagreementMask Γ i) := by
  let tagA : A → Fin i.val → Bool := fun a j => a.val ⟨j.val, lt_trans j.isLt i.isLt⟩
  let tagB : B → Fin i.val → Bool := fun b j => b.val ⟨j.val, lt_trans j.isLt i.isLt⟩
  have heq : trieDiff Γ i = blockPinch i.val tagA tagB (disagreementMask Γ i) := by
    ext a b
    simp only [trieDiff, blockPinch, disagreementMask, tagA, tagB]
    have hiff :
        (∀ j : Fin n, j.val < i.val → a.val j = b.val j) ↔
          (fun j : Fin i.val => a.val ⟨j.val, lt_trans j.isLt i.isLt⟩) =
            (fun j : Fin i.val => b.val ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
      constructor
      · intro h; ext j; exact h ⟨j.val, lt_trans j.isLt i.isLt⟩ j.isLt
      · intro h j hj; exact congrFun h ⟨j.val, hj⟩
    by_cases hp : ∀ j : Fin n, j.val < i.val → a.val j = b.val j
    · by_cases hne : a.val i ≠ b.val i
      · rw [ite_eq_left ⟨hp, hne⟩, ite_eq_left (hiff.mp hp), ite_eq_left hne]
      · rw [ite_eq_right (fun h => hne h.2), ite_eq_left (hiff.mp hp), ite_eq_right hne]
    · rw [ite_eq_right (fun h => hp h.1), ite_eq_right (mt hiff.mpr hp)]
  rw [heq]
  exact schatten4_blockPinch_le i.val tagA tagB (disagreementMask Γ i)

/-- **Elementary `p = 4` 2-uniform smoothness step under involution symmetry:**
If `‖X + d‖_{S_4}^4 = ‖X - d‖_{S_4}^4`, then
`√(‖X + d‖_{S_4}^4) ≤ √(‖X‖_{S_4}^4) + 3 * √(‖d‖_{S_4}^4)`. -/
theorem sqrt_schatten4_add_le_of_involution {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {X d : Matrix α β ℝ}
    (hinv : schattenTracePow 2 (X + d) = schattenTracePow 2 (X - d)) :
    Real.sqrt (schattenTracePow 2 (X + d)) ≤
      Real.sqrt (schattenTracePow 2 X) + 3 * Real.sqrt (schattenTracePow 2 d) := by
  classical
  let Xh := hermDilation X
  let dh := hermDilation d
  have hXh : Xhᵀ = Xh := hermDilation_transpose X
  have hdh : dhᵀ = dh := hermDilation_transpose d
  have hexp := trace_add_four_add_sub_four Xh dh
  have hp : Xh + dh = hermDilation (X + d) := (hermDilation_add X d).symm
  have hm : Xh - dh = hermDilation (X - d) := (hermDilation_sub X d).symm
  rw [hp, hm] at hexp
  have htrp : Matrix.trace ((hermDilation (X + d)) ^ 4) = 2 * schattenTracePow 2 (X + d) :=
    trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) (X + d)
  have htrm : Matrix.trace ((hermDilation (X - d)) ^ 4) = 2 * schattenTracePow 2 (X - d) :=
    trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) (X - d)
  have htrX : Matrix.trace (Xh ^ 4) = 2 * schattenTracePow 2 X :=
    trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) X
  have htrd : Matrix.trace (dh ^ 4) = 2 * schattenTracePow 2 d :=
    trace_hermDilation_pow_two_mul (by decide : (2 : ℕ) ≠ 0) d
  have hxy : Matrix.trace (Xh * dh * Xh * dh) ≤ Matrix.trace (Xh ^ 2 * dh ^ 2) :=
    (abs_le.mp (abs_trace_xyxy_le hXh hdh)).2
  have hcs_sq := trace_sq_mul_sq_sq_le hXh hdh
  have hXnn : 0 ≤ schattenTracePow 2 X := schattenTracePow_nonneg 2 X
  have hdnn : 0 ≤ schattenTracePow 2 d := schattenTracePow_nonneg 2 d
  have hcs : Matrix.trace (Xh ^ 2 * dh ^ 2) ≤
      2 * Real.sqrt (schattenTracePow 2 X) * Real.sqrt (schattenTracePow 2 d) := by
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (schattenTracePow 2 X) * Real.sqrt (schattenTracePow 2 d) :=
      by positivity
    have hsq : (Matrix.trace (Xh ^ 2 * dh ^ 2)) ^ 2 ≤
        (2 * Real.sqrt (schattenTracePow 2 X) * Real.sqrt (schattenTracePow 2 d)) ^ 2 := by
      calc
        (Matrix.trace (Xh ^ 2 * dh ^ 2)) ^ 2
            ≤ Matrix.trace (Xh ^ 4) * Matrix.trace (dh ^ 4) := hcs_sq
        _ = 4 * (schattenTracePow 2 X * schattenTracePow 2 d) := by rw [htrX, htrd]; ring
        _ = (2 * Real.sqrt (schattenTracePow 2 X) * Real.sqrt (schattenTracePow 2 d)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hXnn, Real.sq_sqrt hdnn]; ring
    exact le_of_sq_le_sq hsq hrhs_nn
  have hbound :
      schattenTracePow 2 (X + d) ≤
        (Real.sqrt (schattenTracePow 2 X) + 3 * Real.sqrt (schattenTracePow 2 d)) ^ 2 := by
    have hsq_exp :
        (Real.sqrt (schattenTracePow 2 X) + 3 * Real.sqrt (schattenTracePow 2 d)) ^ 2 =
          schattenTracePow 2 X +
            6 * Real.sqrt (schattenTracePow 2 X) * Real.sqrt (schattenTracePow 2 d) +
            9 * schattenTracePow 2 d := by
      ring_nf
      rw [Real.sq_sqrt hXnn, Real.sq_sqrt hdnn]
    linarith
  have hrnn : 0 ≤ Real.sqrt (schattenTracePow 2 X) + 3 * Real.sqrt (schattenTracePow 2 d) := by
    positivity
  exact Real.sqrt_le_iff.mpr ⟨hrnn, hbound⟩

/-- **Complete self-contained `p = 4` adversary ceiling:**
For any disjoint `A, B ⊆ {0, 1}^n` and any `Γ : Matrix A B ℝ` with
`schattenTracePow 2 (restrictLeaf Γ i c) ≤ M₀`, we have
`schattenTracePow 2 Γ ≤ 18 * n ^ 2 * M₀` (equivalently `ADV_{S_4}(A, B)² ≤ 3 √2 n`). -/
theorem schatten4_le_eighteen_mul_sq_mul_max_leaf {n : ℕ} {A B : Finset (BitString n)}
    (hdisj : Disjoint A B) (Γ : Matrix A B ℝ) {M₀ : ℝ}
    (hM₀ : ∀ (i : Fin n) (c : Bool), schattenTracePow 2 (restrictLeaf Γ i c) ≤ M₀) :
    schattenTracePow 2 Γ ≤ 18 * (n : ℝ) ^ 2 * M₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : Γ = 0 := by
      rw [← trieX_full Γ, trieX_zero hdisj]
    rw [hzero, schattenTracePow_zero_mat (by decide : 0 < 2)]
    simp
  have hM₀nn : 0 ≤ M₀ :=
    (schattenTracePow_nonneg 2 (restrictLeaf Γ ⟨0, hn⟩ false)).trans (hM₀ ⟨0, hn⟩ false)
  have hlayer : ∀ i : Fin n,
      Real.sqrt (schattenTracePow 2 (trieDiff Γ i)) ≤ Real.sqrt (2 * M₀) := by
    intro i
    refine Real.sqrt_le_sqrt ?_
    calc
      schattenTracePow 2 (trieDiff Γ i)
          ≤ schattenTracePow 2 (disagreementMask Γ i) := schatten4_trieDiff_le Γ i
      _ = schattenTracePow 2 (restrictLeaf Γ i false) +
            schattenTracePow 2 (restrictLeaf Γ i true) :=
          schattenTracePow_disagreementMask Γ i (by decide : 0 < 2)
      _ ≤ M₀ + M₀ := add_le_add (hM₀ i false) (hM₀ i true)
      _ = 2 * M₀ := by ring
  have htel : ∀ k ≤ n,
      Real.sqrt (schattenTracePow 2 (trieX Γ k)) ≤ 3 * (k : ℝ) * Real.sqrt (2 * M₀) := by
    intro k hk
    induction k with
    | zero =>
      rw [trieX_zero hdisj, schattenTracePow_zero_mat (by decide : 0 < 2)]
      simp
    | succ k ih =>
      have hklt : k < n := by omega
      set idx : Fin n := ⟨n - 1 - k, by omega⟩
      rw [trieX_succ Γ hklt]
      have hstep := sqrt_schatten4_add_le_of_involution (schattenTracePow_trie_involution 2 Γ hklt)
      have hih := ih (by omega)
      have hl := hlayer idx
      cast_linarith
  have hfull := htel n le_rfl
  rw [trieX_full] at hfull
  have hnn : 0 ≤ schattenTracePow 2 Γ := schattenTracePow_nonneg 2 Γ
  have hsq : (Real.sqrt (schattenTracePow 2 Γ)) ^ 2 ≤ (3 * (n : ℝ) * Real.sqrt (2 * M₀)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hfull 2
  rw [Real.sq_sqrt hnn, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith


/-! ### Section 6: Partial Matching Matrices & Exact `2n` `PARITY_n` Tightness -/

/-- Any `{0, 1}`-valued diagonal matrix is idempotent for positive powers. -/
private theorem diagonal_ite_one_zero_pow {β R : Type*} [Fintype β] [DecidableEq β] [Semiring R]
    (p : β → Prop) [DecidablePred p] {m : ℕ} (hm : 0 < m) :
    (Matrix.diagonal fun b : β => if p b then (1 : R) else 0) ^ m =
      Matrix.diagonal fun b : β => if p b then (1 : R) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    ext b₁ b₂
    simp only [Matrix.diagonal_apply]
    by_cases h12 : b₁ = b₂
    · rw [ite_eq_left h12, ite_eq_left h12]
      by_cases h : p b₁
      · rw [ite_eq_left h, mul_one]
      · rw [ite_eq_right h, mul_zero]
    · rw [ite_eq_right h12, ite_eq_right h12]

/-- Indicator matrix of a partial matching indexed by `ι` with row map `eA` and column map `eB`. -/
@[expose] def matchingMatrix {ι α β R : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    [Zero R] [One R] (eA : ι → α) (eB : ι → β) : Matrix α β R :=
  fun a b => if ∃ r : ι, eA r = a ∧ eB r = b then 1 else 0

/-- If a unique matching edge `r₀` lies in leaf rectangle `X_{j, d}`, then `restrictLeaf`
collapses `matchingMatrix eA eB` to the `1`-edge matching on `(eA r₀, eB r₀)`. -/
private theorem matchingMatrix_restrictLeaf_eq_unit {n : ℕ} {A B : Finset (BitString n)}
    {ι R : Type*} [Fintype ι] [Zero R] [One R]
    {eA : ι → A} {eB : ι → B} {j : Fin n} {d : Bool} {r₀ : ι}
    (hr₀ : (eA r₀).val j = d ∧ (eB r₀).val j = !d)
    (huniq : ∀ r : ι, (eA r).val j = d ∧ (eB r).val j = !d → r = r₀) :
    restrictLeaf (matchingMatrix (R := R) eA eB) j d =
      matchingMatrix (fun _ : Unit => eA r₀) (fun _ : Unit => eB r₀) := by
  ext a b
  simp only [restrictLeaf, matchingMatrix]
  by_cases hmem : a.val j = d ∧ b.val j = !d
  · rw [ite_eq_left hmem]
    have hiff :
        (∃ r : ι, eA r = a ∧ eB r = b) ↔ (∃ _ : Unit, eA r₀ = a ∧ eB r₀ = b) := by
      constructor
      · rintro ⟨r, rfl, rfl⟩
        have hreq : r = r₀ := huniq r hmem
        exact ⟨(), hreq ▸ rfl, hreq ▸ rfl⟩
      · rintro ⟨_, hA, hB⟩
        exact ⟨r₀, hA, hB⟩
    by_cases hex : ∃ r : ι, eA r = a ∧ eB r = b
    · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
    · rw [ite_eq_right hex, ite_eq_right (mt hiff.mpr hex)]
  · rw [ite_eq_right hmem]
    have hnot : ¬ ∃ _ : Unit, eA r₀ = a ∧ eB r₀ = b := by
      rintro ⟨_, rfl, rfl⟩
      exact hmem hr₀
    rw [ite_eq_right hnot]

/-- For any injective `eA` and `eB`, `Mᵀ * M` is the diagonal projector onto the range of `eB`. -/
theorem matchingMatrix_transpose_mul_self {ι α β R : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq β] [CommSemiring R]
    {eA : ι → α} {eB : ι → β} (heA : Function.Injective eA) (heB : Function.Injective eB) :
    (matchingMatrix (R := R) eA eB)ᵀ * matchingMatrix eA eB =
      Matrix.diagonal fun b => if ∃ r : ι, eB r = b then (1 : R) else 0 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matchingMatrix, Matrix.diagonal_apply]
  by_cases h1 : ∃ r : ι, eB r = b₁
  · rcases h1 with ⟨r₁, hr₁⟩
    rw [Finset.sum_eq_single (eA r₁)]
    · by_cases h12 : b₁ = b₂
      · subst h12
        have hex : ∃ r : ι, eA r = eA r₁ ∧ eB r = b₁ := ⟨r₁, rfl, hr₁⟩
        have hex' : ∃ r : ι, eB r = b₁ := ⟨r₁, hr₁⟩
        rw [ite_eq_left hex, ite_eq_left rfl, ite_eq_left hex', mul_one]
      · have hnot : ¬ ∃ r : ι, eA r = eA r₁ ∧ eB r = b₂ := by
          rintro ⟨r, hra, hrb⟩
          have : r = r₁ := heA hra
          subst this
          exact h12 (hr₁.symm.trans hrb)
        simp [h12, hnot]
    · intro a _ hane
      have hnot : ¬ ∃ r : ι, eA r = a ∧ eB r = b₁ := by
        rintro ⟨r, hra, hrb⟩
        have : r = r₁ := heB (hrb.trans hr₁.symm)
        subst this
        exact hane hra.symm
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hsum :
        (∑ a : α, (if ∃ r, eA r = a ∧ eB r = b₁ then (1 : R) else 0) *
          (if ∃ r, eA r = a ∧ eB r = b₂ then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ¬ ∃ r : ι, eA r = a ∧ eB r = b₁ := fun ⟨r, _, hrb⟩ => h1 ⟨r, hrb⟩
      simp [this]
    rw [hsum]
    by_cases h12 : b₁ = b₂
    · rw [ite_eq_left h12, ite_eq_right h1]
    · rw [ite_eq_right h12]

/-- Exact Schatten-`2m` trace power of any injective partial matching is `Fintype.card ι` for all
`m ≥ 1`. -/
theorem matchingMatrix_schattenTracePow {ι α β R : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommSemiring R] {eA : ι → α} {eB : ι → β}
    (heA : Function.Injective eA) (heB : Function.Injective eB) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (matchingMatrix (R := R) eA eB) = (Fintype.card ι : R) := by
  rw [schattenTracePow, matchingMatrix_transpose_mul_self heA heB,
    diagonal_ite_one_zero_pow _ hm, Matrix.trace_diagonal]
  have hcard :
      (∑ b : β, if ∃ r : ι, eB r = b then (1 : R) else 0) =
        ((Finset.univ.image eB).card : R) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    congr 1
    ext b
    simp
  rw [hcard, Finset.card_image_of_injective _ heB, Finset.card_univ]

/-- Exact rank of any injective partial matching over any field `F` is `Fintype.card ι`. -/
theorem matchingMatrix_rank {ι α β F : Type*}
    [Fintype ι] [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    [Field F] {eA : ι → α} {eB : ι → β}
    (heA : Function.Injective eA) (heB : Function.Injective eB) :
    (matchingMatrix (R := F) eA eB).rank = Fintype.card ι := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hle : (matchingMatrix (R := F) eA eB).rank ≤ Fintype.card ι := by
    let P : Matrix α ι F := fun a r => if eA r = a then 1 else 0
    let Q : Matrix ι β F := fun r b => if eB r = b then 1 else 0
    have hfac : matchingMatrix (R := F) eA eB = P * Q := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [matchingMatrix, P, Q]
      by_cases h : ∃ r : ι, eA r = a ∧ eB r = b
      · rcases h with ⟨r₀, hrA, hrB⟩
        rw [Finset.sum_eq_single r₀]
        · simp [hrA, hrB, show ∃ r, eA r = a ∧ eB r = b from ⟨r₀, hrA, hrB⟩]
        · intro r _ hrne
          have : eA r ≠ a := fun h' => hrne (heA (h'.trans hrA.symm))
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hA : eA r = a
        · have hB : eB r ≠ b := fun hB => h ⟨r, hA, hB⟩
          simp [hA, hB]
        · simp [hA]
    rw [hfac]
    exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  have hge : Fintype.card ι ≤ (matchingMatrix (R := F) eA eB).rank := by
    have hmul := Matrix.rank_mul_le_right (matchingMatrix (R := F) eA eB)ᵀ
      (matchingMatrix (R := F) eA eB)
    rw [matchingMatrix_transpose_mul_self heA heB, Matrix.rank_diagonal] at hmul
    have hcard :
        Fintype.card {b : β // (if ∃ r : ι, eB r = b then (1 : F) else 0) ≠ 0} =
          Fintype.card ι := by
      let e : ι ≃ {b : β // (if ∃ r : ι, eB r = b then (1 : F) else 0) ≠ 0} :=
        { toFun := fun r => ⟨eB r, by
            have : ∃ r', eB r' = eB r := ⟨r, rfl⟩
            rw [ite_eq_left this]; exact one_ne_zero⟩
          invFun := fun b => Classical.choose (show ∃ r', eB r' = b.val by
            by_contra h
            exact b.property (ite_eq_right h))
          left_inv := fun r => heB (Classical.choose_spec (show ∃ r', eB r' = eB r from ⟨r, rfl⟩))
          right_inv := fun b => Subtype.ext (Classical.choose_spec (show ∃ r', eB r' = b.val by
            by_contra h
            exact b.property (ite_eq_right h))) }
      exact (Fintype.card_congr e).symm
    omega
  exact le_antisymm hle hge



/-- Cyclic index shift `(i + k) mod n` on `Fin n` (for `n ≥ 1`). -/
private def cyclicShift {n : ℕ} (hn : 0 < n) (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩

private theorem cyclicShift_val {n : ℕ} (hn : 0 < n) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    (i.val + k < n ∧ (cyclicShift hn i k).val = i.val + k) ∨
      (n ≤ i.val + k ∧ (cyclicShift hn i k).val = i.val + k - n) := by
  simp only [cyclicShift]
  by_cases hlt : i.val + k < n
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
  · have hsub : i.val + k - n < n := by have := i.isLt; omega
    exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]⟩

private def cyclicRowVec {n : ℕ} (hn : 0 < n) (p : Fin n × Bool) : BitString n :=
  match p.2 with
  | false => fun j => decide (j = p.1)
  | true => fun j =>
      decide (j = p.1 ∨ j = cyclicShift hn p.1 1 ∨ j = cyclicShift hn p.1 2)

private def cyclicColVec {n : ℕ} (hn : 0 < n) (p : Fin n × Bool) : BitString n :=
  match p.2 with
  | false => fun j => decide (j = p.1 ∨ j = cyclicShift hn p.1 1)
  | true => fun j => decide (j = p.1 ∨ j = cyclicShift hn p.1 2)

private theorem cyclicRowVec_mem_parityOnes {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) :
    cyclicRowVec (by omega) p ∈ parityOnes n := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  have hi := i.isLt
  cases c
  · have hfilt :
        (Finset.univ.filter fun j : Fin n => cyclicRowVec hn0 (i, false) j = true) = {i} := by
      ext j; simp [cyclicRowVec]
    rw [parityOnes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Cslib.parity, Cslib.parityOn, hfilt, Finset.card_singleton]
    decide
  · let i1 := cyclicShift hn0 i 1
    let i2 := cyclicShift hn0 i 2
    have hv1 := cyclicShift_val hn0 i (k := 1) (by omega)
    have hv2 := cyclicShift_val hn0 i (k := 2) (by omega)
    have h01 : i ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      dsimp only [i1] at this
      omega
    have h02 : i ≠ i2 := by
      intro h
      have := congrArg Fin.val h
      dsimp only [i2] at this
      omega
    have h12 : i1 ≠ i2 := by
      intro h
      have := congrArg Fin.val h
      dsimp only [i1, i2] at this
      omega
    have hfilt :
        (Finset.univ.filter fun j : Fin n => cyclicRowVec hn0 (i, true) j = true) =
          {i, i1, i2} := by
      ext j
      simp [cyclicRowVec, i1, i2]
    have hcard : ({i, i1, i2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    rw [parityOnes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Cslib.parity, Cslib.parityOn, hfilt, hcard]
    decide

private theorem twoPoint_mem_parityZeros {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (fun k : Fin n => decide (k = i ∨ k = j)) ∈ parityZeros n := by
  have hfilt :
      (Finset.univ.filter fun k : Fin n => decide (k = i ∨ k = j) = true) = {i, j} := by
    ext k; simp
  rw [parityZeros, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Cslib.parity, Cslib.parityOn, hfilt, Finset.card_pair hij]
  decide

private theorem cyclicColVec_mem_parityZeros {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) :
    cyclicColVec (by omega) p ∈ parityZeros n := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  have hi := i.isLt
  cases c
  · have hv1 := cyclicShift_val hn0 i (k := 1) (by omega)
    exact twoPoint_mem_parityZeros fun h => by
      have h' : i.val = (cyclicShift hn0 i 1).val := congrArg Fin.val h
      omega
  · have hv2 := cyclicShift_val hn0 i (k := 2) (by omega)
    exact twoPoint_mem_parityZeros fun h => by
      have h' : i.val = (cyclicShift hn0 i 2).val := congrArg Fin.val h
      omega

private theorem cyclicRowVec_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (cyclicRowVec (n := n) (by omega)) := by
  have hn0 : 0 < n := by omega
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  have hi1 := i₁.isLt
  have hi2 := i₂.isLt
  have hv11 := cyclicShift_val hn0 i₁ (k := 1) (by omega)
  have hv12 := cyclicShift_val hn0 i₁ (k := 2) (by omega)
  have hv21 := cyclicShift_val hn0 i₂ (k := 1) (by omega)
  have hv22 := cyclicShift_val hn0 i₂ (k := 2) (by omega)
  cases c₁ <;> cases c₂
  · have h0 : cyclicRowVec hn0 (i₂, false) i₁ = true := by
      rw [← h]
      simp [cyclicRowVec]
    simp only [cyclicRowVec, decide_eq_true_eq] at h0
    exact Prod.ext h0 rfl
  · exfalso
    have h0 : cyclicRowVec hn0 (i₁, false) i₂ = true := by
      rw [h]
      simp [cyclicRowVec]
    have h1 : cyclicRowVec hn0 (i₁, false) (cyclicShift hn0 i₂ 1) = true := by
      rw [h]
      simp [cyclicRowVec]
    simp only [cyclicRowVec, decide_eq_true_eq] at h0 h1
    have hval := congrArg Fin.val (h0.trans h1.symm)
    omega
  · exfalso
    have h0 : cyclicRowVec hn0 (i₂, false) i₁ = true := by
      rw [← h]
      simp [cyclicRowVec]
    have h1 : cyclicRowVec hn0 (i₂, false) (cyclicShift hn0 i₁ 1) = true := by
      rw [← h]
      simp [cyclicRowVec]
    simp only [cyclicRowVec, decide_eq_true_eq] at h0 h1
    have hval := congrArg Fin.val (h0.trans h1.symm)
    omega
  · have h0 : cyclicRowVec hn0 (i₂, true) i₁ = true := by
      rw [← h]
      simp [cyclicRowVec]
    have h1 : cyclicRowVec hn0 (i₂, true) (cyclicShift hn0 i₁ 1) = true := by
      rw [← h]
      simp [cyclicRowVec]
    have h2 : cyclicRowVec hn0 (i₂, true) (cyclicShift hn0 i₁ 2) = true := by
      rw [← h]
      simp [cyclicRowVec]
    simp only [cyclicRowVec, decide_eq_true_eq, Fin.ext_iff] at h0 h1 h2
    change i₁.val = i₂.val ∨ i₁.val = (cyclicShift hn0 i₂ 1).val ∨
      i₁.val = (cyclicShift hn0 i₂ 2).val at h0
    change (cyclicShift hn0 i₁ 1).val = i₂.val ∨
      (cyclicShift hn0 i₁ 1).val = (cyclicShift hn0 i₂ 1).val ∨
      (cyclicShift hn0 i₁ 1).val = (cyclicShift hn0 i₂ 2).val at h1
    change (cyclicShift hn0 i₁ 2).val = i₂.val ∨
      (cyclicShift hn0 i₁ 2).val = (cyclicShift hn0 i₂ 1).val ∨
      (cyclicShift hn0 i₁ 2).val = (cyclicShift hn0 i₂ 2).val at h2
    have hi : i₁.val = i₂.val := by omega
    exact Prod.ext (Fin.ext hi) rfl

private theorem cyclicPair_eq_of_shift {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {i₁ i₂ : Fin n}
    (h : (fun j : Fin n => decide (j = i₁ ∨ j = cyclicShift (by omega) i₁ k)) =
      (fun j : Fin n => decide (j = i₂ ∨ j = cyclicShift (by omega) i₂ k))) :
    i₁ = i₂ := by
  have hn0 : 0 < n := by omega
  have hi1 := i₁.isLt
  have hi2 := i₂.isLt
  have hv1 := cyclicShift_val hn0 i₁ (k := k) (by omega)
  have hv2 := cyclicShift_val hn0 i₂ (k := k) (by omega)
  have h0 : decide (i₁ = i₂ ∨ i₁ = cyclicShift hn0 i₂ k) = true := by
    have := congrFun h i₁
    simp only [true_or, decide_true, Bool.true_eq, decide_eq_true_eq] at this
    exact decide_eq_true this
  have h1 : decide (cyclicShift hn0 i₁ k = i₂ ∨
      cyclicShift hn0 i₁ k = cyclicShift hn0 i₂ k) = true := by
    have := congrFun h (cyclicShift hn0 i₁ k)
    simp only [or_true, decide_true, Bool.true_eq, decide_eq_true_eq] at this
    exact decide_eq_true this
  simp only [decide_eq_true_eq, Fin.ext_iff] at h0 h1
  exact Fin.ext (by omega)

private theorem cyclicColVec_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (cyclicColVec (n := n) (by omega)) := by
  have hn0 : 0 < n := by omega
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  have hi1 := i₁.isLt
  have hi2 := i₂.isLt
  have hv11 := cyclicShift_val hn0 i₁ (k := 1) (by omega)
  have hv12 := cyclicShift_val hn0 i₁ (k := 2) (by omega)
  have hv21 := cyclicShift_val hn0 i₂ (k := 1) (by omega)
  have hv22 := cyclicShift_val hn0 i₂ (k := 2) (by omega)
  cases c₁ <;> cases c₂
  · exact Prod.ext (cyclicPair_eq_of_shift hn (by omega) (by omega) h) rfl
  · exfalso
    have h0 : cyclicColVec hn0 (i₂, true) i₁ = true := by rw [← h]; simp [cyclicColVec]
    have h1 : cyclicColVec hn0 (i₂, true) (cyclicShift hn0 i₁ 1) = true := by
      rw [← h]; simp [cyclicColVec]
    simp only [cyclicColVec, decide_eq_true_eq, Fin.ext_iff] at h0 h1
    omega
  · exfalso
    have h0 : cyclicColVec hn0 (i₂, false) i₁ = true := by rw [← h]; simp [cyclicColVec]
    have h2 : cyclicColVec hn0 (i₂, false) (cyclicShift hn0 i₁ 2) = true := by
      rw [← h]; simp [cyclicColVec]
    simp only [cyclicColVec, decide_eq_true_eq, Fin.ext_iff] at h0 h2
    omega
  · exact Prod.ext (cyclicPair_eq_of_shift hn (by omega) (by omega) h) rfl


/-- Each cyclic matching pair `(i, c)` belongs to `X_{j, d}` iff `j = cyclicShift i 1` and
`d = c`. -/
private theorem cyclicPair_mem_leaf_iff {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) (j : Fin n)
    (d : Bool) :
    (cyclicRowVec (by omega) p j = d ∧ cyclicColVec (by omega) p j = !d) ↔
      j = cyclicShift (by omega) p.1 1 ∧ d = p.2 := by
  have hn0 : 0 < n := by omega
  rcases p with ⟨i, c⟩
  have hi := i.isLt
  have hv1 := cyclicShift_val hn0 i (k := 1) (by omega)
  have hv2 := cyclicShift_val hn0 i (k := 2) (by omega)
  cases c <;> cases d
  · constructor
    · rintro ⟨ha, hb⟩
      simp only [cyclicRowVec, cyclicColVec, Bool.not_false, decide_eq_false_iff_not,
        decide_eq_true_eq] at ha hb
      rcases hb with rfl | h1
      · exact absurd rfl ha
      · exact ⟨h1, rfl⟩
    · rintro ⟨rfl, _⟩
      simp only [cyclicRowVec, cyclicColVec, Bool.not_false, decide_eq_false_iff_not,
        decide_eq_true_eq, or_true, and_true]
      intro h; have := congrArg Fin.val h; omega
  · constructor
    · rintro ⟨ha, hb⟩
      simp only [cyclicRowVec, cyclicColVec, Bool.not_true, decide_eq_true_eq,
        decide_eq_false_iff_not] at ha hb
      exact absurd (Or.inl ha) hb
    · rintro ⟨_, h⟩; exact Bool.noConfusion h
  · constructor
    · rintro ⟨ha, hb⟩
      simp only [cyclicRowVec, cyclicColVec, Bool.not_false, decide_eq_false_iff_not,
        decide_eq_true_eq] at ha hb
      rcases hb with rfl | h2
      · exact absurd (Or.inl rfl) ha
      · exact absurd (Or.inr (Or.inr h2)) ha
    · rintro ⟨_, h⟩; exact Bool.noConfusion h
  · constructor
    · rintro ⟨ha, hb⟩
      simp only [cyclicRowVec, cyclicColVec, Bool.not_true, decide_eq_true_eq,
        decide_eq_false_iff_not] at ha hb
      rcases ha with h0 | h1 | h2
      · exact absurd (Or.inl h0) hb
      · exact ⟨h1, rfl⟩
      · exact absurd (Or.inr h2) hb
    · rintro ⟨rfl, _⟩
      simp only [cyclicRowVec, cyclicColVec, Bool.not_true, decide_eq_true_eq,
        decide_eq_false_iff_not, true_or, or_true, true_and]
      rintro (h0 | h2)
      · have := congrArg Fin.val h0; omega
      · have := congrArg Fin.val h2; omega

/-- Row embedding `Fin n × Bool → parityOnes n` for `n ≥ 5`. -/
private def cyclicRowEmbed {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) : parityOnes n :=
  ⟨cyclicRowVec (by omega) p, cyclicRowVec_mem_parityOnes hn p⟩

/-- Column embedding `Fin n × Bool → parityZeros n` for `n ≥ 5`. -/
private def cyclicColEmbed {n : ℕ} (hn : 5 ≤ n) (p : Fin n × Bool) : parityZeros n :=
  ⟨cyclicColVec (by omega) p, cyclicColVec_mem_parityZeros hn p⟩

/-- Explicit `2n × 2n` cyclic Hamming-distance-1 matching matrix on `PARITY_n` (`n ≥ 5`). -/
def parityCyclicMat {n : ℕ} (hn : 5 ≤ n) (R : Type*) [Zero R] [One R] :
    Matrix (parityOnes n) (parityZeros n) R :=
  matchingMatrix (cyclicRowEmbed hn) (cyclicColEmbed hn)

/-- **Cyclic matching numerator:** For all `n ≥ 5` and all `m ≥ 1`,
`schattenTracePow m (parityCyclicMat hn R) = 2 * n`. -/
theorem parityCyclicMat_schattenTracePow {n : ℕ} (hn : 5 ≤ n) {R : Type*} [CommSemiring R]
    {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (parityCyclicMat hn R) = (2 * n : R) := by
  have heA : Function.Injective (cyclicRowEmbed hn) := fun p₁ p₂ h =>
    cyclicRowVec_injective hn (congrArg Subtype.val h)
  have heB : Function.Injective (cyclicColEmbed hn) := fun p₁ p₂ h =>
    cyclicColVec_injective hn (congrArg Subtype.val h)
  rw [parityCyclicMat, matchingMatrix_schattenTracePow heA heB hm]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Each leaf restriction `X_{j, d}` of `parityCyclicMat` is a `1`-edge matching. -/
private theorem parityCyclicMat_restrictLeaf_eq {n : ℕ} (hn : 5 ≤ n) (R : Type*) [Zero R] [One R]
    (j : Fin n) (d : Bool) :
    let i₀ : Fin n := cyclicShift (by omega) j (n - 1)
    restrictLeaf (parityCyclicMat hn R) j d =
      matchingMatrix (fun _ : Unit => cyclicRowEmbed hn (i₀, d))
        (fun _ : Unit => cyclicColEmbed hn (i₀, d)) := by
  intro i₀
  have hj := j.isLt
  have hi₀_v := cyclicShift_val (by omega : 0 < n) j (k := n - 1) (by omega)
  have hshift : cyclicShift (by omega : 0 < n) i₀ 1 = j := by
    ext
    have hs := cyclicShift_val (by omega : 0 < n) i₀ (k := 1) (by omega)
    omega
  refine matchingMatrix_restrictLeaf_eq_unit
    (hr₀ := (cyclicPair_mem_leaf_iff hn (i₀, d) j d).mpr ⟨hshift.symm, rfl⟩) ?_
  intro p hmem
  have hp := (cyclicPair_mem_leaf_iff hn p j d).mp hmem
  have hi : p.1 = i₀ := by
    ext
    have hp1 := p.1.isLt
    have h1 := congrArg Fin.val hp.1
    have hs := cyclicShift_val (by omega : 0 < n) p.1 (k := 1) (by omega)
    omega
  exact Prod.ext hi hp.2.symm

/-- **Cyclic matching leaf denominator:** For every `n ≥ 5`, every `(j, d)`, and every
`m ≥ 1`, `schattenTracePow m (restrictLeaf (parityCyclicMat hn R) j d) = 1`. -/
theorem parityCyclicMat_restrictLeaf_schattenTracePow {n : ℕ} (hn : 5 ≤ n) {R : Type*}
    [CommSemiring R] (j : Fin n) (d : Bool) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (restrictLeaf (parityCyclicMat hn R) j d) = 1 := by
  rw [parityCyclicMat_restrictLeaf_eq]
  simpa using matchingMatrix_schattenTracePow
    (eA := fun _ : Unit => cyclicRowEmbed hn (cyclicShift (by omega) j (n - 1), d))
    (eB := fun _ : Unit => cyclicColEmbed hn (cyclicShift (by omega) j (n - 1), d))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hm

/-- **Cyclic matching field rank:** Over any field `F`, `parityCyclicMat` has rank `2n`
and every leaf restriction has rank `1`. -/
theorem parityCyclicMat_rank {n : ℕ} (hn : 5 ≤ n) {F : Type*} [Field F] :
    (parityCyclicMat hn F).rank = 2 * n ∧
      ∀ (j : Fin n) (d : Bool), (restrictLeaf (parityCyclicMat hn F) j d).rank = 1 := by
  have heA : Function.Injective (cyclicRowEmbed hn) := fun p₁ p₂ h =>
    cyclicRowVec_injective hn (congrArg Subtype.val h)
  have heB : Function.Injective (cyclicColEmbed hn) := fun p₁ p₂ h =>
    cyclicColVec_injective hn (congrArg Subtype.val h)
  refine ⟨?_, fun j d => ?_⟩
  · rw [parityCyclicMat, matchingMatrix_rank heA heB]
    simp [mul_comm]
  · rw [parityCyclicMat_restrictLeaf_eq]
    simpa using matchingMatrix_rank (F := F)
      (eA := fun _ : Unit => cyclicRowEmbed hn (cyclicShift (by omega) j (n - 1), d))
      (eB := fun _ : Unit => cyclicColEmbed hn (cyclicShift (by omega) j (n - 1), d))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)


/-! ### Section 7: Hadamard `n = 2` Witness and Exact `p = 2` Tightness for `n ≥ 4` -/

private def bitmaskVec (n k : ℕ) : BitString n :=
  fun i => k.testBit i.val

private theorem parityOnes_two_eq :
    (Finset.univ : Finset (parityOnes 2)) =
      {⟨bitmaskVec 2 1, by decide⟩, ⟨bitmaskVec 2 2, by decide⟩} := by
  decide

private theorem parityZeros_two_cases (b : parityZeros 2) :
    b = ⟨bitmaskVec 2 0, by decide⟩ ∨ b = ⟨bitmaskVec 2 3, by decide⟩ := by
  revert b
  decide

/-- Hadamard `2 × 2` witness `H₂ = [[1, 1], [1, -1]]` on `Cslib.parity 2`. -/
@[expose] def parityTwoHadamard (R : Type*) [Ring R] : Matrix (parityOnes 2) (parityZeros 2) R :=
  fun a b =>
    if a.val = (fun i : Fin 2 => (2 : ℕ).testBit i.val) ∧
        b.val = (fun i : Fin 2 => (3 : ℕ).testBit i.val) then -1 else 1

private theorem parityTwoHadamard_apply (R : Type*) [Ring R]
    (a : parityOnes 2) (b : parityZeros 2) :
    parityTwoHadamard R a b =
      if a.val = bitmaskVec 2 2 ∧ b.val = bitmaskVec 2 3 then -1 else 1 := rfl

/-- Gram identity for the `2 × 2` Hadamard witness on `Cslib.parity 2`:
`H₂ᵀ * H₂ = 2 • 1` (over `ℝ`, both singular values are `√2`). -/
theorem parityTwoHadamard_transpose_mul_self {R : Type*} [CommRing R] :
    (parityTwoHadamard R)ᵀ * parityTwoHadamard R = (2 : R) • 1 := by
  have ha12 : bitmaskVec 2 1 ≠ bitmaskVec 2 2 := by decide
  have hb03 : bitmaskVec 2 0 ≠ bitmaskVec 2 3 := by decide
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [parityOnes_two_eq, Finset.sum_pair (by decide)]
  rcases parityZeros_two_cases b₁ with rfl | rfl <;>
    rcases parityZeros_two_cases b₂ with rfl | rfl
  · simp [parityTwoHadamard_apply, hb03]
    ring
  · simp [parityTwoHadamard_apply, ha12, hb03]
  · simp [parityTwoHadamard_apply, ha12, hb03, Ne.symm hb03]
  · simp [parityTwoHadamard_apply, ha12]
    ring

/-- Exact `PARITY_2` Hadamard trace powers: `H₂ᵀ * H₂ = 2 • 1`, so
`schattenTracePow m H₂ = 2 ^ (m + 1)` while every leaf rectangle has trace power `1`. -/
theorem parityTwoHadamard_schattenTracePow {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (parityTwoHadamard R) = (2 : R) ^ (m + 1) ∧
      ∀ (j : Fin 2) (c : Bool),
        schattenTracePow m (restrictLeaf (parityTwoHadamard R) j c) = 1 := by
  have ha12 : bitmaskVec 2 1 ≠ bitmaskVec 2 2 := by decide
  have hb03 : bitmaskVec 2 0 ≠ bitmaskVec 2 3 := by decide
  refine ⟨?_, fun j c => ?_⟩
  · rw [schattenTracePow, parityTwoHadamard_transpose_mul_self, smul_pow, one_pow,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : Fintype.card (parityZeros 2) = 2 := by decide
    rw [hcard, Nat.cast_ofNat, ← pow_succ]
  · have hleaf_gram :
        ∃ b₀ : parityZeros 2,
          (restrictLeaf (parityTwoHadamard R) j c)ᵀ * restrictLeaf (parityTwoHadamard R) j c =
            Matrix.diagonal fun b => if b = b₀ then (1 : R) else 0 := by
      let b₀ : parityZeros 2 :=
        if c then ⟨bitmaskVec 2 0, by decide⟩ else ⟨bitmaskVec 2 3, by decide⟩
      refine ⟨b₀, ?_⟩
      ext b₁ b₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      rw [parityOnes_two_eq, Finset.sum_pair (by decide)]
      have htb1 : Nat.testBit 1 1 = false := by decide
      have htb2 : Nat.testBit 2 1 = true := by decide
      have htb3 : Nat.testBit 3 1 = true := by decide
      fin_cases j <;> cases c <;>
        rcases parityZeros_two_cases b₁ with rfl | rfl <;>
        rcases parityZeros_two_cases b₂ with rfl | rfl <;>
        simp [b₀, restrictLeaf, parityTwoHadamard_apply, bitmaskVec, ha12, hb03, Ne.symm hb03,
          htb1, htb2, htb3]
    rcases hleaf_gram with ⟨b₀, hlg⟩
    rw [schattenTracePow, hlg, diagonal_ite_one_zero_pow _ hm, Matrix.trace_diagonal]
    simp

private def parityFourRow (r : Fin 8) : parityOnes 4 :=
  match r with
  | 0 => ⟨bitmaskVec 4 0b0111, by decide⟩
  | 1 => ⟨bitmaskVec 4 0b1101, by decide⟩
  | 2 => ⟨bitmaskVec 4 0b1000, by decide⟩
  | 3 => ⟨bitmaskVec 4 0b1110, by decide⟩
  | 4 => ⟨bitmaskVec 4 0b0100, by decide⟩
  | 5 => ⟨bitmaskVec 4 0b1011, by decide⟩
  | 6 => ⟨bitmaskVec 4 0b0010, by decide⟩
  | 7 => ⟨bitmaskVec 4 0b0001, by decide⟩

private def parityFourCol (r : Fin 8) : parityZeros 4 :=
  match r with
  | 0 => ⟨bitmaskVec 4 0b1111, by decide⟩
  | 1 => ⟨bitmaskVec 4 0b0101, by decide⟩
  | 2 => ⟨bitmaskVec 4 0b1100, by decide⟩
  | 3 => ⟨bitmaskVec 4 0b1010, by decide⟩
  | 4 => ⟨bitmaskVec 4 0b0110, by decide⟩
  | 5 => ⟨bitmaskVec 4 0b1001, by decide⟩
  | 6 => ⟨bitmaskVec 4 0b0011, by decide⟩
  | 7 => ⟨bitmaskVec 4 0b0000, by decide⟩

private def parityFourMat (R : Type*) [Zero R] [One R] :
    Matrix (parityOnes 4) (parityZeros 4) R :=
  matchingMatrix parityFourRow parityFourCol

private theorem parityFourMat_schattenTracePow {R : Type*} [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (parityFourMat R) = 8 := by
  have heA : Function.Injective parityFourRow := by decide
  have heB : Function.Injective parityFourCol := by decide
  simpa [parityFourMat] using matchingMatrix_schattenTracePow (R := R) heA heB hm

private theorem parityFourMat_restrictLeaf_schattenTracePow {R : Type*} [CommSemiring R]
    (j : Fin 4) (c : Bool) {m : ℕ} (hm : 0 < m) :
    schattenTracePow m (restrictLeaf (parityFourMat R) j c) = 1 := by
  have huniq : ∃ r₀ : Fin 8,
      ((parityFourRow r₀).val j = c ∧ (parityFourCol r₀).val j = !c) ∧
        ∀ r : Fin 8, ((parityFourRow r).val j = c ∧ (parityFourCol r).val j = !c) →
          r = r₀ := by
    revert j c
    decide
  rcases huniq with ⟨r₀, hr₀, huniq'⟩
  rw [parityFourMat, matchingMatrix_restrictLeaf_eq_unit hr₀ huniq']
  simpa using matchingMatrix_schattenTracePow
    (eA := fun _ : Unit => parityFourRow r₀) (eB := fun _ : Unit => parityFourCol r₀)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hm

/-- **Combined exact `p = 2` tightness (`2 * n`) for all `n ≥ 4`:**
Every adversary matrix on `Cslib.parity n` obeys `frobeniusSq Γ ≤ 2 * n * M₀`, and for every
`n ≥ 4` (the sharp threshold `2 * n ≤ 2 ^ (n - 1)` for a `2n`-edge matching in `parityOnes n ×
parityZeros n`) there exists an explicit `{0, 1}` matching attaining `frobeniusSq Γ = 2 * n` with
every leaf restriction equal to `1`. -/
theorem parity_exact_frobenius_two_mul_n {n : ℕ} (hn : 4 ≤ n) :
    (∀ (Γ : Matrix (parityOnes n) (parityZeros n) ℚ) (M₀ : ℚ),
      (∀ (i : Fin n) (c : Bool), frobeniusSq (restrictLeaf Γ i c) ≤ M₀) →
      frobeniusSq Γ ≤ 2 * (n : ℚ) * M₀) ∧
    (∃ Γ : Matrix (parityOnes n) (parityZeros n) ℚ,
      frobeniusSq Γ = 2 * (n : ℚ) ∧
        ∀ (i : Fin n) (c : Bool), frobeniusSq (restrictLeaf Γ i c) = 1) := by
  refine ⟨fun Γ M₀ hM₀ =>
      frobeniusSq_le_two_mul_n_mul_max_leaf (disjoint_parityOnes_parityZeros n) Γ M₀ hM₀, ?_⟩
  by_cases h4 : n = 4
  · subst h4
    exact ⟨parityFourMat ℚ, by
        rw [frobeniusSq, parityFourMat_schattenTracePow (R := ℚ) one_pos]; norm_num,
      fun i c => parityFourMat_restrictLeaf_schattenTracePow i c one_pos⟩
  · have hn5 : 5 ≤ n := by omega
    exact ⟨parityCyclicMat hn5 ℚ, parityCyclicMat_schattenTracePow hn5 one_pos,
      fun i c => parityCyclicMat_restrictLeaf_schattenTracePow hn5 i c one_pos⟩

end Cslib.Circuits.Boolean
