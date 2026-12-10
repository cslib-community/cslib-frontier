/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Algorithms.Matching.Edmonds
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Linear Oblivious Key-Value Stores

An *oblivious key-value store* (OKVS) [GarimellaPinkasRosulekTrieuYanai2021] encodes `n` key-value
pairs `(keys i, v i)` into a store `P : Fin m → R` from which every encoded value is recovered as
`decode P (keys i) = v i`, while encoding uniformly random values reveals nothing about the keys.
A *linear* OKVS decodes by the dot product `decode P k = row k ⬝ᵥ P` against a public row vector
`row k : Fin m → R`; encoding solves the linear system `M *ᵥ P = v` for the row matrix
`M = (row (keys i))ᵢ`. The rate of the OKVS is `n / m`.

This module formalizes four layers of linear OKVS:

1. **Affine-fiber encoder.** Given any right inverse `Rinv` of `M` (`M * Rinv = 1`, which exists
   if and only if `M.mulVec` is surjective by `Matrix.mulVec_surjective_iff_exists_right_inverse`),
   the randomized encoder `Cslib.Crypto.OKVS.encodeDist` maps a uniform `u : Fin m → R` to
   `Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))`. Its support is the affine fiber `{P | M *ᵥ P = v}`
   (`Cslib.Crypto.OKVS.mem_support_encodeDist_iff`), so every encoded store decodes correctly
   (`Cslib.Crypto.OKVS.encodeDist_correct`). Moreover, encoding uniformly random values produces a
   uniform store (`Cslib.Crypto.OKVS.encodeDist_uniform_of_uniform_values`), unconditionally for
   all `M` and `Rinv` over any finite ring.
2. **Polynomial (Vandermonde) OKVS** (rate one). Rows `(1, k, …, k ^ (n - 1))` form a Vandermonde
   row matrix (`Cslib.Crypto.OKVS.vandermondeOKVS`), which has surjective `mulVec` at any `n`
   distinct keys over a field (`Cslib.Crypto.OKVS.vandermondeOKVS_surjective`).
3. **PaXoS / peeling** [PinkasRosulekTrieuYanai2020]. A peelable (2-core-free) matrix admitting a
   `Cslib.Crypto.OKVS.PeelingOrder` (a reverse-peeling / back-substitution solving order with
   distinct nonzero pivot columns) is solved deterministically by back-substitution
   (`Cslib.Crypto.OKVS.PeelingOrder.mulVec_peelingEncode`,
   `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective`).
4. **Matched sparse linear OKVS.** Keys map to arbitrary support sets `ω : Fin n → Finset (Fin m)`
   with field weights (`Cslib.Crypto.OKVS.sparseMatrix`, `Cslib.Crypto.OKVS.sparseOKVS`). Whenever
   the support map admits a left-perfect matching (`Cslib.Crypto.OKVS.HasLeftPerfectMatching`),
   reducing the matched square submatrix to the Edmonds determinant test
   (`Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le`) via the Schwartz–Zippel lemma
   [Schwartz1980; Zippel1979] bounds the rank-failure probability over uniform field weights by
   `n / |F|` (`Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching`,
   `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`).

## Scope and limitations

* `Cslib.Crypto.OKVS.PeelingOrder` models a peelable (2-core-free) matrix abstractly via its
  reverse-peeling solving order; probabilistic analysis of when random hypergraphs peel is out of
  scope.
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` and
  `Cslib.Crypto.OKVS.sparseOKVS_failProb_le` take an explicit
  `Cslib.Crypto.OKVS.HasLeftPerfectMatching` hypothesis on the support map; random bipartite graph
  orientability thresholds establishing that random `k`-left-regular configurations admit
  left-perfect matchings with high probability are out of scope.

## Main definitions

* `Cslib.Crypto.OKVS.LinearOKVS`, `Cslib.Crypto.OKVS.LinearOKVS.decode`,
  `Cslib.Crypto.OKVS.LinearOKVS.rowMatrix`: linear OKVS, decoding, and key-list row matrices.
* `Cslib.Crypto.OKVS.encodeDist`: the randomized affine-fiber encoder.
* `Cslib.Crypto.OKVS.vandermondeOKVS`: the rate-one polynomial OKVS.
* `Cslib.Crypto.OKVS.PeelingOrder`, `Cslib.Crypto.OKVS.PeelingOrder.coeff`,
  `Cslib.Crypto.OKVS.PeelingOrder.peelingEncode`: back-substitution solving orders and
  deterministic peeling encoding.
* `Cslib.Crypto.OKVS.HasLeftPerfectMatching`, `Cslib.Crypto.OKVS.sparseMatrix`,
  `Cslib.Crypto.OKVS.sparseOKVS`, `Cslib.Crypto.OKVS.sparseFailProb`: matched sparse support
  configurations, sparse linear OKVS, and rank-failure probability over uniform weights.

## Main results

* `Cslib.Crypto.OKVS.mem_support_encodeDist_iff`, `Cslib.Crypto.OKVS.encodeDist_correct`:
  affine-fiber support characterization and correctness of the randomized encoder.
* `Cslib.Crypto.OKVS.encodeDist_uniform_of_uniform_values`: perfect obliviousness of
  `encodeDist` on uniformly random values.
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`: polynomial OKVS encodes at any distinct keys.
* `Cslib.Crypto.OKVS.PeelingOrder.mulVec_peelingEncode`,
  `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective`: back-substitution solves peelable systems.
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching`,
  `Cslib.Crypto.OKVS.sparseOKVS_failProb_le`: matched sparse matrices and `sparseOKVS` row
  matrices fail full row rank with probability at most `n / |F|`.

## References

* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRosulekTrieuYanai2020]
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][Schwartz1980]
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][Zippel1979]
-/

public section

open Matrix Cslib.Probability
open scoped ENNReal

namespace Cslib.Crypto.OKVS

/-! ### 1. Linear OKVS and the randomized affine-fiber encoder -/

section Core

/-- A *linear oblivious key-value store* (linear OKVS) with `m` slots over `R`: every key `k : K`
maps to a public row vector `row k : Fin m → R`, and a store `P : Fin m → R` is decoded at `k` by
the dot product `row k ⬝ᵥ P`. -/
structure LinearOKVS (K R : Type*) (m : ℕ) where
  /-- The public row vector of a key. -/
  row : K → Fin m → R

namespace LinearOKVS

variable {K R : Type*} {m n : ℕ}

/-- Decoding a store `P` at a key `k`: `decode P k = row k ⬝ᵥ P`. -/
@[expose] def decode [Semiring R] (O : LinearOKVS K R m) (P : Fin m → R) (k : K) : R :=
  O.row k ⬝ᵥ P

/-- The `n × m` row matrix of a key list `keys : Fin n → K`. -/
@[expose] def rowMatrix (O : LinearOKVS K R m) (keys : Fin n → K) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i => O.row (keys i)

/-- Entries of the row matrix. -/
@[simp]
theorem rowMatrix_apply (O : LinearOKVS K R m) (keys : Fin n → K) (i : Fin n) (j : Fin m) :
    O.rowMatrix keys i j = O.row (keys i) j := rfl

/-- Decoding is additive in the store. -/
@[simp]
theorem decode_add [Semiring R] (O : LinearOKVS K R m) (P Q : Fin m → R) (k : K) :
    O.decode (P + Q) k = O.decode P k + O.decode Q k :=
  dotProduct_add (O.row k) P Q

/-- Decoding commutes with subtraction of stores. -/
@[simp]
theorem decode_sub [Ring R] (O : LinearOKVS K R m) (P Q : Fin m → R) (k : K) :
    O.decode (P - Q) k = O.decode P k - O.decode Q k :=
  dotProduct_sub (O.row k) P Q

/-- Decoding is homogeneous in the store. -/
@[simp]
theorem decode_smul [CommSemiring R] (O : LinearOKVS K R m) (c : R) (P : Fin m → R) (k : K) :
    O.decode (c • P) k = c * O.decode P k :=
  dotProduct_smul c (O.row k) P

end LinearOKVS

variable {R : Type*} [Ring R] {m n : ℕ}

/-- The randomized affine-fiber encoder: map a uniform `u : Fin m → R` to
`Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))`. When `Rinv` is a right inverse of `M`, this lands in the
affine fiber `{P | M *ᵥ P = v}` and attains every point of it (`mem_support_encodeDist_iff`). -/
noncomputable def encodeDist [Fintype R] (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) : PMF (Fin m → R) :=
  (PMF.uniformOfFintype (Fin m → R)).map fun u => Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))

variable [Fintype R]

/-- With a right inverse, the support of `encodeDist M Rinv v` is the affine fiber
`{P | M *ᵥ P = v}`. -/
theorem mem_support_encodeDist_iff {M : Matrix (Fin n) (Fin m) R}
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : M * Rinv = 1) (v : Fin n → R) (P : Fin m → R) :
    P ∈ (encodeDist M Rinv v).support ↔ M *ᵥ P = v := by
  constructor
  · intro hP
    simp only [encodeDist, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
      at hP
    obtain ⟨u, rfl⟩ := hP
    simp [mulVec_add, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hR]
  · intro hP
    simp only [encodeDist, PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and]
    exact ⟨P, by rw [hP]; abel⟩

/-- **Correctness of the linear OKVS encoder**: every encoding of the values `v` at the keys
`keys` decodes to `v i` at `keys i`. -/
theorem encodeDist_correct {K : Type*} (O : LinearOKVS K R m) (keys : Fin n → K)
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : O.rowMatrix keys * Rinv = 1) (v : Fin n → R) :
    ∀ P ∈ (encodeDist (O.rowMatrix keys) Rinv v).support, ∀ i, O.decode P (keys i) = v i := by
  intro P hP i
  exact congrFun ((mem_support_encodeDist_iff hR v P).1 hP) i

/-- **Perfect obliviousness of the affine-fiber encoder**: encoding uniformly random values
yields a uniformly random store, for every matrix `M` and reconstruction matrix `Rinv`. -/
theorem encodeDist_uniform_of_uniform_values (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) :
    (PMF.uniformOfFintype (Fin n → R)).bind (encodeDist M Rinv) =
      PMF.uniformOfFintype (Fin m → R) := by
  rw [show (PMF.uniformOfFintype (Fin n → R)).bind (encodeDist M Rinv) =
      (PMF.uniformOfFintype ((Fin n → R) × (Fin m → R))).map
        (fun p => Rinv *ᵥ p.1 + (p.2 - Rinv *ᵥ (M *ᵥ p.2))) from
    PMF.uniformOfFintype_bind_map (fun v u => Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)))]
  refine PMF.uniformOfFintype_map_of_shift fun t =>
    ⟨Equiv.addRight (M *ᵥ t, t), fun ⟨v, u⟩ => ?_⟩
  change Rinv *ᵥ (v + M *ᵥ t) + (u + t - Rinv *ᵥ (M *ᵥ (u + t))) =
    Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)) + t
  simp only [mulVec_add]
  abel

end Core

/-! ### 2. Polynomial (Vandermonde) OKVS -/

section Vandermonde

/-- The polynomial OKVS of rate one: the row of a key `k` is `(1, k, k², …, k ^ (n - 1))`, so a
store is the coefficient vector of a polynomial of degree `< n` and decoding is evaluation. -/
@[expose] def vandermondeOKVS (R : Type*) [Monoid R] (n : ℕ) : LinearOKVS R R n where
  row k j := k ^ (j : ℕ)

/-- The row matrix of the polynomial OKVS is the Vandermonde matrix of the keys. -/
@[simp]
theorem vandermondeOKVS_rowMatrix {R : Type*} [CommRing R] {n : ℕ} (keys : Fin n → R) :
    (vandermondeOKVS R n).rowMatrix keys = Matrix.vandermonde keys := rfl

/-- The Vandermonde OKVS can encode arbitrary values at any `n` distinct keys over a field. -/
theorem vandermondeOKVS_surjective {F : Type*} [Field F] {n : ℕ} {keys : Fin n → F}
    (hkeys : Function.Injective keys) :
    Function.Surjective ((vandermondeOKVS F n).rowMatrix keys).mulVec := by
  rw [vandermondeOKVS_rowMatrix, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  exact det_vandermonde_ne_zero_iff.2 hkeys

end Vandermonde

/-! ### 3. Peelable (2-core-free) PaXoS matrices and back-substitution -/

section Peeling

variable {F : Type*} [Field F] {n m : ℕ}

/-- A *peeling order* (in reverse-peeling / back-substitution solving order) of a peelable
(2-core-free) `n × m` matrix `M` [PinkasRosulekTrieuYanai2020]: rows are solved in the order
`σ 0, σ 1, …` (with the row peeled last solved first as `σ 0` and the row peeled first solved
last), each row `r` receives a distinct pivot column `π r`, the pivot entry `M (σ i) (π (σ i))`
is nonzero, and row `σ i` vanishes on the pivot columns of all later rows `σ j` (`i < j`). -/
structure PeelingOrder (M : Matrix (Fin n) (Fin m) F) where
  /-- Reverse-peeling (back-substitution solving) order of the rows. -/
  σ : Equiv.Perm (Fin n)
  /-- The (distinct) pivot column of each row. -/
  π : Fin n ↪ Fin m
  /-- Pivot entries are nonzero. -/
  diag_ne_zero : ∀ i, M (σ i) (π (σ i)) ≠ 0
  /-- Each row vanishes on the pivot columns of all rows solved later. -/
  upper_eq_zero : ∀ i j, i < j → M (σ i) (π (σ j)) = 0

namespace PeelingOrder

variable {M : Matrix (Fin n) (Fin m) F}

/-- Back-substitution coefficients: the value placed on the pivot column of the `i`-th solved row,
determined from the earlier rows `j < i`. -/
def coeff (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) : F :=
  (v (h.σ i) - ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j) /
    M (h.σ i) (h.π (h.σ i))
termination_by i.val
decreasing_by exact j.property

/-- The defining recursion of the back-substitution coefficients. -/
theorem coeff_eq (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) :
    h.coeff v i = (v (h.σ i) - ∑ j : {j : Fin n // j < i},
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j) / M (h.σ i) (h.π (h.σ i)) := by
  rw [coeff]

/-- The deterministic peeling (back-substitution) encoder: put `coeff v i` on the pivot column of
the `i`-th solved row and zero elsewhere. -/
@[expose] def peelingEncode (h : PeelingOrder M) (v : Fin n → F) : Fin m → F :=
  ∑ i : Fin n, Pi.single (h.π (h.σ i)) (h.coeff v i)

/-- **Correctness of peeling**: the peeling encoder solves `M *ᵥ P = v`. -/
theorem mulVec_peelingEncode (h : PeelingOrder M) (v : Fin n → F) :
    M *ᵥ h.peelingEncode v = v := by
  funext r
  obtain ⟨i, rfl⟩ := h.σ.surjective r
  have hcol : ∀ j, (M *ᵥ Pi.single (h.π (h.σ j)) (h.coeff v j)) (h.σ i) =
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j := fun j => by
    simp [Matrix.mulVec, dotProduct_single]
  rw [peelingEncode, mulVec_sum, Finset.sum_apply]
  simp only [hcol]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  have hlow : ∑ j ∈ Finset.univ.filter (· < i), M (h.σ i) (h.π (h.σ j)) * h.coeff v j =
      ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j :=
    Finset.sum_subtype _ (by simp) _
  have hhigh : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i),
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j = M (h.σ i) (h.π (h.σ i)) * h.coeff v i := by
    refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
    have hij : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
    simp [h.upper_eq_zero i j hij]
  rw [hlow, hhigh, h.coeff_eq v i, mul_div_cancel₀ _ (h.diag_ne_zero i)]
  abel

/-- A matrix admitting a peeling order has full row rank. -/
theorem peelable_surjective (h : PeelingOrder M) : Function.Surjective M.mulVec :=
  fun v => ⟨h.peelingEncode v, h.mulVec_peelingEncode v⟩

end PeelingOrder

end Peeling

/-! ### 4. Matched sparse linear OKVS -/

section Sparse

/-- A support map `ω : Fin n → Finset (Fin m)` admits a *left-perfect matching* if each of the
`n` keys can be assigned a distinct slot from its support set `ω i`. -/
@[expose] def HasLeftPerfectMatching {n m : ℕ} (ω : Fin n → Finset (Fin m)) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ ω i

/-- The weighted sparse matrix of a support map `ω : Fin n → Finset (Fin m)` (rows = keys,
columns = slots) with weights `w`: entry `(i, j)` is `w i j` when `j ∈ ω i` and `0` otherwise. -/
@[expose] def sparseMatrix {R : Type*} [Zero R] {n m : ℕ} (ω : Fin n → Finset (Fin m))
    (w : Fin n → Fin m → R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if j ∈ ω i then w i j else 0

/-- The weighted sparse linear OKVS: a key `x` hashes to a support set `hashSet x` of the `m`
slots and to weights `hashWeight x`. -/
@[expose] def sparseOKVS {K R : Type*} [Zero R] {m : ℕ} (hashSet : K → Finset (Fin m))
    (hashWeight : K → Fin m → R) : LinearOKVS K R m where
  row x j := if j ∈ hashSet x then hashWeight x j else 0

/-- The row matrix of the sparse OKVS on a key list is the weighted sparse matrix of the hashed
support map. -/
@[simp]
theorem sparseOKVS_rowMatrix {K R : Type*} [Zero R] {n m : ℕ} (hashSet : K → Finset (Fin m))
    (hashWeight : K → Fin m → R) (keys : Fin n → K) :
    (sparseOKVS hashSet hashWeight).rowMatrix keys =
      sparseMatrix (hashSet ∘ keys) (hashWeight ∘ keys) := rfl

variable {F : Type*} [Field F] {n m : ℕ}

/-- If the square submatrix on the columns `f` is invertible, the whole matrix has full row
rank. -/
private theorem surjective_mulVec_of_det_submatrix_ne_zero (M : Matrix (Fin n) (Fin m) F)
    (f : Fin n → Fin m) (hdet : (M.submatrix id f).det ≠ 0) : Function.Surjective M.mulVec := by
  have hunit : IsUnit (M.submatrix id f) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨Rinv, hR⟩ := mulVec_surjective_iff_exists_right_inverse.1
    (mulVec_surjective_iff_isUnit.2 hunit)
  refine mulVec_surjective_iff_exists_right_inverse.2
    ⟨(1 : Matrix (Fin m) (Fin m) F).submatrix id f * Rinv, ?_⟩
  rw [← Matrix.mul_assoc]
  have hsub := mul_submatrix_one (Equiv.refl (Fin m)) f M
  simp only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] at hsub
  rw [hsub, hR]

/-- The probability (in `ℝ≥0∞`), over uniformly random field weights, that the weighted sparse
matrix of `ω` fails to have full row rank. -/
@[expose] noncomputable def sparseFailProb (F : Type*) [Field F] [Fintype F]
    (ω : Fin n → Finset (Fin m)) : ℝ≥0∞ :=
  (PMF.uniformOfFintype (Fin n → Fin m → F)).toOuterMeasure
    {w | ¬ Function.Surjective (sparseMatrix ω w).mulVec}

/-- **Full row rank of a random weighted sparse matrix with a left-perfect matching**: if the
support map `ω` admits a left-perfect matching, then over uniformly random field weights the
sparse matrix fails to have full row rank with probability at most `n / |F|` (by reducing the
matched square submatrix to the Edmonds determinant test
`Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le` via Schwartz–Zippel
[Schwartz1980; Zippel1979]). -/
theorem sparseFailProb_le_of_hasLeftPerfectMatching [Fintype F]
    (ω : Fin n → Finset (Fin m)) (hω : HasLeftPerfectMatching ω) :
    sparseFailProb F ω ≤ (n : ℝ≥0∞) / Fintype.card F := by
  classical
  obtain ⟨f, hf, hmem⟩ := hω
  let G : Fin n × Fin n → Bool := fun p => decide (f p.2 ∈ ω p.1)
  let proj : (Fin n → Fin m → F) → (Fin n × Fin n → F) := fun w p => w p.1 (f p.2)
  have hG : Cslib.Circuits.BipartiteMatching.HasPerfectMatching G :=
    ⟨Equiv.refl _, fun i => decide_eq_true (hmem i)⟩
  have hmat : ∀ w, (sparseMatrix ω w).submatrix id f =
      Cslib.Algorithms.Matching.edmondsEval G (proj w) := fun w => by
    ext i j
    simp [sparseMatrix, Cslib.Algorithms.Matching.edmondsEval_apply, G, proj]
  have hproj : (PMF.uniformOfFintype (Fin n → Fin m → F)).map proj =
      PMF.uniformOfFintype (Fin n × Fin n → F) := by
    refine PMF.uniformOfFintype_map_of_shift fun c =>
      ⟨Equiv.addRight fun i => Function.extend f (fun j' => c (i, j')) 0,
        fun w => funext fun p => ?_⟩
    simp [proj, hf.extend_apply]
  have hsub : {w : Fin n → Fin m → F | ¬ Function.Surjective (sparseMatrix ω w).mulVec} ⊆
      proj ⁻¹' {r | (Cslib.Algorithms.Matching.edmondsEval G r).det = 0} := fun w hw => by
    by_contra hne
    exact hw (surjective_mulVec_of_det_submatrix_ne_zero _ f (by rwa [hmat w]))
  have hmono : sparseFailProb F ω ≤
      (PMF.uniformOfFintype (Fin n × Fin n → F)).toOuterMeasure
        {r | (Cslib.Algorithms.Matching.edmondsEval G r).det = 0} := by
    rw [sparseFailProb, ← hproj, PMF.toOuterMeasure_map_apply]
    exact (PMF.uniformOfFintype (Fin n → Fin m → F)).toOuterMeasure.mono hsub
  have hsz := ENNReal.coe_le_coe.mpr <| (NNRat.cast_le (K := NNReal)).mpr
    (Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le (R := F) hG Finset.univ
      Finset.univ_nonempty)
  rw [PMF.toOuterMeasure_uniformOfFintype] at hmono
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Nat.cast_pow, ← div_eq_mul_inv] at hmono
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin, NNRat.cast_div,
    NNRat.cast_pow, NNRat.cast_natCast,
    ENNReal.coe_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_pow, ENNReal.coe_natCast] at hsz
  exact hmono.trans hsz

/-- **Rank failure of `sparseOKVS`**: for any injective key list `keys` whose hashed support sets
admit a left-perfect matching, over uniformly random key weights the row matrix of `sparseOKVS`
fails to have full row rank with probability at most `n / |F|`. -/
theorem sparseOKVS_failProb_le [Fintype F] {K : Type*} [Fintype K] [DecidableEq K]
    (hashSet : K → Finset (Fin m)) {keys : Fin n → K} (hkeys : Function.Injective keys)
    (hmatch : HasLeftPerfectMatching (hashSet ∘ keys)) :
    (PMF.uniformOfFintype (K → Fin m → F)).toOuterMeasure
        {w | ¬ Function.Surjective ((sparseOKVS hashSet w).rowMatrix keys).mulVec} ≤
      (n : ℝ≥0∞) / Fintype.card F := by
  have hmap : (PMF.uniformOfFintype (K → Fin m → F)).map (fun w => w ∘ keys) =
      PMF.uniformOfFintype (Fin n → Fin m → F) :=
    PMF.uniformOfFintype_map_comp hkeys
  have hpre : {w : K → Fin m → F |
      ¬ Function.Surjective ((sparseOKVS hashSet w).rowMatrix keys).mulVec} =
      (fun w => w ∘ keys) ⁻¹'
        {w | ¬ Function.Surjective (sparseMatrix (hashSet ∘ keys) w).mulVec} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  exact sparseFailProb_le_of_hasLeftPerfectMatching (hashSet ∘ keys) hmatch

end Sparse

end Cslib.Crypto.OKVS
