/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthTime
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
-- `import all` to reuse private modular CLA, matrix-multiplication, depth/eval, and space helpers.
import all CslibFrontier.Computability.Circuit.Boolean.UniformNC.IntegerMatrixPowering
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Complexity.Problems.STCON.Layered
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berkowitz (1984) division-free integer determinant decision languages in `L`-uniform `NC²`

This module formalizes Stuart Berkowitz's division-free parallel algorithm for the characteristic
polynomial and determinant of an integer matrix [Berkowitz1984], proves that the integer
determinant **decision languages** (`det = 0`, `det ≥ 0`, and parity for `0/1` matrices) lie in
`L`-uniform `NC²` (`Cslib.Circuits.Boolean.LogspaceUniformNC 2`) and hence in
`DSPACE((log₂ n)²)`, and establishes that every language in `NL` reduces in deterministic
logarithmic space (`LogSpaceReducible`) to integer determinant singularity (`intMatDetZero`).

Scope note: `LogspaceUniformNC 2` membership (polynomial size, `O((log₂ n)²)` depth, and logspace
uniformity) is proved for the six single-output decision languages `boolMatDetZero`,
`boolMatDetOdd`, `signedMatDetZero b`, `signedMatDetNonneg b`, `intMatDetZero`, and
`intMatDetNonneg`. The multi-output exact two's-complement circuit `berkowitzDetCircuit n b` (all
`detWordWidth n b` output bits) has proved exact evaluation (`eval_berkowitzDetCircuit_eq`) and
`O((log₂ (n + b + 2))²)` depth (`depth_berkowitzDetCircuit_le`), with no separate polynomial-size
or `L`-uniformity theorem proved for `berkowitzDetCircuit` itself.

## Architecture

1. **Algebraic Berkowitz / Samuelson Toeplitz Theorem (`[CommRing K]`):**
   For any `n × n` matrix `A` over an arbitrary commutative ring `K`, we define the
   `(n + 1) × (n + 1)` padded lower-triangular Toeplitz matrices `berkowitzMatrix A k` (`k : Fin n`)
   whose entries are `1`, `-A k k`, and `-R_k M_k^m S_k`. Using Samuelson's block
   characteristic-polynomial recurrence via `Matrix.adjugate` and Cayley–Hamilton
   (`Matrix.aeval_self_charpoly`), we prove
   `((List.ofFn (berkowitzMatrix A)).prod) ⟨n, _⟩ 0 = (-1 : K) ^ n * A.det`.
2. **Exact Two's-Complement `ZMod (2 ^ W)` Arithmetic (Zero Primes, Zero Division):**
   For `b`-bit signed integer matrices (`|A i j| ≤ 2 ^ b`), Leibniz's expansion yields
   `|A.det| ≤ (n * 2 ^ b) ^ n < 2 ^ (W - 1)` for
   `W = detWordWidth n b = n * (b + (n + 1).size) + 2`.
   Because `ℤ →+* ZMod (2 ^ W)` is a ring homomorphism, running Berkowitz's matrix-powering and
   balanced binary-tree Toeplitz product entirely in `W`-bit two's-complement arithmetic via
   `Cslib.Circuits.Boolean.IntMatPow` recovers the exact integer determinant `A.det ∈ ℤ` without
   division, prime moduli, or Chinese remaindering.
3. **Circuit Compiler and `L`-Uniform `NC²` Decision Languages:**
   Reusing `IntMatPow`'s modular CSA/CLA dot-product and matrix-multiplication primitives and
   `MatrixSquaring.computableInLogSpace_encCircuit`, we construct the multi-output exact
   two's-complement circuit `berkowitzDetCircuit n b` (proved exact with depth
   `O((log₂ (n + b + 2))²)`, without a separate size or uniformity theorem) together with
   `L`-uniform `NC²` single-output decision circuits (polynomial size, `O((log₂ n)²)` depth, and
   logspace uniformity) for `boolMatDetZero`, `boolMatDetOdd`, `signedMatDetZero b`,
   `signedMatDetNonneg b`, `intMatDetZero`, and `intMatDetNonneg`.
4. **Mainline Spine Closure (`NL`-Hardness of Integer Matrix Singularity):**
   Layering an `STCONInstance` `I` into its strictly upper-triangular DAG adjacency matrix `B` on
   `N = I.n ^ 2` vertices, the rank-1 row replacement
   `stconToDetMatrix I = Matrix.updateRow (1 - B) tgt (Pi.single src 1)` has entries in
   `{-1, 0, 1}` and determinant equal to the number of directed paths from `(0, s)` to `(n - 1, t)`,
   hence `det = 0 ↔ I ∉ STCON`. Emitting its two's-complement encoding via a logarithmic-space
   `CounterProgram` yields `STCONᶜ ≤_L intMatDetZero` and `A ∈ NL enc → A ≤_L intMatDetZero`.

## Main definitions

* `Cslib.Circuits.Boolean.Berkowitz.berkowitzCoeff`, `berkowitzMatrix`: Berkowitz Toeplitz
  coefficients and uniform `(n + 1) × (n + 1)` Toeplitz matrices over any commutative ring.
* `Cslib.Circuits.Boolean.Berkowitz.detWordWidth`, `twoComplementVal`, `decodeBoolMat`,
  `decodeSignedMat`: exact two's-complement word width and matrix decoders.
* `Cslib.Circuits.Boolean.Berkowitz.boolMatDetZero`, `boolMatDetOdd`, `signedMatDetZero`,
  `signedMatDetNonneg`, `intMatDetZero`, `intMatDetNonneg`: Boolean and signed integer determinant
  decision languages on canonical fixed-slice bitstring encodings.
* `Cslib.Circuits.Boolean.Berkowitz.layeredAdjMat`, `stconToDetMatrix`, `stconToDetBits`: layered
  DAG rank-1 cofactor matrix and its row-major two's-complement bitstring encoding.

## Main results

* `Cslib.Circuits.Boolean.Berkowitz.berkowitz_prod_eq_charpoly`: Berkowitz's Toeplitz product
  theorem over an arbitrary commutative ring.
* `Cslib.Circuits.Boolean.Berkowitz.abs_det_le_pow_of_entries_le`,
  `Cslib.Circuits.Boolean.Berkowitz.berkowitz_subprod_entry_abs_lt`: Leibniz and Toeplitz
  subproduct magnitude bounds over `ℤ`.
* `Cslib.Circuits.Boolean.Berkowitz.berkowitzDetCircuit`, `depth_berkowitzDetCircuit_le`,
  `eval_berkowitzDetCircuit_eq`: division-free `O((log (n + b + 2))²)`-depth De Morgan circuit
  computing all `detWordWidth n b` two's-complement bits of the integer determinant (evaluation
  and depth only; no size or `L`-uniformity theorem is proved for this multi-output circuit).
* `Cslib.Circuits.Boolean.Berkowitz.boolMatDetZero_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.boolMatDetOdd_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.signedMatDetZero_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.signedMatDetNonneg_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.intMatDetZero_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.intMatDetNonneg_mem_LogspaceUniformNC_two`:
  all six determinant languages lie in `LogspaceUniformNC 2`.
* `Cslib.Circuits.Boolean.Berkowitz.intMatDetZero_mem_DSPACE_log2_sq`:
  deterministic `O((log₂ n)²)` space upper bound via Borodin's simulation.
* `Cslib.Circuits.Boolean.Berkowitz.STCON_compl_logSpaceReducible_intMatDetZero`,
  `Cslib.Circuits.Boolean.Berkowitz.logSpaceReducible_intMatDetZero_of_mem_NL`: every language in
  `NL` reduces in deterministic logarithmic space to `intMatDetZero`.

## Implementation API

To support downstream parallel `NC²` reductions that instantiate multiple Berkowitz determinant
blocks and balanced OR-trees inside a larger logspace-uniform circuit, this module also exports
wire-level abbreviations (`evalW`, `depthW`), the reusable OR-tree primitives (`orTreeSize`,
`orTreeOutWire`, `orTreeGateCode`, `orTreeGateCode_wf`, `depth_orTree_le`, `eval_orTree_iff`,
`orTreeSize_inSpace`, `orTreeOutWire_inSpace`, `orTreeGateCode_inSpace`), and the Berkowitz block
compiler (`baseOff`, `berkTotalGates`, `detOutWire`, `detZeroOutWire`, `detNonnegOutWire`,
`berkGateCode`, `berkGates`, `BerkBaseWf`, `berkDepthBound`, `isCodeFrom_berkGates`,
`depth_berkGates_slice_outputs_le`, `eval_berkGates_det_zmod`, `berkTotalGates_le`,
`berkTotalGates_inSpace`, `detOutWire_inSpace`, `berkGateCode_inSpace`). Private modular CLA,
matrix-multiplication, depth/evaluation, and space-certificate circuit helpers from
`IntegerMatrixPowering` are reused internally through `import all`.

## References

* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Circuits.Boolean.Berkowitz

open Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.MatrixSquaring Cslib.Complexity Cslib.Complexity.CircuitValue
open Cslib.Circuits.Boolean.IntMatPow hiding evalW depthW
  depth_gate_const depth_gate_not depth_gate_or
  eval_gate_const eval_gate_not eval_gate_or
  depth_cla_le depth_matEntry_le eval_cla
open Polynomial Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Algebraic Berkowitz / Samuelson Toeplitz Theorem -/

section Algebra

variable {K : Type*} [CommRing K]

/-- Trailing principal submatrix of `A : Matrix (Fin n) (Fin n) K` after row/column `k`. -/
@[expose] def trailingSubMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin (n - 1 - k.val)) (Fin (n - 1 - k.val)) K :=
  Matrix.of fun i j => A ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩

/-- The `d`-th Berkowitz Toeplitz coefficient of `A` at stage `k : Fin n`:
`c_0 = 1`, `c_1 = -A k k`, and `c_{m+2} = -R_k M_k^m S_k`. -/
@[expose] def berkowitzCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) : ℕ → K
  | 0 => 1
  | 1 => -A k k
  | m + 2 =>
    - ∑ i : Fin (n - 1 - k.val), ∑ j : Fin (n - 1 - k.val),
        A k ⟨k.val + 1 + i.val, by omega⟩ *
          ((trailingSubMat A k) ^ m) i j *
          A ⟨k.val + 1 + j.val, by omega⟩ k

/-- Uniform `(n + 1) × (n + 1)` padded lower-triangular Berkowitz Toeplitz matrix at stage `k`,
nonzero only on rows `i ≤ n - k` and columns `j < n - k` with `j ≤ i`. -/
@[expose] def berkowitzMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    if j.val ≤ i.val ∧ i.val ≤ n - k.val ∧ j.val < n - k.val then
      berkowitzCoeff A k (i.val - j.val)
    else 0

/-- Ring homomorphisms commute with `trailingSubMat`. -/
private theorem trailingSubMat_map {L : Type*} [CommRing L] (f : K →+* L) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    trailingSubMat (A.map f) k = (trailingSubMat A k).map f := by
  ext i j; rfl

/-- Ring homomorphisms commute with `berkowitzCoeff`. -/
theorem berkowitzCoeff_map {L : Type*} [CommRing L] (f : K →+* L) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) (d : ℕ) :
    berkowitzCoeff (A.map f) k d = f (berkowitzCoeff A k d) := by
  match d with
  | 0 => simp [berkowitzCoeff]
  | 1 => simp [berkowitzCoeff]
  | m + 2 =>
    simp only [berkowitzCoeff, trailingSubMat_map, map_neg, map_sum, map_mul, Matrix.map_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← f.mapMatrix_apply, ← map_pow, f.mapMatrix_apply, Matrix.map_apply]

/-- Ring homomorphisms commute with `berkowitzMatrix`. -/
theorem berkowitzMatrix_map {L : Type*} [CommRing L] (f : K →+* L) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    berkowitzMatrix (A.map f) k = (berkowitzMatrix A k).map f := by
  ext i j
  simp only [berkowitzMatrix, Matrix.of_apply, Matrix.map_apply]
  split_ifs
  · exact berkowitzCoeff_map f A k _
  · exact (map_zero f).symm

/-- Cancellation of a monic polynomial factor on matrix entries over `K[X]`. -/
private theorem eq_of_monic_smul_eq {m : ℕ} {p : K[X]} (hp : p.Monic)
    {U V : Matrix (Fin m) (Fin m) K[X]} (h : p • U = p • V) : U = V :=
  Matrix.ext fun i j => hp.isRegular.left (congrFun (congrFun h i) j)

/-- Explicit Cayley–Hamilton power series candidate for `adjugate (charmatrix M)`. -/
private noncomputable def charmatrixAdjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i j =>
    ∑ d ∈ Finset.range m,
      C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) i j) *
        X ^ (m - 1 - d)

private theorem map_mul_charmatrixAdjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (i j : Fin m) :
    ((M.map C) * charmatrixAdjugateSeries M) i j =
      ∑ d ∈ Finset.range m,
        C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d + 1 - r)) i j) *
          X ^ (m - 1 - d) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, charmatrixAdjugateSeries, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : M ^ (d + 1 - r) = M * M ^ (d - r) := by
    rw [show d + 1 - r = (d - r) + 1 by omega, pow_succ']
  rw [hpow, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul]
  ring

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  rfl

private theorem coeff_zero_charmatrix_mul_adjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (i j : Fin m) :
    -∑ r ∈ Finset.range m, M.charpoly.coeff (m - r) * (M ^ (m - r)) i j =
      M.charpoly.coeff 0 * (1 : Matrix (Fin m) (Fin m) K) i j := by
  nontriviality K
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    have hdeg : M.charpoly.natDegree = m' + 1 := by
      simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
    have hCH : ∑ t ∈ Finset.range (m' + 2), M.charpoly.coeff t * (M ^ t) i j = 0 := by
      have hae := M.aeval_self_charpoly
      rw [Polynomial.aeval_eq_sum_range' (n := m' + 2) (by omega)] at hae
      have hij := congrFun (congrFun hae i) j
      simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] using hij
    rw [Finset.sum_range_succ'] at hCH
    have hrev : ∑ r ∈ Finset.range (m' + 1),
        M.charpoly.coeff (m' + 1 - r) * (M ^ (m' + 1 - r)) i j =
        ∑ k ∈ Finset.range (m' + 1), M.charpoly.coeff (k + 1) * (M ^ (k + 1)) i j := by
      refine Finset.sum_bij (fun r _ => m' - r) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have := Finset.mem_range.mp hr₁
        have := Finset.mem_range.mp hr₂
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨m' - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [show m' + 1 - r = (m' - r) + 1 by omega]
    rw [hrev, neg_eq_iff_add_eq_zero]
    simpa only [pow_zero] using hCH

private theorem sum_range_ite_eq_sub {α : Type*} [AddCommMonoid α]
    {m a t : ℕ} (f : ℕ → α) (h1 : t ≤ a) (h2 : a - t < m) (huniq : 0 < t ∨ a + 1 = m) :
    (∑ d ∈ Finset.range m, if t = a - d then f d else 0) = f (a - t) := by
  rw [Finset.sum_eq_single (a - t)]
  · exact ite_eq_left (by omega)
  · intro d hd hne
    have := Finset.mem_range.mp hd
    exact ite_eq_right (by omega)
  · intro h
    exact absurd (Finset.mem_range.mpr h2) h

private theorem charmatrix_mul_charmatrixAdjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    M.charmatrix * charmatrixAdjugateSeries M = M.charpoly • (1 : Matrix (Fin m) (Fin m) K[X]) := by
  nontriviality K
  set q := fun r : ℕ => M.charpoly.coeff (m - r)
  have hdeg : M.charpoly.natDegree = m := by
    simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
  refine Matrix.ext fun i j => ?_
  have hLHS : (M.charmatrix * charmatrixAdjugateSeries M) i j =
      X * charmatrixAdjugateSeries M i j - ((M.map C) * charmatrixAdjugateSeries M) i j := by
    have hch : M.charmatrix = scalar (Fin m) X - M.map C := rfl
    rw [hch, Matrix.sub_mul, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
  rw [hLHS, map_mul_charmatrixAdjugateSeries, Matrix.smul_apply, smul_eq_mul]
  ext t
  rw [Polynomial.coeff_sub]
  dsimp only [charmatrixAdjugateSeries, Matrix.of_apply]
  rw [Finset.mul_sum, coeff_finset_sum, coeff_finset_sum]
  have hXB : ∑ d ∈ Finset.range m,
      (X * (C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j) *
        X ^ (m - 1 - d))).coeff t =
      ∑ d ∈ Finset.range m,
        if t = m - d then ∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < m := Finset.mem_range.mp hd
    have hterm : X * (C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j) *
        X ^ (m - 1 - d)) =
        C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j) * X ^ (m - d) := by
      rw [show m - d = (m - 1 - d) + 1 by omega, pow_succ']
      ring
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hMBc : ∑ d ∈ Finset.range m,
      (C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d + 1 - r)) i j) *
        X ^ (m - 1 - d)).coeff t =
      ∑ d ∈ Finset.range m,
        if t = m - 1 - d then ∑ r ∈ Finset.range (d + 1), q r * (M ^ (d + 1 - r)) i j else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hone_rhs : (M.charpoly * (1 : Matrix (Fin m) (Fin m) K[X]) i j).coeff t =
      M.charpoly.coeff t * (1 : Matrix (Fin m) (Fin m) K) i j := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  rw [hXB, hMBc, hone_rhs]
  by_cases ht_gt : m < t
  · rw [Finset.sum_eq_zero fun d _ => ite_eq_right (by omega),
      Finset.sum_eq_zero fun d _ => ite_eq_right (by omega), sub_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · by_cases ht_eq : t = m
    · subst ht_eq
      cases t with
      | zero => exact Fin.elim0 i
      | succ m' =>
        rw [sum_range_ite_eq_sub _ le_rfl (by omega) (.inl (Nat.succ_pos _)),
          Finset.sum_eq_zero fun d _ => ite_eq_right (by omega), sub_zero]
        simp only [Nat.sub_self, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, pow_zero, q]
    · by_cases ht0 : t = 0
      · subst ht0
        cases m with
        | zero => exact Fin.elim0 i
        | succ m' =>
          rw [Finset.sum_eq_zero fun d hd => by
                have := Finset.mem_range.mp hd
                exact ite_eq_right (by omega),
            Nat.add_sub_cancel,
            sum_range_ite_eq_sub (a := m') _ (Nat.zero_le _) (by omega) (.inr rfl),
            zero_sub]
          simpa only [Nat.sub_zero] using coeff_zero_charmatrix_mul_adjugateSeries M i j
      · rw [sum_range_ite_eq_sub _ (by omega) (by omega) (.inl (by omega)),
          sum_range_ite_eq_sub (a := m - 1) _ (by omega) (by omega) (.inl (by omega)),
          show m - 1 - t + 1 = m - t by omega, Finset.sum_range_succ, add_sub_cancel_left,
          Nat.sub_self, pow_zero]
        simp only [q, show m - (m - t) = t by omega]

/-- Explicit power-series expansion of `adjugate (charmatrix M)` via Cayley–Hamilton:
`adj(X·I - M) = ∑_{d < m} (∑_{r ≤ d} q_r M^{d - r}) X^{m - 1 - d}`, where `q_r = coeff (m - r)`. -/
private theorem adjugate_charmatrix_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    M.charmatrix.adjugate = charmatrixAdjugateSeries M := by
  have hsmul : M.charpoly • charmatrixAdjugateSeries M = M.charpoly • M.charmatrix.adjugate := by
    calc M.charpoly • charmatrixAdjugateSeries M
        = (M.charpoly • (1 : Matrix (Fin m) (Fin m) K[X])) * charmatrixAdjugateSeries M := by
          rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (M.charmatrix.adjugate * M.charmatrix) * charmatrixAdjugateSeries M := by
          rw [Matrix.adjugate_mul]
          rfl
      _ = M.charmatrix.adjugate * (M.charmatrix * charmatrixAdjugateSeries M) := Matrix.mul_assoc ..
      _ = M.charmatrix.adjugate * (M.charpoly • 1) := by
          rw [charmatrix_mul_charmatrixAdjugateSeries]
      _ = M.charpoly • M.charmatrix.adjugate := by rw [Matrix.mul_smul, Matrix.mul_one]
  exact (eq_of_monic_smul_eq M.charpoly_monic hsmul).symm

/-- **Samuelson block characteristic-polynomial identity** over any commutative ring `K`:
for `A : Matrix (Fin (m + 1)) (Fin (m + 1)) K` with `M = A.submatrix Fin.succ Fin.succ`,
`A.charpoly = (X - C (A 0 0)) * M.charpoly` minus the `R · adj(X·I - M) · S` bilinear sum. -/
private theorem charpoly_block_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    A.charpoly = (X - C (A 0 0)) * M.charpoly -
      ∑ k : Fin m, ∑ j : Fin m,
        C (A 0 k.succ) * M.charmatrix.adjugate k j * C (A j.succ 0) := by
  intro M
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have he0 : e (Sum.inl 0) = 0 := by
    ext
    simp [e]
  have hes : ∀ j : Fin m, e (Sum.inr j) = j.succ := fun j => by
    ext
    simp [e]
  let A' : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) K := A.submatrix e e
  have hchar_eq : A'.charpoly = A.charpoly := by
    rw [Matrix.charpoly, Matrix.charpoly]
    have hch : A'.charmatrix = A.charmatrix.submatrix e e := by
      refine Matrix.ext fun a b => ?_
      rcases a with a | a <;> rcases b with b | b
      · fin_cases a
        fin_cases b
        simp [A', Matrix.charmatrix]
      · fin_cases a
        simp [A', Matrix.charmatrix, he0, hes, Matrix.diagonal, (Fin.succ_ne_zero _).symm]
      · fin_cases b
        simp [A', Matrix.charmatrix, he0, hes, Matrix.diagonal, Fin.succ_ne_zero]
      · simp [A', Matrix.charmatrix, hes, Matrix.diagonal]
    rw [hch]
    exact Matrix.det_reindex_self e.symm A.charmatrix
  rw [← hchar_eq]
  let R : Matrix (Fin 1) (Fin m) K[X] := Matrix.of fun _ j => C (A 0 j.succ)
  let S : Matrix (Fin m) (Fin 1) K[X] := Matrix.of fun i _ => C (A i.succ 0)
  let D₁₁ : Matrix (Fin 1) (Fin 1) K[X] := Matrix.of fun _ _ => X - C (A 0 0)
  have hA'ch : A'.charmatrix = Matrix.fromBlocks D₁₁ (-R) (-S) M.charmatrix := by
    refine Matrix.ext fun a b => ?_
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a
      fin_cases b
      simp [A', D₁₁, Matrix.charmatrix, he0]
    · fin_cases a
      simp [A', R, Matrix.charmatrix, he0, hes]
    · fin_cases b
      simp [A', S, Matrix.charmatrix, he0, hes]
    · simp [A', M, Matrix.charmatrix, hes, Matrix.diagonal]
  let L₁₁ : Matrix (Fin 1) (Fin 1) K[X] := Matrix.of fun _ _ => M.charpoly
  let L₁₂ : Matrix (Fin 1) (Fin m) K[X] := R * M.charmatrix.adjugate
  let L : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) K[X] := Matrix.fromBlocks L₁₁ L₁₂ 0 1
  have hdetL : L.det = M.charpoly := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_one]
    rfl
  have h12_zero : L₁₁ * (-R) + L₁₂ * M.charmatrix = 0 := by
    rw [Matrix.mul_neg]
    have h1 : L₁₁ * R = M.charpoly • R := by
      ext i j
      fin_cases i
      simp [L₁₁, Matrix.mul_apply]
    have h2 : L₁₂ * M.charmatrix = M.charpoly • R := by
      dsimp only [L₁₂]
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
      rfl
    rw [h1, h2, neg_add_cancel]
  have hprod : L * A'.charmatrix =
      Matrix.fromBlocks (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 (-S) M.charmatrix := by
    rw [hA'ch, Matrix.fromBlocks_multiply, h12_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.zero_mul, Matrix.one_mul, zero_add, zero_add]
  have hdet_prod : (L * A'.charmatrix).det = (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 0 * M.charpoly := by
    rw [hprod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    rfl
  rw [Matrix.det_mul, hdetL] at hdet_prod
  have h11_val : (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 0 =
      (X - C (A 0 0)) * M.charpoly -
        ∑ k : Fin m, ∑ j : Fin m,
          C (A 0 k.succ) * M.charmatrix.adjugate k j * C (A j.succ 0) := by
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
      L₁₁, L₁₂, D₁₁, R, S, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, sub_eq_add_neg, Finset.sum_mul]
    rw [mul_comm M.charpoly, Finset.sum_comm]
  rw [h11_val, mul_comm _ M.charpoly] at hdet_prod
  exact M.charpoly_monic.isRegular.left hdet_prod

private theorem coeff_X_sub_C_mul_of_natDegree {m : ℕ} (a : K) {p : K[X]}
    (hp : p.natDegree = m) {i : ℕ} (hi : i ≤ m + 1) :
    ((X - C a) * p).coeff (m + 1 - i) =
      (if i ≤ m then p.coeff (m - i) else 0) +
      (if 1 ≤ i then (-a) * p.coeff (m - (i - 1)) else 0) := by
  have hcoeff_X_mul (k : ℕ) : (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
    cases k <;> simp
  rw [sub_mul, Polynomial.coeff_sub, hcoeff_X_mul, Polynomial.coeff_C_mul]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.zero_le, show ¬ (1 : ℕ) ≤ 0 by decide, add_zero]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m + 1 by omega),
      mul_zero, sub_zero]
  · by_cases him : i ≤ m
    · rw [ite_eq_right (by omega : m + 1 - i ≠ 0), show m + 1 - i - 1 = m - i by omega,
        show m + 1 - i = m - (i - 1) by omega, ite_eq_left him, ite_eq_left (by omega : 1 ≤ i)]
      ring
    · have hieq : i = m + 1 := by omega
      subst hieq
      simp only [Nat.sub_self, ↓reduceIte, show ¬ m + 1 ≤ m by omega,
        show 1 ≤ m + 1 by omega, Nat.add_sub_cancel, zero_add]
      ring

private theorem coeff_bilinear_adjugateSeries {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : ℕ) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    (∑ k : Fin m, ∑ j : Fin m,
        C (A 0 k.succ) * charmatrixAdjugateSeries M k j * C (A j.succ 0)).coeff (m + 1 - i) =
      ∑ d ∈ Finset.range m,
        if m + 1 - i = m - 1 - d then
          ∑ r ∈ Finset.range (d + 1),
            (∑ k : Fin m, ∑ j : Fin m, A 0 k.succ * (M ^ (d - r)) k j * A j.succ 0) *
              M.charpoly.coeff (m - r)
        else 0 := by
  intro M
  simp only [coeff_finset_sum, charmatrixAdjugateSeries, Matrix.of_apply]
  have hterm (k j : Fin m) :
      (C (A 0 k.succ) *
          (∑ d ∈ Finset.range m,
            C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) k j) *
              X ^ (m - 1 - d)) *
          C (A j.succ 0)).coeff (m + 1 - i) =
        ∑ d ∈ Finset.range m,
          if m + 1 - i = m - 1 - d then
            ∑ r ∈ Finset.range (d + 1),
              A 0 k.succ * (M ^ (d - r)) k j * A j.succ 0 * M.charpoly.coeff (m - r)
          else 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hre : C (A 0 k.succ) *
        (C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) k j) *
          X ^ (m - 1 - d)) * C (A j.succ 0) =
        C (A 0 k.succ *
          (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) k j) *
          A j.succ 0) * X ^ (m - 1 - d) := by
      simp only [map_mul]
      ring
    rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdeq : m + 1 - i = m - 1 - d
  · simp only [hdeq, ↓reduceIte]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  · simp only [hdeq, ↓reduceIte, Finset.sum_const_zero]

/-- **Samuelson's recurrence on characteristic polynomial coefficients**: for
`A : Matrix (Fin (m + 1)) (Fin (m + 1)) K` with trailing submatrix
`M = A.submatrix Fin.succ Fin.succ`, every coefficient `A.charpoly.coeff (m + 1 - i)` (`i ≤ m + 1`)
is the convolution of `berkowitzCoeff A 0` with the coefficients of `M.charpoly`. -/
private theorem samuelson_charpoly_coeff {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {i : ℕ} (hi : i ≤ m + 1) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    A.charpoly.coeff (m + 1 - i) =
      ∑ j ∈ Finset.range (min (i + 1) (m + 1)),
        berkowitzCoeff A 0 (i - j) * M.charpoly.coeff (m - j) := by
  nontriviality K
  intro M
  have hdegM : M.charpoly.natDegree = m := by
    simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
  have hsub_eq : trailingSubMat A 0 = M := by
    refine Matrix.ext fun a b => ?_
    simp only [trailingSubMat, Matrix.of_apply, M]
    congr 1 <;> ext <;> simp [Fin.succ, Nat.add_comm]
  have hblock := charpoly_block_eq A
  dsimp only at hblock
  rw [hblock, adjugate_charmatrix_eq M, Polynomial.coeff_sub,
    coeff_X_sub_C_mul_of_natDegree (A 0 0) hdegM hi, coeff_bilinear_adjugateSeries A i]
  have hsecond : (∑ d ∈ Finset.range m,
      if m + 1 - i = m - 1 - d then
        ∑ r ∈ Finset.range (d + 1),
          (∑ k : Fin m, ∑ j : Fin m, A 0 k.succ * (M ^ (d - r)) k j * A j.succ 0) *
            M.charpoly.coeff (m - r)
      else 0) =
      if 2 ≤ i then
        -∑ r ∈ Finset.range (i - 1), berkowitzCoeff A 0 (i - r) * M.charpoly.coeff (m - r)
      else 0 := by
    by_cases hi2 : 2 ≤ i
    · rw [ite_eq_left hi2, Finset.sum_eq_single (i - 2)]
      · rw [ite_eq_left (by omega : m + 1 - i = m - 1 - (i - 2)),
          show i - 2 + 1 = i - 1 by omega, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r < i - 1 := Finset.mem_range.mp hr
        rw [show i - r = (i - 2 - r) + 2 by omega, berkowitzCoeff, neg_mul, neg_neg]
        congr 1
        simp only [hsub_eq]
        have hfi (x : Fin m) :
            (⟨(0 : Fin (m + 1)).val + 1 + x.val, by simp only [Fin.val_zero]; omega⟩ :
              Fin (m + 1)) = x.succ := by
          ext
          simp [Fin.succ, Nat.add_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hfi a, hfi b]
        rfl
      · intro d hd hne
        exact ite_eq_right (by have := Finset.mem_range.mp hd; omega)
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right hi2]
      exact Finset.sum_eq_zero fun d hd =>
        ite_eq_right (by have := Finset.mem_range.mp hd; omega)
  rw [hsecond]
  by_cases hi0 : i = 0
  · subst hi0
    simp [berkowitzCoeff]
  · by_cases hi1 : i = 1
    · subst hi1
      cases m with
      | zero => simp [berkowitzCoeff]
      | succ m' =>
        rw [show min (1 + 1) (m' + 1 + 1) = 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [show 1 ≤ m' + 1 by omega, le_rfl, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte,
          Nat.sub_self, Nat.sub_zero, berkowitzCoeff, one_mul, sub_zero, add_comm]
    · have hi2 : 2 ≤ i := by omega
      simp only [hi2, show 1 ≤ i by omega, ↓reduceIte, sub_neg_eq_add]
      by_cases him : i ≤ m
      · rw [ite_eq_left him, Nat.min_eq_left (by omega : i + 1 ≤ m + 1),
          show i + 1 = (i - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show i - 1 + 1 = i by omega, Nat.sub_self, show i - (i - 1) = 1 by omega,
          berkowitzCoeff, one_mul]
        ring
      · have hieq : i = m + 1 := by omega
        subst hieq
        rw [ite_eq_right (by omega : ¬ m + 1 ≤ m),
          Nat.min_eq_right (by omega : m + 1 ≤ m + 1 + 1)]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, show m + 1 - m = 1 by omega, berkowitzCoeff, zero_add]
        ring

private theorem berkowitzCoeff_succ_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (k : Fin m) (d : ℕ) :
    berkowitzCoeff A k.succ d = berkowitzCoeff (A.submatrix Fin.succ Fin.succ) k d := by
  let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
  match d with
  | 0 => rfl
  | 1 => rfl
  | r + 2 =>
    dsimp only [berkowitzCoeff]
    have hdim : m + 1 - 1 - k.succ.val = m - 1 - k.val := by
      simp only [Fin.val_succ]
      omega
    have hsub : trailingSubMat A k.succ =
        (trailingSubMat M k).submatrix (finCongr hdim) (finCongr hdim) := by
      refine Matrix.ext fun a b => ?_
      simp only [trailingSubMat, Matrix.of_apply, Matrix.submatrix_apply, finCongr_apply, M]
      congr 1 <;> ext <;> simp [Fin.succ] <;> omega
    have hpow : (trailingSubMat A k.succ) ^ r =
        ((trailingSubMat M k) ^ r).submatrix (finCongr hdim) (finCongr hdim) := by
      rw [hsub]
      clear hsub
      induction r with
      | zero =>
        refine Matrix.ext fun a b => ?_
        simp [Matrix.one_apply]
      | succ r ihr =>
        rw [pow_succ, pow_succ, ihr]
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl
    congr 1
    have hidx (x : Fin (m + 1 - 1 - k.succ.val)) :
        (⟨k.succ.val + 1 + x.val, by omega⟩ : Fin (m + 1)) =
          (⟨k.val + 1 + (finCongr hdim x).val, by omega⟩ : Fin m).succ := by
      ext
      simp [Fin.succ]
      omega
    refine Fintype.sum_equiv (finCongr hdim) _ _ fun a =>
      Fintype.sum_equiv (finCongr hdim) _ _ fun b => ?_
    rw [hpow]
    simp only [Matrix.submatrix_apply, M, hidx a, hidx b]

private def padZeroMat {m : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun r c =>
    if hr : r.val < m + 1 then
      if hc : c.val < m + 1 then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else 0

private theorem padZeroMat_mul {m : ℕ} (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    padZeroMat (X * Y) = padZeroMat X * padZeroMat Y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r.val < m + 1
  · by_cases hc : c.val < m + 1
    · simp only [padZeroMat, Matrix.of_apply, hr, hc, ↓reduceDIte, Matrix.mul_apply]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl (m + 1)), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.val_castSucc, dite_eq_left k.isLt, dite_eq_left k.isLt]
    · simp only [padZeroMat, Matrix.of_apply, hr, hc, ↓reduceDIte, Matrix.mul_apply]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      split_ifs <;> simp
  · simp only [padZeroMat, Matrix.of_apply, hr, ↓reduceDIte, Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm

private theorem padZeroMat_prod {m : ℕ} (L : List (Matrix (Fin (m + 1)) (Fin (m + 1)) K))
    (hL : L ≠ []) :
    (L.map padZeroMat).prod = padZeroMat L.prod := by
  induction L with
  | nil => exact absurd rfl hL
  | cons X xs ihL =>
    cases xs with
    | nil => simp
    | cons Y ys =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ihL (List.cons_ne_nil _ _),
        ← padZeroMat_mul]

private theorem berkowitzMatrix_succ_eq_padZeroMat {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin m) :
    berkowitzMatrix A k.succ = padZeroMat (berkowitzMatrix (A.submatrix Fin.succ Fin.succ) k) := by
  refine Matrix.ext fun r c => ?_
  simp only [berkowitzMatrix, padZeroMat, Matrix.of_apply]
  by_cases hr : r.val < m + 1
  · by_cases hc : c.val < m + 1
    · simp only [hr, hc, ↓reduceDIte]
      rw [show m + 1 - k.succ.val = m - k.val by simp [Fin.val_succ]]
      split_ifs with h
      · exact berkowitzCoeff_succ_eq A k (r.val - c.val)
      · rfl
    · simp only [hr, hc, ↓reduceDIte]
      rw [ite_eq_right (by simp [Fin.val_succ]; omega)]
  · simp only [hr, ↓reduceDIte]
    rw [ite_eq_right (by simp [Fin.val_succ]; omega)]

/-- **Full Berkowitz Toeplitz product theorem**: for every `n × n` matrix `A` over a commutative
ring `K`, column `0` of `∏_{k = 0}^{n - 1} berkowitzMatrix A k` holds the coefficients of
`A.charpoly` in descending degree order (`i ↦ A.charpoly.coeff (n - i)`). -/
theorem berkowitz_prod_apply_zero {n : ℕ} :
    ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin (n + 1)),
      ((List.ofFn (berkowitzMatrix A)).prod) i 0 = (Matrix.charpoly A).coeff (n - i.val) := by
  induction n with
  | zero =>
    intro A i
    fin_cases i
    simp
  | succ m ih =>
    intro A i
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    rw [List.ofFn_succ, List.prod_cons]
    have hmap : List.ofFn (fun k : Fin m => berkowitzMatrix A k.succ) =
        (List.ofFn (berkowitzMatrix M)).map padZeroMat := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun k => berkowitzMatrix_succ_eq_padZeroMat A k)
    rw [hmap]
    cases m with
    | zero =>
      simp only [List.ofFn_zero, List.map_nil, List.prod_nil, Matrix.mul_one]
      have hsam := samuelson_charpoly_coeff A (i := i.val) (by omega)
      have hM1 : (A.submatrix Fin.succ Fin.succ).charpoly = 1 := by
        rw [Matrix.charpoly, Matrix.det_isEmpty]
      simp only [Nat.min_eq_right (by omega : 1 ≤ i.val + 1), Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, hM1, AddMonoidAlgebra.coeff_one_zero, mul_one] at hsam
      rw [hsam]
      simp only [berkowitzMatrix, Matrix.of_apply, Fin.val_zero, Nat.sub_zero, Nat.zero_le,
        show 0 < 1 by decide, and_true, show i.val ≤ 1 by omega, ↓reduceIte]
    | succ m' =>
      rw [padZeroMat_prod _ (by simp [List.ofFn_succ]), Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [padZeroMat, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero,
        add_zero, Fin.val_castSucc, Fin.is_lt, Fin.val_zero, Nat.zero_lt_succ]
      let term (j : ℕ) : K :=
        if h : j < m' + 2 then
          berkowitzMatrix A 0 i ⟨j, by omega⟩ *
            ((List.ofFn (berkowitzMatrix M)).prod) ⟨j, h⟩ 0
        else 0
      have hrange : ∑ j : Fin (m' + 2),
          berkowitzMatrix A 0 i j.castSucc * ((List.ofFn (berkowitzMatrix M)).prod) j 0 =
          ∑ j ∈ Finset.range (m' + 2), term j := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp only [term, j.isLt, ↓reduceDIte]; rfl
      have hsplit : ∑ j ∈ Finset.range (m' + 2), term j =
          ∑ j ∈ Finset.range (min (i.val + 1) (m' + 2)), term j +
            ∑ k ∈ Finset.range (m' + 2 - min (i.val + 1) (m' + 2)),
              term (min (i.val + 1) (m' + 2) + k) := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le (Nat.min_le_right _ _)]
      have htail : ∑ k ∈ Finset.range (m' + 2 - min (i.val + 1) (m' + 2)),
          term (min (i.val + 1) (m' + 2) + k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only [term]
        split_ifs with h
        · rw [berkowitzMatrix, Matrix.of_apply,
            ite_eq_right (by simp only [Fin.val_zero]; omega), zero_mul]
        · rfl
      have hsum : ∑ j : Fin (m' + 2),
          berkowitzMatrix A 0 i j.castSucc * ((List.ofFn (berkowitzMatrix M)).prod) j 0 =
          ∑ j ∈ Finset.range (min (i.val + 1) (m' + 2)),
            berkowitzCoeff A 0 (i.val - j) * M.charpoly.coeff (m' + 1 - j) := by
        rw [hrange, hsplit, htail, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hjm : j < m' + 2 := by omega
        have hji : j ≤ i.val := by omega
        dsimp only [term]
        rw [dite_eq_left hjm, ih M ⟨j, hjm⟩]
        simp only [berkowitzMatrix, Matrix.of_apply, Fin.val_zero, Nat.sub_zero,
          hji, hjm, show i.val ≤ m' + 2 by omega, and_self, ↓reduceIte]
      exact hsum.trans (samuelson_charpoly_coeff A (i := i.val) (by omega)).symm

/-- **Berkowitz (1984) Toeplitz Determinant Theorem** [Berkowitz1984]: over any commutative ring
`K`, the `(n, 0)` entry of `∏_{k = 0}^{n - 1} berkowitzMatrix A k` equals `(-1) ^ n * A.det`. -/
theorem berkowitz_prod_eq_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ((List.ofFn (berkowitzMatrix A)).prod) ⟨n, Nat.lt_succ_self n⟩ 0 = (-1 : K) ^ n * A.det := by
  rw [berkowitz_prod_apply_zero, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    ← mul_assoc, ← mul_pow]
  simp

end Algebra

/-! ### Part 2: Hadamard/Leibniz Bounds & Exact Two's-Complement `ZMod (2 ^ W)` Arithmetic -/

section BoundsAndTwoComplement

/-- **Leibniz entry bound on integer determinants**: if `|A i j| ≤ M` for all `i, j`, then
`|A.det| ≤ (n * M) ^ n`. -/
theorem abs_det_le_pow_of_entries_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {M : ℕ}
    (hA : ∀ i j, |A i j| ≤ M) : |A.det| ≤ (n * M : ℤ) ^ n := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (M : ℤ) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, |A (σ i) i| ≤ (M : ℤ) ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
              (Nat.cast_nonneg M)
        simpa only [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ
    _ = (n.factorial : ℤ) * (M : ℤ) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (n : ℤ) ^ n * (M : ℤ) ^ n := by
        have hfac : (n.factorial : ℤ) ≤ (n : ℤ) ^ n := by
          exact_mod_cast Nat.factorial_le_pow n
        exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (Nat.cast_nonneg M) n)
    _ = (n * M : ℤ) ^ n := (mul_pow (n : ℤ) (M : ℤ) n).symm

/-- Entry magnitude bound for powers of a matrix with `|B i j| ≤ M`. -/
private theorem abs_pow_entry_le {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} {M : ℕ}
    (hB : ∀ i j, |B i j| ≤ M) (d : ℕ) (i j : Fin m) :
    |(B ^ d) i j| ≤ ((m * M + 1 : ℕ) : ℤ) ^ d := by
  induction d generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc |∑ k : Fin m, (B ^ d) i k * B k j|
        ≤ ∑ k : Fin m, |(B ^ d) i k * B k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, ((m * M + 1 : ℕ) : ℤ) ^ d * (M : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (ih i k) (hB k j) (abs_nonneg _)
            (pow_nonneg (Nat.cast_nonneg _) d)
      _ = ((m * M : ℕ) : ℤ) * ((m * M + 1 : ℕ) : ℤ) ^ d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          ring
      _ ≤ ((m * M + 1 : ℕ) : ℤ) * ((m * M + 1 : ℕ) : ℤ) ^ d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (m * M))
            (pow_nonneg (Nat.cast_nonneg _) d)
      _ = ((m * M + 1 : ℕ) : ℤ) ^ (d + 1) := (pow_succ' _ d).symm

/-- Entry magnitude bound on each Berkowitz Toeplitz matrix `berkowitzMatrix A k`. -/
private theorem abs_berkowitzMatrix_le {n M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |A i j| ≤ M) (k : Fin n) (i j : Fin (n + 1)) :
    |berkowitzMatrix A k i j| ≤ ((n * M + 1 : ℕ) : ℤ) ^ n := by
  dsimp only [berkowitzMatrix, Matrix.of_apply]
  split_ifs with h
  · match hdiff : i.val - j.val with
    | 0 =>
      simp only [berkowitzCoeff, abs_one]
      exact one_le_pow₀ (by exact_mod_cast Nat.succ_pos (n * M))
    | 1 =>
      simp only [berkowitzCoeff, abs_neg]
      have hn1 : 1 ≤ n := by omega
      have hM : (M : ℤ) ≤ (n * M + 1 : ℕ) := by
        have : M ≤ n * M + 1 := (Nat.le_mul_of_pos_left M hn1).trans (Nat.le_succ _)
        exact_mod_cast this
      exact (hA k k).trans (hM.trans (le_self_pow₀ (by exact_mod_cast Nat.succ_pos (n * M))
        (by omega)))
    | r + 2 =>
      have hr : r + 2 ≤ n := by omega
      simp only [berkowitzCoeff, abs_neg]
      set m := n - 1 - k.val
      have hm_le : m ≤ n := by omega
      calc |∑ a : Fin m, ∑ b : Fin m,
              A k ⟨k.val + 1 + a.val, by omega⟩ *
                ((trailingSubMat A k) ^ r) a b *
                A ⟨k.val + 1 + b.val, by omega⟩ k|
          ≤ ∑ a : Fin m, ∑ b : Fin m,
              |A k ⟨k.val + 1 + a.val, by omega⟩ *
                ((trailingSubMat A k) ^ r) a b *
                A ⟨k.val + 1 + b.val, by omega⟩ k| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _a : Fin m, ∑ _b : Fin m,
              (M : ℤ) * ((m * M + 1 : ℕ) : ℤ) ^ r * (M : ℤ) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            have hpow := abs_pow_entry_le (B := trailingSubMat A k)
              (fun p q => hA ⟨k.val + 1 + p.val, by omega⟩ ⟨k.val + 1 + q.val, by omega⟩) r a b
            have h1 := mul_le_mul (hA k ⟨k.val + 1 + a.val, by omega⟩) hpow (abs_nonneg _)
              (Nat.cast_nonneg M)
            exact mul_le_mul h1 (hA ⟨k.val + 1 + b.val, by omega⟩ k) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (Nat.cast_nonneg _) r))
        _ = ((m * M : ℕ) : ℤ) ^ 2 * ((m * M + 1 : ℕ) : ℤ) ^ r := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul]
            ring
        _ ≤ ((n * M + 1 : ℕ) : ℤ) ^ 2 * ((n * M + 1 : ℕ) : ℤ) ^ r := by
            have h1 : ((m * M : ℕ) : ℤ) ≤ ((n * M + 1 : ℕ) : ℤ) := by
              exact_mod_cast (Nat.mul_le_mul_right M hm_le).trans (Nat.le_succ _)
            have h2 : ((m * M + 1 : ℕ) : ℤ) ≤ ((n * M + 1 : ℕ) : ℤ) := by
              exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right M hm_le) 1
            exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 r)
              (pow_nonneg (Nat.cast_nonneg _) r) (pow_nonneg (Nat.cast_nonneg _) 2)
        _ = ((n * M + 1 : ℕ) : ℤ) ^ (r + 2) := by rw [← pow_add, Nat.add_comm 2 r]
        _ ≤ ((n * M + 1 : ℕ) : ℤ) ^ n :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos (n * M)) hr
  · simp only [abs_zero]
    exact pow_nonneg (Nat.cast_nonneg _) n

/-- **Intermediate Toeplitz subproduct bound**: every contiguous subproduct of Berkowitz matrices
has every entry strictly bounded in absolute value by `2 ^ (W - 1)` whenever
`2 * ((n + 1) * (n * M + 1) ^ n) ^ n < 2 ^ W`. -/
theorem berkowitz_subprod_entry_abs_lt {n M W : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |A i j| ≤ M)
    (hW : 2 * ((n + 1) * (n * M + 1) ^ n) ^ n < 2 ^ W)
    (a b : ℕ) (_ha : a ≤ b) (hb : b ≤ n) (i j : Fin (n + 1)) :
    |(((List.ofFn (berkowitzMatrix A)).take b).drop a).prod i j| < (2 : ℤ) ^ (W - 1) := by
  have hW1 : 1 ≤ W := by
    by_contra h0
    have hW0 : W = 0 := by omega
    subst hW0
    have : 1 ≤ ((n + 1) * (n * M + 1) ^ n) ^ n :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos n) (Nat.one_le_pow _ _ (Nat.succ_pos _)))
    omega
  set B_mat : ℕ := (n * M + 1) ^ n
  have hprod_le : ∀ (L : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)),
      (∀ X ∈ L, ∀ r c, |X r c| ≤ B_mat) →
      ∀ r c, |L.prod r c| ≤ ((n + 1 : ℕ) : ℤ) ^ L.length * (B_mat : ℤ) ^ L.length := by
    intro L
    induction L with
    | nil =>
      intro _ r c
      simp only [List.prod_nil, List.length_nil, pow_zero, mul_one]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
    | cons X xs ih =>
      intro hX r c
      rw [List.prod_cons, List.length_cons, Matrix.mul_apply]
      have hxs := ih (fun Y hY => hX Y (List.mem_cons_of_mem X hY))
      calc |∑ k : Fin (n + 1), X r k * xs.prod k c|
          ≤ ∑ k : Fin (n + 1), |X r k * xs.prod k c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (n + 1), (B_mat : ℤ) *
              (((n + 1 : ℕ) : ℤ) ^ xs.length * (B_mat : ℤ) ^ xs.length) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hX X List.mem_cons_self r k) (hxs k c) (abs_nonneg _)
              (Nat.cast_nonneg _)
        _ = ((n + 1 : ℕ) : ℤ) ^ (xs.length + 1) * (B_mat : ℤ) ^ (xs.length + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              pow_succ']
            ring
  set L := ((List.ofFn (berkowitzMatrix A)).take b).drop a
  have hmem : ∀ X ∈ L, ∀ r c, |X r c| ≤ B_mat := by
    intro X hX r c
    have h1 := List.mem_of_mem_drop hX
    have h2 := List.mem_of_mem_take h1
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h2
    simpa only [B_mat, Nat.cast_pow] using abs_berkowitzMatrix_le hA k r c
  have hlen : L.length ≤ n := by
    simp only [L, List.length_drop, List.length_take, List.length_ofFn]
    omega
  have hle1 := hprod_le L hmem i j
  rw [← mul_pow] at hle1
  have hle2 : (((n + 1 : ℕ) : ℤ) * (B_mat : ℤ)) ^ L.length ≤
      (((n + 1 : ℕ) : ℤ) * (B_mat : ℤ)) ^ n := by
    have hpos : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) * (B_mat : ℤ) := by
      have : 1 ≤ (n + 1) * B_mat :=
        Nat.mul_pos (Nat.succ_pos n) (Nat.one_le_pow _ _ (Nat.succ_pos _))
      exact_mod_cast this
    exact pow_le_pow_right₀ hpos hlen
  have hlt : (((n + 1 : ℕ) : ℤ) * (B_mat : ℤ)) ^ n < (2 : ℤ) ^ (W - 1) := by
    have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
    have hnat : ((n + 1) * B_mat) ^ n < 2 ^ (W - 1) := by omega
    exact_mod_cast hnat
  exact (hle1.trans hle2).trans_lt hlt

/-- Exact two's-complement bit-width sufficient to hold `A.det` for every `n × n` matrix with
`b`-bit signed entries (`|A i j| ≤ 2 ^ b`): `W = n * (b + Nat.size (n + 1)) + 2`. -/
@[expose] def detWordWidth (n b : ℕ) : ℕ :=
  n * (b + Nat.size (n + 1)) + 2

/-- `detWordWidth n b ≥ 2` for all `n, b`. -/
theorem two_le_detWordWidth (n b : ℕ) : 2 ≤ detWordWidth n b := by
  dsimp only [detWordWidth]; omega

/-- For `1 ≤ n`, `b + 1 ≤ detWordWidth n b`. -/
theorem succ_le_detWordWidth {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : b + 1 ≤ detWordWidth n b := by
  dsimp only [detWordWidth]
  have hsz : 1 ≤ Nat.size (n + 1) := Nat.size_pos.mpr (Nat.succ_pos n)
  nlinarith

/-- For every `n × n` integer matrix with `|A i j| ≤ 2 ^ b`,
`|A.det| < 2 ^ (detWordWidth n b - 1)`. -/
theorem abs_det_lt_two_pow_detWordWidth {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |A i j| ≤ (2 ^ b : ℕ)) :
    |A.det| < (2 : ℤ) ^ (detWordWidth n b - 1) := by
  have hle := abs_det_le_pow_of_entries_le hA
  have hnat : (n * 2 ^ b) ^ n < 2 ^ (detWordWidth n b - 1) := by
    have h1 : n < 2 ^ Nat.size (n + 1) := (Nat.lt_succ_self n).trans (Nat.lt_size_self (n + 1))
    have h2 : n * 2 ^ b ≤ 2 ^ (b + Nat.size (n + 1)) := by
      rw [pow_add, mul_comm (2 ^ b)]
      exact Nat.mul_le_mul_right (2 ^ b) h1.le
    calc (n * 2 ^ b) ^ n
        ≤ (2 ^ (b + Nat.size (n + 1))) ^ n := Nat.pow_le_pow_left h2 n
      _ = 2 ^ (n * (b + Nat.size (n + 1))) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (n * (b + Nat.size (n + 1)) + 1) :=
          Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
      _ = 2 ^ (detWordWidth n b - 1) := by dsimp only [detWordWidth]; simp
  exact hle.trans_lt (by exact_mod_cast hnat)

/-- Signed two's-complement integer value of a `W`-bit little-endian function `f : ℕ → Bool`
(bit `W - 1` has weight `-2 ^ (W - 1)`). -/
@[expose] def signedVal (f : ℕ → Bool) (W : ℕ) : ℤ :=
  if W = 0 then 0
  else if f (W - 1) then ((∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l : ℕ) : ℤ) - (2 : ℤ) ^ W
  else ((∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l : ℕ) : ℤ)

private theorem signedVal_eq_wordVal (f : ℕ → Bool) (W : ℕ) :
    signedVal f W =
      if W = 0 then 0
      else if f (W - 1) then (wordVal f W : ℤ) - (2 : ℤ) ^ W
      else (wordVal f W : ℤ) := rfl

/-- Signed two's-complement integer value of a `BitString W`. -/
@[expose] def twoComplementVal {W : ℕ} (v : BitString W) : ℤ :=
  signedVal (fun l => if hl : l < W then v ⟨l, hl⟩ else false) W

private theorem signedVal_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ l < W, f l = g l) :
    signedVal f W = signedVal g W := by
  rw [signedVal_eq_wordVal, signedVal_eq_wordVal]
  by_cases hW : W = 0
  · rw [ite_eq_left hW, ite_eq_left hW]
  · rw [ite_eq_right hW, ite_eq_right hW, h (W - 1) (by omega), wordVal_congr h]

private theorem signedVal_bounds (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    -((2 : ℤ) ^ (W - 1)) ≤ signedVal f W ∧ signedVal f W < (2 : ℤ) ^ (W - 1) := by
  have hsplit : wordVal f W = wordVal f (W - 1) + (f (W - 1)).toNat * 2 ^ (W - 1) := by
    conv_lhs => rw [wordVal, show W = (W - 1) + 1 by omega, Finset.sum_range_succ]
    rfl
  have hlt : wordVal f (W - 1) < 2 ^ (W - 1) := wordVal_lt f (W - 1)
  have hltZ : (wordVal f (W - 1) : ℤ) < (2 : ℤ) ^ (W - 1) := by exact_mod_cast hlt
  have hpow : (2 : ℤ) ^ W = 2 * (2 : ℤ) ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  rw [signedVal_eq_wordVal]
  rw [ite_eq_right (by omega : W ≠ 0)]
  cases hf : f (W - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, hsplit, hf, Bool.toNat_false, zero_mul, Nat.add_zero]
    omega
  · simp only [↓reduceIte, hsplit, hf, Bool.toNat_true, one_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, hpow]
    omega

private theorem signedVal_zmod_eq (f : ℕ → Bool) (W : ℕ) :
    (signedVal f W : ZMod (2 ^ W)) = (wordVal f W : ZMod (2 ^ W)) := by
  rw [signedVal_eq_wordVal]
  by_cases hW : W = 0
  · subst hW; simp [wordVal]
  · rw [ite_eq_right hW]
    split_ifs
    · push_cast
      have h0 : ((2 : ZMod (2 ^ W)) ^ W) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 ^ W)
      rw [h0, sub_zero]
    · simp

/-- **Exact two's-complement recovery from `ZMod (2 ^ W)`**: if `|z| < 2 ^ (W - 1)` and
`wordVal f W ≡ z (mod 2 ^ W)`, then `signedVal f W = z`. -/
private theorem signedVal_eq_of_zmod_eq {f : ℕ → Bool} {W : ℕ} {z : ℤ} (hW : 1 ≤ W)
    (hz : |z| < (2 : ℤ) ^ (W - 1))
    (hmod : (wordVal f W : ZMod (2 ^ W)) = (z : ZMod (2 ^ W))) :
    signedVal f W = z := by
  have heq : (signedVal f W : ZMod (2 ^ W)) = (z : ZMod (2 ^ W)) :=
    (signedVal_zmod_eq f W).trans hmod
  have hdvd : ((2 ^ W : ℕ) : ℤ) ∣ (z - signedVal f W) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (signedVal f W) z (2 ^ W)).mp heq
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨hlo, hhi⟩ := signedVal_bounds f hW
  have hzlo : -(2 : ℤ) ^ (W - 1) < z := (abs_lt.mp hz).1
  have hzhi : z < (2 : ℤ) ^ (W - 1) := (abs_lt.mp hz).2
  have hpow : ((2 ^ W : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (W - 1) := by
    push_cast
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  rw [hpow] at hk
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (W - 1) := by positivity
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- Bitwise complement plus one equals negation modulo `2 ^ W`. -/
private theorem wordVal_not_add_one_zmod (f : ℕ → Bool) (W : ℕ) :
    ((wordVal (fun l => !(f l)) W + 1 : ℕ) : ZMod (2 ^ W)) =
      -(wordVal f W : ZMod (2 ^ W)) := by
  have hsum : wordVal f W + wordVal (fun l => !(f l)) W + 1 = 2 ^ W := by
    induction W with
    | zero => simp [wordVal]
    | succ W ih =>
      rw [wordVal, Finset.sum_range_succ, wordVal, Finset.sum_range_succ, pow_succ']
      have hbit : (f W).toNat + (!(f W)).toNat = 1 := by cases f W <;> decide
      have hmul : (f W).toNat * 2 ^ W + (!(f W)).toNat * 2 ^ W = 2 ^ W := by
        rw [← Nat.add_mul, hbit, one_mul]
      change wordVal f W + (f W).toNat * 2 ^ W +
        (wordVal (fun l => !(f l)) W + (!(f W)).toNat * 2 ^ W) + 1 = 2 * 2 ^ W
      omega
  have hcast :
      (wordVal f W : ZMod (2 ^ W)) +
        ((wordVal (fun l => !(f l)) W + 1 : ℕ) : ZMod (2 ^ W)) = 0 := by
    have : ((wordVal f W + (wordVal (fun l => !(f l)) W + 1) : ℕ) : ZMod (2 ^ W)) = 0 := by
      rw [show wordVal f W + (wordVal (fun l => !(f l)) W + 1) = 2 ^ W by omega]
      exact ZMod.natCast_self (2 ^ W)
    simpa only [Nat.cast_add] using this
  exact eq_neg_of_add_eq_zero_right hcast

/-- Sign-extending a `(b + 1)`-bit two's-complement word `x` to `W ≥ b + 1` bits preserves its value
in `ZMod (2 ^ W)`. -/
private theorem wordVal_signExt_zmod (x : ℕ → Bool) {b W : ℕ} (hbW : b + 1 ≤ W) :
    (wordVal (fun l => x (min l b)) W : ZMod (2 ^ W)) =
      (signedVal x (b + 1) : ZMod (2 ^ W)) := by
  have hsplit : wordVal (fun l => x (min l b)) W =
      wordVal x b + (x b).toNat * (2 ^ W - 2 ^ b) := by
    have h1 : wordVal (fun l => x (min l b)) W =
        wordVal (fun l => x (min l b)) b +
          ∑ k ∈ Finset.range (W - b), (x (min (b + k) b)).toNat * 2 ^ (b + k) := by
      conv_lhs => rw [wordVal, show W = b + (W - b) by omega, Finset.sum_range_add]
      rfl
    have hlo : wordVal (fun l => x (min l b)) b = wordVal x b :=
      wordVal_congr fun l hl => by rw [Nat.min_eq_left hl.le]
    have hhi : ∑ k ∈ Finset.range (W - b), (x (min (b + k) b)).toNat * 2 ^ (b + k) =
        (x b).toNat * (2 ^ W - 2 ^ b) := by
      have hpow_sum : ∀ m, ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, pow_succ']
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
      calc ∑ k ∈ Finset.range (W - b), (x (min (b + k) b)).toNat * 2 ^ (b + k)
          = ∑ k ∈ Finset.range (W - b), ((x b).toNat * 2 ^ b) * 2 ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.min_eq_right (Nat.le_add_right b k), pow_add]
            ring
        _ = ((x b).toNat * 2 ^ b) * ∑ k ∈ Finset.range (W - b), 2 ^ k := (Finset.mul_sum ..).symm
        _ = (x b).toNat * (2 ^ b * (2 ^ (W - b) - 1)) := by rw [hpow_sum]; ring
        _ = (x b).toNat * (2 ^ W - 2 ^ b) := by
            congr 1
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show b + (W - b) = W by omega]
    rw [h1, hlo, hhi]
  have hval_b1 : wordVal x (b + 1) = wordVal x b + (x b).toNat * 2 ^ b := by
    rw [wordVal, Finset.sum_range_succ]; rfl
  have hpow_le : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  rw [signedVal_eq_wordVal]
  rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel, hsplit]
  cases hx : x b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, Nat.add_zero, hval_b1,
      hx, Int.cast_natCast]
  · simp only [↓reduceIte, Bool.toNat_true, one_mul, hval_b1, hx]
    have hpow2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ']; ring
    have heqZ : ((wordVal x b + (2 ^ W - 2 ^ b) : ℕ) : ℤ) =
        ((wordVal x b + 2 ^ b : ℕ) : ℤ) - (2 : ℤ) ^ (b + 1) + (2 : ℤ) ^ W := by
      have hsub : ((2 ^ W - 2 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ W - (2 : ℤ) ^ b := by
        rw [Nat.cast_sub hpow_le]; push_cast; rfl
      rw [Nat.cast_add, hsub, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℤ) ^ (b + 1) = 2 * (2 : ℤ) ^ b := by rw [pow_succ']
      linarith
    have h0 : ((2 : ZMod (2 ^ W)) ^ W) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ W)
    have hcast := congrArg (Int.cast (R := ZMod (2 ^ W))) heqZ
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
      h0, add_zero] using hcast

/-- Signed `W`-bit zero test: `signedVal f W = 0 ↔ ∀ l < W, f l = false` when `1 ≤ W`. -/
private theorem signedVal_eq_zero_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    signedVal f W = 0 ↔ ∀ l < W, f l = false := by
  have hlt : wordVal f W < 2 ^ W := wordVal_lt f W
  have hltZ : (wordVal f W : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hlt
  have hw0 : wordVal f W = 0 ↔ ∀ l < W, f l = false := by
    rw [wordVal, Finset.sum_eq_zero_iff]
    constructor
    · intro h l hl
      have := h l (Finset.mem_range.mpr hl)
      have hpow : 2 ^ l ≠ 0 := pow_ne_zero l two_ne_zero
      have hb : (f l).toNat = 0 := (Nat.mul_eq_zero.mp this).resolve_right hpow
      cases hf : f l <;> simp [hf] at hb ⊢
    · intro h l hl
      rw [h l (Finset.mem_range.mp hl), Bool.toNat_false, zero_mul]
  rw [signedVal_eq_wordVal]
  rw [ite_eq_right (by omega : W ≠ 0)]
  constructor
  · intro hs
    by_cases htop : f (W - 1) = true
    · rw [ite_eq_left htop] at hs
      omega
    · have htopf : f (W - 1) = false := Bool.eq_false_iff.mpr htop
      rw [ite_eq_right (by simp [htopf])] at hs
      exact hw0.mp (by omega)
  · intro hall
    have htop : f (W - 1) = false := hall (W - 1) (by omega)
    rw [ite_eq_right (by simp [htop]), hw0.mpr hall]
    rfl

/-- Signed `W`-bit parity test: `signedVal f W % 2 ≠ 0 ↔ f 0 = true` when `1 ≤ W`. -/
private theorem signedVal_mod_two_ne_zero_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    signedVal f W % 2 ≠ 0 ↔ f 0 = true := by
  have heven_pow : (2 : ℤ) ∣ (2 : ℤ) ^ W := dvd_pow_self 2 (by omega)
  have hword_mod : wordVal f W % 2 = (f 0).toNat := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
    rw [show 1 + m = m + 1 by omega, wordVal, Finset.sum_range_succ']
    have h2 : 2 ∣ ∑ k ∈ Finset.range m, (f (k + 1)).toNat * 2 ^ (k + 1) := by
      refine Finset.dvd_sum fun k _ => ?_
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    obtain ⟨q, hq⟩ := h2
    rw [hq, pow_zero, mul_one, Nat.mul_add_mod]
    cases f 0 <;> decide
  rw [signedVal_eq_wordVal]
  rw [ite_eq_right (by omega : W ≠ 0)]
  obtain ⟨q, hq⟩ := heven_pow
  split_ifs
  · rw [hq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
    have : (wordVal f W : ℤ) % 2 = ((wordVal f W % 2 : ℕ) : ℤ) := (Int.natCast_emod ..).symm
    rw [this, hword_mod]
    cases f 0 <;> decide
  · have : (wordVal f W : ℤ) % 2 = ((wordVal f W % 2 : ℕ) : ℤ) := (Int.natCast_emod ..).symm
    rw [this, hword_mod]
    cases f 0 <;> decide

/-- Signed `W`-bit nonnegativity test: `0 ≤ signedVal f W ↔ f (W - 1) = false` when `1 ≤ W`. -/
private theorem signedVal_nonneg_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    0 ≤ signedVal f W ↔ f (W - 1) = false := by
  have hlt : wordVal f W < 2 ^ W := wordVal_lt f W
  have hltZ : (wordVal f W : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hlt
  rw [signedVal_eq_wordVal]
  rw [ite_eq_right (by omega : W ≠ 0)]
  cases hf : f (W - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]; exact Nat.cast_nonneg _
  · simp only [↓reduceIte, Bool.true_eq_false, iff_false]; omega

/-! ### Matrix decoders and canonical Boolean / signed integer determinant languages -/

/-- Decode an `n × n` `{0, 1}` matrix over `ℤ` from a row-major bitstring `w` (defaulting
out-of-range bits to `false`). -/
@[expose] def decodeBoolMat (n : ℕ) (w : List Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if w.getD (i.val * n + j.val) false then 1 else 0

/-- Decode an `n × n` signed integer matrix with `(b + 1)`-bit two's-complement entries
(`[-2^b, 2^b - 1]`) from a row-major bitstring `w` of length `n * n * (b + 1)`. -/
@[expose] def decodeSignedMat (n b : ℕ) (w : List Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    signedVal (fun l => w.getD ((i.val * n + j.val) * (b + 1) + l) false) (b + 1)

/-- Dimension extractor for `n * n * (n + 1)`-bit integer matrices: returns the largest `n` with
`n * n * (n + 1) ≤ L`. -/
@[expose] def intMatDim (L : ℕ) : ℕ :=
  (List.range L).countP fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)

/-- **Boolean `{0, 1}` matrix singularity language** (`L = n * n` slices): accepts a length-`L`
bitstring iff `L = n * n` and the decoded `{0, 1}` integer matrix has determinant `0`. -/
@[expose] def boolMatDetZero : Language Bool :=
  {w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
    (decodeBoolMat (Nat.sqrt w.length) w).det = 0}

/-- **Boolean `{0, 1}` matrix determinant parity language** (`L = n * n` slices): accepts iff
`L = n * n` and `(decodeBoolMat n w).det` is odd. -/
@[expose] def boolMatDetOdd : Language Bool :=
  {w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
    (decodeBoolMat (Nat.sqrt w.length) w).det % 2 ≠ 0}

/-- **Fixed-width `b`-bit signed integer matrix singularity language** (`L = n * n * (b + 1)`
slices): accepts iff `L = n * n * (b + 1)` and `(decodeSignedMat n b w).det = 0`. -/
@[expose] def signedMatDetZero (b : ℕ) : Language Bool :=
  {w | let q := w.length / (b + 1)
       let n := Nat.sqrt q
       n * n * (b + 1) = w.length ∧ (decodeSignedMat n b w).det = 0}

/-- **Fixed-width `b`-bit signed integer matrix nonnegativity language** (`L = n * n * (b + 1)`
slices): accepts iff `L = n * n * (b + 1)` and `0 ≤ (decodeSignedMat n b w).det`. -/
@[expose] def signedMatDetNonneg (b : ℕ) : Language Bool :=
  {w | let q := w.length / (b + 1)
       let n := Nat.sqrt q
       n * n * (b + 1) = w.length ∧ 0 ≤ (decodeSignedMat n b w).det}

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix singularity language**
(`L = n * n * (n + 1)` slices): accepts iff `L = n * n * (n + 1)` and
`(decodeSignedMat n n w).det = 0`. -/
@[expose] def intMatDetZero : Language Bool :=
  {w | let n := intMatDim w.length
       n * n * (n + 1) = w.length ∧ (decodeSignedMat n n w).det = 0}

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix determinant sign language**
(`L = n * n * (n + 1)` slices): accepts iff `L = n * n * (n + 1)` and
`0 ≤ (decodeSignedMat n n w).det`. -/
@[expose] def intMatDetNonneg : Language Bool :=
  {w | let n := intMatDim w.length
       n * n * (n + 1) = w.length ∧ 0 ≤ (decodeSignedMat n n w).det}

end BoundsAndTwoComplement

/-! ### Part 3: Division-Free `O((log (n + W))²)`-Depth Berkowitz Circuit Compiler -/

section CircuitCompiler

/-- Boolean value carried by wire `w` in gate list `gs` on input `x`. -/
abbrev evalW {n : ℕ} (gs : List (Op × List ℕ)) (x : BitString n) (w : ℕ) : Bool :=
  (evalCode interpretation false (List.ofFn x) gs).getD w false

/-- Circuit depth of wire `w` in gate list `gs` with `n` input wires. -/
abbrev depthW (n : ℕ) (gs : List (Op × List ℕ)) (w : ℕ) : ℕ :=
  (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) gs).getD w 0

private theorem depth_gate_const {n i : ℕ} {gs : List (Op × List ℕ)} {b : Bool}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.const b, [])) :
    depthW n gs (n + i) = 1 :=
  IntMatPow.depth_gate_const hwf hg

private theorem depth_gate_not {n i a : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.not, [a])) :
    depthW n gs (n + i) = depthW n gs a + 1 :=
  IntMatPow.depth_gate_not hwf hg

private theorem depth_gate_or {n i a b : ℕ} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.or, [a, b])) :
    depthW n gs (n + i) = max (depthW n gs a) (depthW n gs b) + 1 :=
  IntMatPow.depth_gate_or hwf hg

private theorem eval_gate_const {n i : ℕ} {x : BitString n} {gs : List (Op × List ℕ)} {b : Bool}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.const b, [])) :
    evalW gs x (n + i) = b :=
  IntMatPow.eval_gate_const hwf hg

private theorem eval_gate_not {n i a : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.not, [a])) :
    evalW gs x (n + i) = !(evalW gs x a) :=
  IntMatPow.eval_gate_not hwf hg

private theorem eval_gate_or {n i a b : ℕ} {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs) (hg : gs[i]? = some (Op.or, [a, b])) :
    evalW gs x (n + i) = (evalW gs x a || evalW gs x b) :=
  IntMatPow.eval_gate_or hwf hg

private theorem depth_cla_le {n gBase zeroW W D : ℕ} {aW bW : ℕ → ℕ}
    {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hz : depthW n gs zeroW ≤ D)
    (ha : ∀ l < W, depthW n gs (aW l) ≤ D) (hb : ∀ l < W, depthW n gs (bW l) ≤ D) :
    ∀ l < W, depthW n gs (n + gBase + 2 * W + Nat.size W * (3 * W) + 9 * l + 7) ≤
      D + 2 * Nat.size W + 7 :=
  IntMatPow.depth_cla_le hwf hslice hz ha hb

private theorem eval_cla {n gBase zeroW W : ℕ} {aW bW : ℕ → ℕ}
    {x : BitString n} {gs : List (Op × List ℕ)}
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < claSize W,
      gs[gBase + idx]? = some (claGateCode zeroW (n + gBase) W aW bW idx))
    (hz : evalW gs x zeroW = false) :
    wordVal (fun l => evalW gs x (n + gBase + 2 * W + Nat.size W * (3 * W) + 9 * l + 7)) W =
      (wordVal (fun l => evalW gs x (aW l)) W + wordVal (fun l => evalW gs x (bW l)) W) %
        2 ^ W :=
  IntMatPow.eval_cla hwf hslice hz

private theorem depth_matEntry_le {n gBase zeroW V W D : ℕ} {aW bW : ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature n 0 gs)
    (hslice : ∀ idx < matEntrySize V W,
      gs[gBase + idx]? = some (matEntryGateCode zeroW (n + gBase) V W aW bW idx))
    (hz : depthW n gs zeroW ≤ D)
    (ha : ∀ k < V, ∀ l < W, depthW n gs (aW k l) ≤ D)
    (hb : ∀ k < V, ∀ l < W, depthW n gs (bW k l) ≤ D) :
    ∀ l < W, depthW n gs (sumOutWire (n + gBase + ppSize V W) (V * W) W l) ≤
      D + 12 * Nat.size (V * W) + 2 * Nat.size W + 8 :=
  IntMatPow.depth_matEntry_le hV hW hwf hslice hz ha hb

private theorem depth_matMul_slice_le {inLen gBase base V W D : ℕ} {aMat bMat : ℕ → ℕ → ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ idx < matMulSize V W,
      gs[gBase + base + idx]? = some (matMulGateCode (inLen + gBase) base V W aMat bMat idx))
    (hz : depthW inLen gs (zeroWire (inLen + gBase)) ≤ D)
    (ha : ∀ u < V, ∀ v < V, ∀ l < W, depthW inLen gs (aMat u v l) ≤ D)
    (hb : ∀ u < V, ∀ v < V, ∀ l < W, depthW inLen gs (bMat u v l) ≤ D) :
    ∀ u < V, ∀ v < V, ∀ l < W,
      depthW inLen gs (matEntryOutWire (inLen + gBase) V W base u v l) ≤
        D + 12 * Nat.size (V * W) + 2 * Nat.size W + 8 := by
  intro u hu v hv l hl
  have hme := depth_matEntry_le (gBase := matEntryOffset V W (gBase + base) u v)
    (zeroW := zeroWire (inLen + gBase)) hV hW hwf
    (fun idx hidx => by
      have hpair : u * V + v < V * V := by nlinarith
      have htot : (u * V + v) * matEntrySize V W + idx < matMulSize V W := by
        dsimp only [matMulSize]
        have := Nat.mul_le_mul_right (matEntrySize V W) (Nat.succ_le_of_lt hpair)
        nlinarith
      have hget := hslice _ htot
      rw [show gBase + base + ((u * V + v) * matEntrySize V W + idx) =
          matEntryOffset V W (gBase + base) u v + idx by dsimp only [matEntryOffset]; omega] at hget
      rw [hget]
      congr 1
      dsimp only [matMulGateCode, matEntryOffset]
      rw [Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx, Nat.mul_add_div_of_lt _ hv,
        Nat.mul_add_mod_of_lt hv, show inLen + gBase + base = inLen + (gBase + base) by omega,
        Nat.add_assoc])
    hz (ha u hu) (fun k hk l' hl' => hb k hk v hv l' hl') l hl
  dsimp only [matEntryOutWire, matEntryOffset] at hme ⊢
  rwa [show inLen + gBase + (base + (u * V + v) * matEntrySize V W) =
      inLen + (gBase + base + (u * V + v) * matEntrySize V W) by omega]

private def claOutWire (claW W l : ℕ) : ℕ :=
  claW + 2 * W + Nat.size W * (3 * W) + 9 * l + 7

private theorem claOutWire_lt {claW W l : ℕ} (hl : l < W) :
    claOutWire claW W l < claW + claSize W := by
  dsimp only [claOutWire, claSize]; omega

private theorem sumOutWire_lt {baseW N W l : ℕ} (hl : l < W) :
    sumOutWire baseW N W l < baseW + sumBlockSize N W := by
  dsimp only [sumOutWire, sumBlockSize, claSize]; omega

private theorem matEntrySize_le {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) :
    matEntrySize V W ≤ 51 * V * W ^ 2 := by
  have hsb := sumBlockSize_VW_le hV hW
  dsimp only [matEntrySize, ppSize]
  have : V * W * W = V * W ^ 2 := by ring
  linarith

/-! #### 3.1 Negation (`-x mod 2^W`) and `OR`-tree gadgets -/

private def negWordSize (W : ℕ) : ℕ := W + claSize W

private def negWordOutWire (baseW W l : ℕ) : ℕ := claOutWire (baseW + W) W l

private def negWordGateCode (zeroW oneW baseW W : ℕ) (aW : ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  if idx < W then (Op.not, [aW idx])
  else
    claGateCode zeroW (baseW + W) W (fun l => baseW + l)
      (fun l => if l = 0 then oneW else zeroW) (idx - W)

private theorem negWordOutWire_lt {baseW W l : ℕ} (hl : l < W) :
    negWordOutWire baseW W l < baseW + negWordSize W := by
  have := claOutWire_lt (claW := baseW + W) hl
  dsimp only [negWordOutWire, negWordSize]; omega

private theorem negWordGateCode_wf {zeroW oneW baseW W idx : ℕ} {aW : ℕ → ℕ} (hW : 1 ≤ W)
    (hz : zeroW < baseW) (ho : oneW < baseW) (ha : ∀ l < W, aW l < baseW)
    (hidx : idx < negWordSize W) :
    (negWordGateCode zeroW oneW baseW W aW idx).2.length =
        signature.Arity (negWordGateCode zeroW oneW baseW W aW idx).1 ∧
      ∀ w ∈ (negWordGateCode zeroW oneW baseW W aW idx).2, w < baseW + idx := by
  dsimp only [negWordGateCode]
  by_cases h1 : idx < W
  · rw [ite_eq_left h1]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    exact hw ▸ (ha idx h1).trans_le (Nat.le_add_right _ _)
  · rw [ite_eq_right h1]
    have hrem : idx - W < claSize W := by dsimp only [negWordSize] at *; omega
    obtain ⟨hlen, hlt⟩ := claGateCode_wf (zeroW := zeroW) (claW := baseW + W) (W := W)
      (aW := fun l => baseW + l) (bW := fun l => if l = 0 then oneW else zeroW)
      hW (by omega) (fun l hl => by omega) (fun l _ => by split_ifs <;> omega) hrem
    exact ⟨hlen, fun w hw => by have := hlt w hw; omega⟩

private theorem depth_negWord_le {inLen gBase zeroW oneW W D : ℕ} {aW : ℕ → ℕ}
    {gs : List (Op × List ℕ)} (_hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ idx < negWordSize W,
      gs[gBase + idx]? = some (negWordGateCode zeroW oneW (inLen + gBase) W aW idx))
    (hz : depthW inLen gs zeroW ≤ D) (ho : depthW inLen gs oneW ≤ D)
    (ha : ∀ l < W, depthW inLen gs (aW l) ≤ D) :
    ∀ l < W, depthW inLen gs (negWordOutWire (inLen + gBase) W l) ≤
      D + 2 * Nat.size W + 8 := by
  have hnot : ∀ l < W, depthW inLen gs (inLen + gBase + l) ≤ D + 1 := by
    intro l hl
    have hget := hslice l (by dsimp only [negWordSize]; omega)
    dsimp only [negWordGateCode] at hget
    rw [ite_eq_left hl] at hget
    have hd := depth_gate_not hwf hget
    have h1 := ha l hl
    rw [show inLen + gBase + l = inLen + (gBase + l) by omega]
    omega
  have hcla := depth_cla_le (gBase := gBase + W) (zeroW := zeroW) (W := W)
    (aW := fun l => inLen + gBase + l) (bW := fun l => if l = 0 then oneW else zeroW)
    (D := D + 1) hwf (fun idx hidx => by
      have hget := hslice (W + idx) (by dsimp only [negWordSize]; omega)
      rw [show gBase + (W + idx) = gBase + W + idx by omega] at hget
      rw [hget]; congr 1
      dsimp only [negWordGateCode]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left,
        show inLen + (gBase + W) = inLen + gBase + W by omega])
    (by omega) hnot (fun l _ => by split_ifs <;> omega)
  intro l hl
  have h := hcla l hl
  dsimp only [negWordOutWire, claOutWire]
  rw [show inLen + gBase + W = inLen + (gBase + W) by omega]
  omega

private theorem eval_negWord_zmod {inLen gBase zeroW oneW W : ℕ} {aW : ℕ → ℕ}
    {x : BitString inLen} {gs : List (Op × List ℕ)} (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ idx < negWordSize W,
      gs[gBase + idx]? = some (negWordGateCode zeroW oneW (inLen + gBase) W aW idx))
    (hz : evalW gs x zeroW = false) (ho : evalW gs x oneW = true) :
    (wordVal (fun l => evalW gs x (negWordOutWire (inLen + gBase) W l)) W : ZMod (2 ^ W)) =
      -(wordVal (fun l => evalW gs x (aW l)) W : ZMod (2 ^ W)) := by
  have hnot : ∀ l < W, evalW gs x (inLen + gBase + l) = !(evalW gs x (aW l)) := by
    intro l hl
    have hget := hslice l (by dsimp only [negWordSize]; omega)
    dsimp only [negWordGateCode] at hget
    rw [ite_eq_left hl] at hget
    rw [show inLen + gBase + l = inLen + (gBase + l) by omega]
    exact eval_gate_not hwf hget
  have hcla := eval_cla (gBase := gBase + W) (zeroW := zeroW) (W := W)
    (aW := fun l => inLen + gBase + l) (bW := fun l => if l = 0 then oneW else zeroW)
    (x := x) hwf (fun idx hidx => by
      have hget := hslice (W + idx) (by dsimp only [negWordSize]; omega)
      rw [show gBase + (W + idx) = gBase + W + idx by omega] at hget
      rw [hget]; congr 1
      dsimp only [negWordGateCode]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left,
        show inLen + (gBase + W) = inLen + gBase + W by omega]) hz
  have h1 : wordVal (fun l => evalW gs x (if l = 0 then oneW else zeroW)) W = 1 := by
    refine (wordVal_congr fun l _ => ?_).trans (wordVal_one_at_zero hW)
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte, decide_true]; exact ho
    · simp only [hl, ↓reduceIte, decide_false]; exact hz
  have hnot_val : wordVal (fun l => evalW gs x (inLen + gBase + l)) W =
      wordVal (fun l => !(evalW gs x (aW l))) W := wordVal_congr hnot
  have hout_eq : (fun l => evalW gs x (negWordOutWire (inLen + gBase) W l)) =
      fun l => evalW gs x
        (inLen + (gBase + W) + 2 * W + Nat.size W * (3 * W) + 9 * l + 7) := by
    funext l; dsimp only [negWordOutWire, claOutWire]; congr 1; omega
  rw [hout_eq, hcla, h1, hnot_val, ZMod.natCast_mod]
  exact wordVal_not_add_one_zmod (fun l => evalW gs x (aW l)) W

/-- Gate count of a balanced binary OR-tree over `W` inputs. -/
@[expose] def orTreeSize (W : ℕ) : ℕ := 2 * leafCount W - 1

/-- Output wire of a balanced binary OR-tree of width `W` placed at wire base `baseW`. -/
@[expose] def orTreeOutWire (baseW W : ℕ) : ℕ := baseW + (2 * leafCount W - 2)

/-- Closed-form gate emitter at local index `idx` for a balanced binary OR-tree over
`aW 0 .. aW (W - 1)`. -/
def orTreeGateCode (baseW W : ℕ) (aW : ℕ → ℕ) (idx : ℕ) : Op × List ℕ :=
  let P := leafCount W
  if idx < P then
    if idx < W then (Op.or, [aW idx, aW idx]) else (Op.const false, [])
  else
    let m := idx - P
    (Op.or, [baseW + 2 * m, baseW + 2 * m + 1])

/-- Well-formedness of `orTreeGateCode`. -/
theorem orTreeGateCode_wf {baseW W idx : ℕ} {aW : ℕ → ℕ} (_hW : 1 ≤ W)
    (ha : ∀ l < W, aW l < baseW) (hidx : idx < orTreeSize W) :
    (orTreeGateCode baseW W aW idx).2.length = signature.Arity (orTreeGateCode baseW W aW idx).1 ∧
      ∀ w ∈ (orTreeGateCode baseW W aW idx).2, w < baseW + idx := by
  dsimp only [orTreeGateCode, orTreeSize] at *
  by_cases h1 : idx < leafCount W
  · rw [ite_eq_left h1]
    by_cases h2 : idx < W
    · rw [ite_eq_left h2]
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact (ha idx h2).trans_le (Nat.le_add_right _ _)
    · rw [ite_eq_right h2]
      exact ⟨rfl, fun _ h => by cases h⟩
  · rw [ite_eq_right h1]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega

private theorem revHeap_zero {n q : ℕ} (hq : q < 2 ^ (Nat.size n - 0)) :
    2 * leafCount n - 2 ^ (Nat.size n - 0 + 1) + q = q ∧ q < leafCount n := by
  have hP : leafCount n = 2 ^ Nat.size n := rfl
  refine ⟨by rw [Nat.sub_zero, pow_succ', ← hP]; omega, by simpa only [Nat.sub_zero, ← hP] using hq⟩

private theorem revHeap_step {n lvl q : ℕ} (hn : 1 ≤ n) (hlvl : lvl + 1 ≤ Nat.size n)
    (hq : q < 2 ^ (Nat.size n - (lvl + 1))) :
    ¬ 2 * leafCount n - 2 ^ (Nat.size n - (lvl + 1) + 1) + q < leafCount n ∧
      2 * leafCount n - 2 ^ (Nat.size n - (lvl + 1) + 1) + q - leafCount n < leafCount n - 1 ∧
      2 * (2 * leafCount n - 2 ^ (Nat.size n - (lvl + 1) + 1) + q - leafCount n) =
        2 * leafCount n - 2 ^ (Nat.size n - lvl + 1) + 2 * q ∧
      2 * (2 * leafCount n - 2 ^ (Nat.size n - (lvl + 1) + 1) + q - leafCount n) + 1 =
        2 * leafCount n - 2 ^ (Nat.size n - lvl + 1) + (2 * q + 1) ∧
      2 * q < 2 ^ (Nat.size n - lvl) ∧ 2 * q + 1 < 2 ^ (Nat.size n - lvl) := by
  have hP : leafCount n = 2 ^ Nat.size n := rfl
  have hP2 : 2 ≤ leafCount n := two_le_leafCount hn
  have hstep : Nat.size n - lvl = Nat.size n - (lvl + 1) + 1 := by omega
  have hpow_ge : 2 ^ (Nat.size n - (lvl + 1) + 1) ≤ leafCount n := by
    rw [hP]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hp0 : 2 ^ (Nat.size n - (lvl + 1) + 1) = 2 * 2 ^ (Nat.size n - (lvl + 1)) := by
    rw [pow_succ']
  have hp1 : 2 ^ (Nat.size n - lvl + 1) = 2 * 2 ^ (Nat.size n - (lvl + 1) + 1) := by
    rw [hstep, pow_succ']
  have hq' : 2 * q + 1 < 2 ^ (Nat.size n - lvl) := by rw [hstep, pow_succ']; omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, hq'⟩

private theorem revHeap_top {n : ℕ} (hn : 1 ≤ n) :
    ¬ 2 * leafCount n - 2 < leafCount n ∧ 2 * leafCount n - 2 - leafCount n = leafCount n - 2 := by
  have := two_le_leafCount hn
  omega

private theorem getElem?_orTree_leaf {inLen gBase W q : ℕ} {aW : ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hW : 1 ≤ W)
    (hslice : ∀ idx < orTreeSize W,
      gs[gBase + idx]? = some (orTreeGateCode (inLen + gBase) W aW idx))
    (hq : q < leafCount W) :
    gs[gBase + q]? = some (if q < W then (Op.or, [aW q, aW q]) else (Op.const false, [])) := by
  have hP2 := two_le_leafCount hW
  have hget := hslice q (by dsimp only [orTreeSize]; omega)
  dsimp only [orTreeGateCode] at hget
  rwa [ite_eq_left hq] at hget

private theorem getElem?_orTree_internal {inLen gBase W lvl q : ℕ} {aW : ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hW : 1 ≤ W)
    (hslice : ∀ idx < orTreeSize W,
      gs[gBase + idx]? = some (orTreeGateCode (inLen + gBase) W aW idx))
    (hlvl : lvl + 1 ≤ Nat.size W) (hq : q < 2 ^ (Nat.size W - (lvl + 1))) :
    gs[gBase + (2 * leafCount W - 2 ^ (Nat.size W - (lvl + 1) + 1) + q)]? =
      some (Op.or,
        [inLen + gBase + (2 * leafCount W - 2 ^ (Nat.size W - lvl + 1) + 2 * q),
         inLen + gBase + (2 * leafCount W - 2 ^ (Nat.size W - lvl + 1) + (2 * q + 1))]) := by
  have hP2 : 2 ≤ leafCount W := two_le_leafCount hW
  obtain ⟨hgeP, hm_lt, hchild, _, _, _⟩ := revHeap_step hW hlvl hq
  have hget := hslice (2 * leafCount W - 2 ^ (Nat.size W - (lvl + 1) + 1) + q)
    (by dsimp only [orTreeSize]; omega)
  dsimp only [orTreeGateCode] at hget
  rw [ite_eq_right hgeP, hchild] at hget
  simpa only [Nat.add_assoc] using hget

private theorem exists_lt_two_pow_succ_iff {lvl q : ℕ} {P : ℕ → Prop} :
    (∃ t < 2 ^ (lvl + 1), P (q * 2 ^ (lvl + 1) + t)) ↔
      (∃ t < 2 ^ lvl, P (2 * q * 2 ^ lvl + t)) ∨
      (∃ t < 2 ^ lvl, P ((2 * q + 1) * 2 ^ lvl + t)) := by
  have hL (t : ℕ) : q * 2 ^ (lvl + 1) + t = 2 * q * 2 ^ lvl + t := by rw [pow_succ']; ring
  have hR (t : ℕ) : q * 2 ^ (lvl + 1) + (2 ^ lvl + t) = (2 * q + 1) * 2 ^ lvl + t := by
    rw [pow_succ']; ring
  constructor
  · rintro ⟨t, ht, hP⟩
    by_cases htl : t < 2 ^ lvl
    · exact Or.inl ⟨t, htl, by rwa [← hL]⟩
    · refine Or.inr ⟨t - 2 ^ lvl, by rw [pow_succ'] at ht; omega, ?_⟩
      rw [← hR, show 2 ^ lvl + (t - 2 ^ lvl) = t by omega]; exact hP
  · rintro (⟨t, ht, hP⟩ | ⟨t, ht, hP⟩)
    · exact ⟨t, ht.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _)), by rwa [hL]⟩
    · exact ⟨2 ^ lvl + t, by rw [pow_succ']; omega, by rwa [hR]⟩

/-- Logarithmic depth bound for a balanced binary OR-tree slice. -/
theorem depth_orTree_le {inLen gBase W D : ℕ} {aW : ℕ → ℕ}
    {gs : List (Op × List ℕ)} (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ idx < orTreeSize W,
      gs[gBase + idx]? = some (orTreeGateCode (inLen + gBase) W aW idx))
    (ha : ∀ l < W, depthW inLen gs (aW l) ≤ D) :
    depthW inLen gs (orTreeOutWire (inLen + gBase) W) ≤ D + Nat.size W + 1 := by
  set r := Nat.size W
  set P := leafCount W
  have hlevel : ∀ lvl ≤ r, ∀ q < 2 ^ (r - lvl),
      depthW inLen gs (inLen + gBase + (2 * P - 2 ^ (r - lvl + 1) + q)) ≤ D + lvl + 1 := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      obtain ⟨hidx, hqP⟩ := revHeap_zero hq
      have hget := getElem?_orTree_leaf hW hslice hqP
      rw [hidx, Nat.add_assoc]
      by_cases hqW : q < W
      · rw [ite_eq_left hqW] at hget
        have hd := depth_gate_or hwf hget
        have h1 := ha q hqW
        omega
      · rw [ite_eq_right hqW] at hget
        have hd := depth_gate_const hwf hget
        omega
    | succ lvl ih =>
      intro q hq
      obtain ⟨_, _, _, _, hq0, hq1⟩ := revHeap_step hW hlvl hq
      have hd := depth_gate_or hwf (getElem?_orTree_internal hW hslice hlvl hq)
      have h1 := ih (by omega) (2 * q) hq0
      have h2 := ih (by omega) (2 * q + 1) hq1
      dsimp only [P, r] at h1 h2 ⊢
      rw [Nat.add_assoc, hd]
      omega
  have htop := hlevel r le_rfl 0 (by simp)
  simpa only [Nat.sub_self, zero_add, pow_one, Nat.add_zero, orTreeOutWire] using htop

/-- Exact evaluation of a balanced binary OR-tree slice. -/
theorem eval_orTree_iff {inLen gBase W : ℕ} {aW : ℕ → ℕ}
    {x : BitString inLen} {gs : List (Op × List ℕ)} (hW : 1 ≤ W)
    (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ idx < orTreeSize W,
      gs[gBase + idx]? = some (orTreeGateCode (inLen + gBase) W aW idx)) :
    evalW gs x (orTreeOutWire (inLen + gBase) W) = true ↔
      ∃ l < W, evalW gs x (aW l) = true := by
  set r := Nat.size W
  set P := leafCount W
  have hlevel : ∀ lvl ≤ r, ∀ q < 2 ^ (r - lvl),
      evalW gs x (inLen + gBase + (2 * P - 2 ^ (r - lvl + 1) + q)) = true ↔
        ∃ t < 2 ^ lvl, q * 2 ^ lvl + t < W ∧ evalW gs x (aW (q * 2 ^ lvl + t)) = true := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      obtain ⟨hidx, hqP⟩ := revHeap_zero hq
      have hget := getElem?_orTree_leaf hW hslice hqP
      rw [hidx, Nat.add_assoc]
      simp only [pow_zero, Nat.lt_one_iff, mul_one, exists_eq_left, Nat.add_zero]
      by_cases hqW : q < W
      · rw [ite_eq_left hqW] at hget
        rw [eval_gate_or hwf hget, Bool.or_self]
        exact ⟨fun h => ⟨hqW, h⟩, fun h => h.2⟩
      · rw [ite_eq_right hqW] at hget
        rw [eval_gate_const hwf hget]
        simp [hqW]
    | succ lvl ih =>
      intro q hq
      obtain ⟨_, _, _, _, hq0, hq1⟩ := revHeap_step hW hlvl hq
      have hget := getElem?_orTree_internal hW hslice hlvl hq
      rw [Nat.add_assoc, eval_gate_or hwf hget, Bool.or_eq_true,
        ih (by omega) (2 * q) hq0, ih (by omega) (2 * q + 1) hq1]
      exact (exists_lt_two_pow_succ_iff (P := fun k => k < W ∧ evalW gs x (aW k) = true)).symm
  have htop := hlevel r le_rfl 0 (by simp)
  simp only [Nat.sub_self, zero_add, pow_one, Nat.add_zero, zero_mul] at htop
  rw [orTreeOutWire, htop]
  exact ⟨fun ⟨t, _, hlt, he⟩ => ⟨t, hlt, he⟩,
    fun ⟨l, hl, he⟩ => ⟨l, hl.trans (Nat.lt_size_self W), hl, he⟩⟩

/-! #### 3.2 Closed-form layout geometry for the Berkowitz circuit -/

/-- Local offset of the base-matrix region inside a Berkowitz block (`2`, after `false`/`true`). -/
@[expose] def baseOff : ℕ := 2
private def negAOff (n W : ℕ) : ℕ := baseOff + n * n * W
private def sqOff (n W : ℕ) : ℕ := negAOff n W + n * n * negWordSize W
private def sqBlockOff (n W k s : ℕ) : ℕ := sqOff n W + (k * Nat.size n + s) * matMulSize n W
private def vecStepSize (n W : ℕ) : ℕ := n * matEntrySize n W
private def vecOff (n W : ℕ) : ℕ := sqOff n W + n * Nat.size n * matMulSize n W
private def vecBlockOff (n W k m s : ℕ) : ℕ :=
  vecOff n W + ((k * n + m) * Nat.size n + s) * vecStepSize n W
private def coeffOff (n W : ℕ) : ℕ := vecOff n W + n * n * Nat.size n * vecStepSize n W
private def coeffBlockOff (n W k m : ℕ) : ℕ := coeffOff n W + (k * n + m) * matEntrySize n W
private def treeOff (n W : ℕ) : ℕ := coeffOff n W + n * n * matEntrySize n W
private def treeNodeOff (n W m : ℕ) : ℕ := treeOff n W + m * matMulSize (n + 1) W
private def signOff (n W : ℕ) : ℕ := treeOff n W + (leafCount n - 1) * matMulSize (n + 1) W
private def postOff (n W : ℕ) : ℕ := signOff n W + negWordSize W
/-- Total gate count of a Berkowitz determinant block for `n × n` matrices and `W`-bit words. -/
def berkTotalGates (n W : ℕ) : ℕ := postOff n W + orTreeSize W + 2

private def matAWire (inLen n W u v l : ℕ) : ℕ := inLen + baseOff + (u * n + v) * W + l

private def negAWire (inLen n W u v l : ℕ) : ℕ :=
  negWordOutWire (inLen + negAOff n W + (u * n + v) * negWordSize W) W l

private def subMatWire (inLen n W k u v l : ℕ) : ℕ :=
  if k < u ∧ k < v then matAWire inLen n W u v l else zeroWire inLen

private def sqWire (inLen n W k s u v l : ℕ) : ℕ :=
  if s = 0 then subMatWire inLen n W k u v l
  else matEntryOutWire inLen n W (sqBlockOff n W k (s - 1)) u v l

private def row0Wire (inLen n W k j l : ℕ) : ℕ :=
  if k < j then matAWire inLen n W k j l else zeroWire inLen

private def vecWire (inLen n W k m s j l : ℕ) : ℕ :=
  if s = 0 then row0Wire inLen n W k j l
  else
    sumOutWire
      (inLen + vecBlockOff n W k m (s - 1) + j * matEntrySize n W + ppSize n W) (n * W) W l

private def coeffWire (inLen n W k m l : ℕ) : ℕ :=
  sumOutWire (inLen + coeffBlockOff n W k m + ppSize n W) (n * W) W l

private def berkMatWire (inLen n W k u v l : ℕ) : ℕ :=
  if v ≤ u ∧ u ≤ n - k ∧ v < n - k then
    if u - v = 0 then idWire inLen 0 0 l
    else if u - v = 1 then negAWire inLen n W k k l
    else coeffWire inLen n W k (u - v - 2) l
  else zeroWire inLen

private def treeChildWire (inLen n W c u v l : ℕ) : ℕ :=
  if c < leafCount n then
    if c < n then berkMatWire inLen n W c u v l else idWire inLen u v l
  else
    matEntryOutWire inLen (n + 1) W (treeNodeOff n W (c - leafCount n)) u v l

private def treeRootWire (inLen n W u v l : ℕ) : ℕ :=
  matEntryOutWire inLen (n + 1) W (treeNodeOff n W (leafCount n - 2)) u v l

/-- Output wire carrying bit `l` of `A.det (mod 2 ^ W)` in a Berkowitz block at base `inLen`. -/
def detOutWire (inLen n W l : ℕ) : ℕ :=
  if n % 2 = 0 then treeRootWire inLen n W n 0 l
  else negWordOutWire (inLen + signOff n W) W l

/-- Output wire testing whether `A.det ≡ 0 (mod 2 ^ W)` in a Berkowitz block at base `inLen`. -/
def detZeroOutWire (inLen n W : ℕ) : ℕ := inLen + postOff n W + orTreeSize W
private def detOddOutWire (inLen n W : ℕ) : ℕ := detOutWire inLen n W 0
/-- Output wire testing whether the sign bit (MSB) of `A.det` is `false` in a Berkowitz block. -/
def detNonnegOutWire (inLen n W : ℕ) : ℕ := inLen + postOff n W + orTreeSize W + 1

/-- Closed-form gate emitter at zero-based gate index `i` for the Berkowitz circuit on `inLen`
input wires, `n × n` matrices, and `W`-bit two's-complement arithmetic. -/
def berkGateCode (inLen n W : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) (i : ℕ) :
    Op × List ℕ :=
  if i = 0 then (Op.const false, [])
  else if i = 1 then (Op.const true, [])
  else if i < negAOff n W then
    let rem := i - baseOff
    let pair := rem / W
    let l := rem % W
    baseBitGate (pair / n) (pair % n) l
  else if i < sqOff n W then
    let rem := i - negAOff n W
    let pair := rem / negWordSize W
    let off := rem % negWordSize W
    negWordGateCode (zeroWire inLen) (oneWire inLen)
      (inLen + negAOff n W + pair * negWordSize W) W
      (matAWire inLen n W (pair / n) (pair % n)) off
  else if i < vecOff n W then
    let rem := i - sqOff n W
    let blk := rem / matMulSize n W
    let off := rem % matMulSize n W
    let k := blk / Nat.size n
    let s := blk % Nat.size n
    matMulGateCode inLen (sqBlockOff n W k s) n W
      (sqWire inLen n W k s) (sqWire inLen n W k s) off
  else if i < coeffOff n W then
    let rem := i - vecOff n W
    let blk := rem / vecStepSize n W
    let inBlk := rem % vecStepSize n W
    let km := blk / Nat.size n
    let s := blk % Nat.size n
    let k := km / n
    let m := km % n
    let j := inBlk / matEntrySize n W
    let off := inBlk % matEntrySize n W
    matEntryGateCode (zeroWire inLen)
      (inLen + vecBlockOff n W k m s + j * matEntrySize n W) n W
      (vecWire inLen n W k m s)
      (fun p l => if bitAt m s then sqWire inLen n W k s p j l else idWire inLen p j l) off
  else if i < treeOff n W then
    let rem := i - coeffOff n W
    let km := rem / matEntrySize n W
    let off := rem % matEntrySize n W
    let k := km / n
    let m := km % n
    matEntryGateCode (zeroWire inLen) (inLen + coeffBlockOff n W k m) n W
      (vecWire inLen n W k m (Nat.size n))
      (fun j l => if k < j then negAWire inLen n W j k l else zeroWire inLen) off
  else if i < signOff n W then
    let rem := i - treeOff n W
    let m := rem / matMulSize (n + 1) W
    let off := rem % matMulSize (n + 1) W
    matMulGateCode inLen (treeNodeOff n W m) (n + 1) W
      (treeChildWire inLen n W (2 * m)) (treeChildWire inLen n W (2 * m + 1)) off
  else if i < postOff n W then
    negWordGateCode (zeroWire inLen) (oneWire inLen) (inLen + signOff n W) W
      (treeRootWire inLen n W n 0) (i - signOff n W)
  else if i < postOff n W + orTreeSize W then
    orTreeGateCode (inLen + postOff n W) W (detOutWire inLen n W) (i - postOff n W)
  else if i = postOff n W + orTreeSize W then
    (Op.not, [orTreeOutWire (inLen + postOff n W) W])
  else
    (Op.not, [detOutWire inLen n W (W - 1)])

/-- Gate list of a complete Berkowitz determinant block at wire base `inLen`. -/
@[expose] def berkGates (inLen n W : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) :
    List (Op × List ℕ) :=
  (List.range (berkTotalGates n W)).map (berkGateCode inLen n W baseBitGate)

/-- Length of `berkGates`. -/
theorem length_berkGates (inLen n W : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) :
    (berkGates inLen n W baseBitGate).length = berkTotalGates n W := by
  simp only [berkGates, List.length_map, List.length_range]

/-- Well-formedness predicate for the base-matrix gate specification `baseBitGate` feeding a
Berkowitz block at wire base `inLen`. -/
@[expose] def BerkBaseWf (inLen n W : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) : Prop :=
  ∀ u < n, ∀ v < n, ∀ l < W,
    (baseBitGate u v l).2.length = signature.Arity (baseBitGate u v l).1 ∧
      ∀ w ∈ (baseBitGate u v l).2, w < inLen

/-! #### 3.3 Wire-bound and well-formedness lemmas -/

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ha); nlinarith

private theorem berkOff_mono (n W : ℕ) :
    2 = baseOff ∧ baseOff ≤ negAOff n W ∧ negAOff n W ≤ sqOff n W ∧ sqOff n W ≤ vecOff n W ∧
    vecOff n W ≤ coeffOff n W ∧ coeffOff n W ≤ treeOff n W ∧ treeOff n W ≤ signOff n W ∧
    signOff n W ≤ postOff n W ∧ postOff n W + orTreeSize W + 2 = berkTotalGates n W := by
  dsimp only [berkTotalGates, postOff, signOff, treeOff, coeffOff, vecOff, sqOff, negAOff, baseOff]
  omega

private theorem matAWire_lt {inLen n W u v l : ℕ} (hu : u < n) (hv : v < n) (hl : l < W) :
    matAWire inLen n W u v l < inLen + negAOff n W := by
  have := mul_add_lt_mul (mul_add_lt_mul hu hv) hl
  dsimp only [matAWire, negAOff]; omega

private theorem negAWire_lt {inLen n W u v l : ℕ} (hu : u < n) (hv : v < n) (hl : l < W) :
    negAWire inLen n W u v l < inLen + sqOff n W := by
  have h1 := Nat.mul_le_mul_right (negWordSize W) (Nat.succ_le_of_lt (mul_add_lt_mul hu hv))
  have h3 := negWordOutWire_lt (baseW := inLen + negAOff n W + (u * n + v) * negWordSize W) hl
  dsimp only [negAWire, sqOff]; nlinarith

private theorem sqWire_lt {inLen n W k s u v l : ℕ} (_hk : k < n) (_hs : s ≤ Nat.size n)
    (hu : u < n) (hv : v < n) (hl : l < W) :
    sqWire inLen n W k s u v l < inLen + sqBlockOff n W k s := by
  cases s with
  | zero =>
    have := berkOff_mono n W
    simp only [sqWire, subMatWire, ↓reduceIte]
    split_ifs
    · have h := matAWire_lt (inLen := inLen) hu hv hl
      dsimp only [sqBlockOff]; omega
    · dsimp only [zeroWire, sqBlockOff]; omega
  | succ s =>
    simp only [sqWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have h := matEntryOutWire_lt (n := inLen) (base := sqBlockOff n W k s) hu hv hl
    have hstep : sqBlockOff n W k (s + 1) = sqBlockOff n W k s + matMulSize n W := by
      dsimp only [sqBlockOff]; rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
    omega

private theorem sqWire_lt_vecOff {inLen n W k s u v l : ℕ} (hk : k < n) (hs : s < Nat.size n)
    (hu : u < n) (hv : v < n) (hl : l < W) :
    sqWire inLen n W k s u v l < inLen + vecOff n W := by
  have h := sqWire_lt (inLen := inLen) hk hs.le hu hv hl
  have hmul := Nat.mul_le_mul_right (matMulSize n W) (mul_add_lt_mul hk hs).le
  dsimp only [sqBlockOff, vecOff] at h ⊢; omega

private theorem vecWire_lt {inLen n W k m s j l : ℕ} (hk : k < n) (_hm : m < n)
    (_hs : s ≤ Nat.size n) (hj : j < n) (hl : l < W) :
    vecWire inLen n W k m s j l < inLen + vecBlockOff n W k m s := by
  cases s with
  | zero =>
    have := berkOff_mono n W
    simp only [vecWire, row0Wire, ↓reduceIte]
    split_ifs
    · have h := matAWire_lt (inLen := inLen) hk hj hl
      dsimp only [vecBlockOff]; omega
    · dsimp only [zeroWire, vecBlockOff]; omega
  | succ s =>
    simp only [vecWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have h1 := sumOutWire_lt
      (baseW := inLen + vecBlockOff n W k m s + j * matEntrySize n W + ppSize n W)
      (N := n * W) hl
    have h2 := Nat.mul_le_mul_right (matEntrySize n W) (Nat.succ_le_of_lt hj)
    have hme : matEntrySize n W = ppSize n W + sumBlockSize (n * W) W := rfl
    have hstep : vecBlockOff n W k m (s + 1) = vecBlockOff n W k m s + vecStepSize n W := by
      dsimp only [vecBlockOff]; rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
    dsimp only [vecStepSize] at hstep; nlinarith

private theorem vecWire_lt_coeffOff {inLen n W k m j l : ℕ} (hk : k < n) (hm : m < n)
    (hj : j < n) (hl : l < W) :
    vecWire inLen n W k m (Nat.size n) j l < inLen + coeffOff n W := by
  have h := vecWire_lt (inLen := inLen) hk hm le_rfl hj hl
  have hkm : (k * n + m) * Nat.size n + Nat.size n ≤ n * n * Nat.size n := by
    have := Nat.mul_le_mul_right (Nat.size n) (Nat.succ_le_of_lt (mul_add_lt_mul hk hm)); nlinarith
  have hmul := Nat.mul_le_mul_right (vecStepSize n W) hkm
  dsimp only [vecBlockOff, coeffOff] at h ⊢; omega

private theorem coeffWire_lt_treeOff {inLen n W k m l : ℕ} (hk : k < n) (hm : m < n) (hl : l < W) :
    coeffWire inLen n W k m l < inLen + treeOff n W := by
  have h1 := sumOutWire_lt (baseW := inLen + coeffBlockOff n W k m + ppSize n W) (N := n * W) hl
  have hmul := Nat.mul_le_mul_right (matEntrySize n W) (Nat.succ_le_of_lt (mul_add_lt_mul hk hm))
  have hme : matEntrySize n W = ppSize n W + sumBlockSize (n * W) W := rfl
  dsimp only [coeffWire, coeffBlockOff, treeOff] at h1 ⊢; nlinarith

private theorem berkMatWire_lt_treeOff {inLen n W k u v l : ℕ} (hk : k < n)
    (_hu : u < n + 1) (_hv : v < n + 1) (hl : l < W) :
    berkMatWire inLen n W k u v l < inLen + treeOff n W := by
  have := berkOff_mono n W
  dsimp only [berkMatWire]
  split_ifs with h1 h2 h3
  · dsimp only [idWire, oneWire, zeroWire]; split_ifs <;> omega
  · have h := negAWire_lt (inLen := inLen) hk hk hl; omega
  · exact coeffWire_lt_treeOff hk (by omega) hl
  · dsimp only [zeroWire]; omega

private theorem treeChildWire_lt {inLen n W m c u v l : ℕ} (_hn : 1 ≤ n)
    (hc : c ≤ 2 * m + 1) (_hm : m < leafCount n - 1)
    (hu : u < n + 1) (hv : v < n + 1) (hl : l < W) :
    treeChildWire inLen n W c u v l < inLen + treeNodeOff n W m := by
  have := berkOff_mono n W
  dsimp only [treeChildWire]
  by_cases hcP : c < leafCount n
  · rw [ite_eq_left hcP]
    by_cases hcn : c < n
    · rw [ite_eq_left hcn]
      have h := berkMatWire_lt_treeOff (inLen := inLen) hcn hu hv hl
      dsimp only [treeNodeOff]; omega
    · rw [ite_eq_right hcn]
      dsimp only [idWire, oneWire, zeroWire, treeNodeOff]; split_ifs <;> omega
  · rw [ite_eq_right hcP]
    have h := matEntryOutWire_lt (n := inLen) (V := n + 1)
      (base := treeNodeOff n W (c - leafCount n)) hu hv hl
    have hmul := Nat.mul_le_mul_right (matMulSize (n + 1) W) (show c - leafCount n + 1 ≤ m by omega)
    dsimp only [treeNodeOff] at h ⊢; nlinarith

private theorem treeRootWire_lt_signOff {inLen n W u v l : ℕ} (hn : 1 ≤ n)
    (hu : u < n + 1) (hv : v < n + 1) (hl : l < W) :
    treeRootWire inLen n W u v l < inLen + signOff n W := by
  have hP2 := two_le_leafCount hn
  have h := matEntryOutWire_lt (n := inLen) (V := n + 1)
    (base := treeNodeOff n W (leafCount n - 2)) hu hv hl
  have hmul : (leafCount n - 2) * matMulSize (n + 1) W + matMulSize (n + 1) W =
      (leafCount n - 1) * matMulSize (n + 1) W := by
    rw [show leafCount n - 1 = (leafCount n - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  dsimp only [treeRootWire, treeNodeOff, signOff] at h ⊢; omega

private theorem detOutWire_lt_postOff {inLen n W l : ℕ} (hn : 1 ≤ n) (hl : l < W) :
    detOutWire inLen n W l < inLen + postOff n W := by
  dsimp only [detOutWire]
  split_ifs
  · have h := treeRootWire_lt_signOff (inLen := inLen) hn (Nat.lt_succ_self n) (Nat.succ_pos n) hl
    dsimp only [postOff]; omega
  · exact (negWordOutWire_lt (baseW := inLen + signOff n W) hl).trans_eq
      (by dsimp only [postOff]; omega)

/-- Every determinant output wire lies strictly inside its Berkowitz block. -/
theorem detOutWire_lt {inLen n W l : ℕ} (hn : 1 ≤ n) (hl : l < W) :
    detOutWire inLen n W l < inLen + berkTotalGates n W := by
  have h := detOutWire_lt_postOff (inLen := inLen) hn hl
  dsimp only [berkTotalGates]; omega

private theorem div_mod_decomp {a B C : ℕ} (hC : 0 < C) (ha : a < B * C) :
    a / C < B ∧ a % C < C ∧ a / C * C + a % C = a :=
  ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ hC, Nat.div_add_mod' a C⟩

private theorem berkGateCode_ge_coeffOff {inLen n W i : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hi : coeffOff n W ≤ i) :
    berkGateCode inLen n W baseBitGate i =
      if i < treeOff n W then
        let rem := i - coeffOff n W
        let km := rem / matEntrySize n W
        let off := rem % matEntrySize n W
        let k := km / n
        let m := km % n
        matEntryGateCode (zeroWire inLen) (inLen + coeffBlockOff n W k m) n W
          (vecWire inLen n W k m (Nat.size n))
          (fun j l => if k < j then negAWire inLen n W j k l else zeroWire inLen) off
      else if i < signOff n W then
        let rem := i - treeOff n W
        let m := rem / matMulSize (n + 1) W
        let off := rem % matMulSize (n + 1) W
        matMulGateCode inLen (treeNodeOff n W m) (n + 1) W
          (treeChildWire inLen n W (2 * m)) (treeChildWire inLen n W (2 * m + 1)) off
      else if i < postOff n W then
        negWordGateCode (zeroWire inLen) (oneWire inLen) (inLen + signOff n W) W
          (treeRootWire inLen n W n 0) (i - signOff n W)
      else if i < postOff n W + orTreeSize W then
        orTreeGateCode (inLen + postOff n W) W (detOutWire inLen n W) (i - postOff n W)
      else if i = postOff n W + orTreeSize W then
        (Op.not, [orTreeOutWire (inLen + postOff n W) W])
      else
        (Op.not, [detOutWire inLen n W (W - 1)]) := by
  have hmo := berkOff_mono n W
  dsimp only [berkGateCode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem berkGateCode_wf_lo {inLen n W i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hbase : BerkBaseWf inLen n W baseBitGate) (hi : i < coeffOff n W) :
    let g := berkGateCode inLen n W baseBitGate i
    g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < inLen + i := by
  have hmo := berkOff_mono n W
  have hr : 1 ≤ Nat.size n := Nat.size_pos.mpr hn
  have hme_pos := matEntrySize_pos hn hW
  have hmm_pos := matMulSize_pos hn hW
  have hvs_pos : 0 < vecStepSize n W := Nat.mul_pos hn hme_pos
  have hnw_pos : 0 < negWordSize W := by dsimp only [negWordSize]; omega
  dsimp only [berkGateCode]
  by_cases hi0 : i = 0
  · rw [ite_eq_left hi0]
    exact ⟨rfl, fun _ h => by cases h⟩
  rw [ite_eq_right hi0]
  by_cases hi1 : i = 1
  · rw [ite_eq_left hi1]
    exact ⟨rfl, fun _ h => by cases h⟩
  rw [ite_eq_right hi1]
  by_cases hR1 : i < negAOff n W
  · rw [ite_eq_left hR1]
    obtain ⟨hpair, hl, _⟩ := div_mod_decomp hW
      (by dsimp only [negAOff] at hR1; omega : i - baseOff < n * n * W)
    obtain ⟨hu, hv, _⟩ := div_mod_decomp hn hpair
    obtain ⟨hlen, hlt⟩ := hbase _ hu _ hv _ hl
    exact ⟨hlen, fun w hw => (hlt w hw).trans_le (Nat.le_add_right inLen i)⟩
  rw [ite_eq_right hR1]
  by_cases hR2 : i < sqOff n W
  · rw [ite_eq_left hR2]
    obtain ⟨hpair, hoff, hdiv⟩ := div_mod_decomp hnw_pos
      (by dsimp only [sqOff] at hR2; omega : i - negAOff n W < n * n * negWordSize W)
    obtain ⟨hu, hv, _⟩ := div_mod_decomp hn hpair
    obtain ⟨hlen, hlt⟩ := negWordGateCode_wf (zeroW := zeroWire inLen) (oneW := oneWire inLen)
      (baseW := inLen + negAOff n W + (i - negAOff n W) / negWordSize W * negWordSize W) (W := W)
      (aW := matAWire inLen n W ((i - negAOff n W) / negWordSize W / n)
        ((i - negAOff n W) / negWordSize W % n)) hW
      (by dsimp only [zeroWire]; omega) (by dsimp only [oneWire]; omega)
      (fun l hl => (matAWire_lt hu hv hl).trans_le (Nat.le_add_right _ _)) hoff
    refine ⟨hlen, fun w hw => ?_⟩
    have := hlt w hw
    omega
  rw [ite_eq_right hR2]
  by_cases hR3 : i < vecOff n W
  · rw [ite_eq_left hR3]
    obtain ⟨hblk, hoff, hdiv⟩ := div_mod_decomp hmm_pos
      (by dsimp only [vecOff] at hR3; omega : i - sqOff n W < n * Nat.size n * matMulSize n W)
    obtain ⟨hk, hs, hblk_eq⟩ := div_mod_decomp hr hblk
    set k := (i - sqOff n W) / matMulSize n W / Nat.size n
    set s := (i - sqOff n W) / matMulSize n W % Nat.size n
    obtain ⟨hlen, hlt⟩ := matMulGateCode_wf (n := inLen) (base := sqBlockOff n W k s)
      (V := n) (W := W) (aMat := sqWire inLen n W k s) (bMat := sqWire inLen n W k s)
      hn hW (by dsimp only [sqBlockOff]; omega)
      (fun u hu v hv l hl => sqWire_lt hk hs.le hu hv hl)
      (fun u hu v hv l hl => sqWire_lt hk hs.le hu hv hl) hoff
    refine ⟨hlen, fun w hw => ?_⟩
    have := hlt w hw
    dsimp only [sqBlockOff] at this
    rw [hblk_eq] at this
    omega
  rw [ite_eq_right hR3, ite_eq_left hi]
  obtain ⟨hblk, hinBlk, hdiv1⟩ := div_mod_decomp hvs_pos
    (by dsimp only [coeffOff] at hi; omega :
      i - vecOff n W < n * n * Nat.size n * vecStepSize n W)
  obtain ⟨hkm, hs, hblk_eq⟩ := div_mod_decomp hr hblk
  obtain ⟨hk, hm, hkm_eq⟩ := div_mod_decomp hn hkm
  obtain ⟨hj, hoff, hdiv2⟩ := div_mod_decomp hme_pos
    (hinBlk : (i - vecOff n W) % vecStepSize n W < n * matEntrySize n W)
  set k := (i - vecOff n W) / vecStepSize n W / Nat.size n / n
  set m := (i - vecOff n W) / vecStepSize n W / Nat.size n % n
  set s := (i - vecOff n W) / vecStepSize n W % Nat.size n
  set j := (i - vecOff n W) % vecStepSize n W / matEntrySize n W
  obtain ⟨hlen, hlt⟩ := matEntryGateCode_wf (zeroW := zeroWire inLen)
    (entryW := inLen + vecBlockOff n W k m s + j * matEntrySize n W) (V := n) (W := W)
    (aW := vecWire inLen n W k m s)
    (bW := fun p l => if bitAt m s then sqWire inLen n W k s p j l else idWire inLen p j l)
    hn hW (by dsimp only [zeroWire, vecBlockOff]; omega)
    (fun p hp l hl => (vecWire_lt hk hm hs.le hp hl).trans_le (Nat.le_add_right _ _))
    (fun p hp l hl => by
      split_ifs
      · exact (sqWire_lt_vecOff hk hs hp hj hl).trans_le (by dsimp only [vecBlockOff]; omega)
      · dsimp only [idWire, oneWire, zeroWire, vecBlockOff]
        split_ifs <;> omega)
    hoff
  refine ⟨hlen, fun w hw => ?_⟩
  have := hlt w hw
  dsimp only [vecBlockOff] at this
  rw [hkm_eq, hblk_eq] at this
  omega

private theorem berkGateCode_wf_hi {inLen n W i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hlo : coeffOff n W ≤ i) :
    let g := berkGateCode inLen n W baseBitGate i
    g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < inLen + i := by
  have hmo := berkOff_mono n W
  have hme_pos := matEntrySize_pos hn hW
  have hmm1_pos := matMulSize_pos (by omega : 1 ≤ n + 1) hW
  dsimp only
  rw [berkGateCode_ge_coeffOff hlo]
  by_cases hR5 : i < treeOff n W
  · rw [ite_eq_left hR5]
    obtain ⟨hkm, hoff, hdiv⟩ := div_mod_decomp hme_pos
      (by dsimp only [treeOff] at hR5; omega : i - coeffOff n W < n * n * matEntrySize n W)
    obtain ⟨hk, hm, hkm_eq⟩ := div_mod_decomp hn hkm
    set k := (i - coeffOff n W) / matEntrySize n W / n
    set m := (i - coeffOff n W) / matEntrySize n W % n
    obtain ⟨hlen, hlt⟩ := matEntryGateCode_wf (zeroW := zeroWire inLen)
      (entryW := inLen + coeffBlockOff n W k m) (V := n) (W := W)
      (aW := vecWire inLen n W k m (Nat.size n))
      (bW := fun j l => if k < j then negAWire inLen n W j k l else zeroWire inLen)
      hn hW (by dsimp only [zeroWire, coeffBlockOff]; omega)
      (fun j hj l hl => (vecWire_lt_coeffOff hk hm hj hl).trans_le
        (by dsimp only [coeffBlockOff]; omega))
      (fun j hj l hl => by
        split_ifs
        · exact (negAWire_lt hj hk hl).trans_le (by dsimp only [coeffBlockOff]; omega)
        · dsimp only [zeroWire, coeffBlockOff]; omega)
      hoff
    refine ⟨hlen, fun w hw => ?_⟩
    have := hlt w hw
    dsimp only [coeffBlockOff] at this
    rw [hkm_eq] at this
    omega
  rw [ite_eq_right hR5]
  by_cases hR6 : i < signOff n W
  · rw [ite_eq_left hR6]
    obtain ⟨hm, hoff, hdiv⟩ := div_mod_decomp hmm1_pos
      (by dsimp only [signOff] at hR6; omega :
        i - treeOff n W < (leafCount n - 1) * matMulSize (n + 1) W)
    set m := (i - treeOff n W) / matMulSize (n + 1) W
    obtain ⟨hlen, hlt⟩ := matMulGateCode_wf (n := inLen) (base := treeNodeOff n W m)
      (V := n + 1) (W := W) (aMat := treeChildWire inLen n W (2 * m))
      (bMat := treeChildWire inLen n W (2 * m + 1)) (Nat.succ_pos n) hW
      (by dsimp only [treeNodeOff]; omega)
      (fun u hu v hv l hl => treeChildWire_lt hn (by omega) hm hu hv hl)
      (fun u hu v hv l hl => treeChildWire_lt hn le_rfl hm hu hv hl) hoff
    refine ⟨hlen, fun w hw => ?_⟩
    have := hlt w hw
    dsimp only [treeNodeOff] at this
    omega
  rw [ite_eq_right hR6]
  by_cases hR7 : i < postOff n W
  · rw [ite_eq_left hR7]
    obtain ⟨hlen, hlt⟩ := negWordGateCode_wf (zeroW := zeroWire inLen) (oneW := oneWire inLen)
      (baseW := inLen + signOff n W) (W := W) (aW := treeRootWire inLen n W n 0) hW
      (by dsimp only [zeroWire]; omega) (by dsimp only [oneWire]; omega)
      (fun l hl => treeRootWire_lt_signOff hn (Nat.lt_succ_self n) (Nat.succ_pos n) hl)
      (by dsimp only [postOff] at hR7; omega : i - signOff n W < negWordSize W)
    refine ⟨hlen, fun w hw => ?_⟩
    have := hlt w hw
    omega
  rw [ite_eq_right hR7]
  by_cases hR8 : i < postOff n W + orTreeSize W
  · rw [ite_eq_left hR8]
    obtain ⟨hlen, hlt⟩ := orTreeGateCode_wf hW (fun l hl => detOutWire_lt_postOff hn hl)
      (by omega : i - postOff n W < _)
    refine ⟨hlen, fun w hw => ?_⟩
    have := hlt w hw
    omega
  rw [ite_eq_right hR8]
  by_cases hR9 : i = postOff n W + orTreeSize W
  · rw [ite_eq_left hR9]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    have hPW := two_le_leafCount hW
    subst hw
    dsimp only [orTreeOutWire, orTreeSize] at *
    omega
  · rw [ite_eq_right hR9]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    have h := detOutWire_lt_postOff (inLen := inLen) hn (by omega : W - 1 < W)
    subst hw
    omega

/-- Well-formedness of a complete Berkowitz block at wire base `inLen`. -/
theorem isCodeFrom_berkGates {inLen n W : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hbase : BerkBaseWf inLen n W baseBitGate) :
    Program.IsCodeFrom signature inLen 0 (berkGates inLen n W baseBitGate) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  rw [length_berkGates] at hi
  simp only [berkGates, List.getElem_map, List.getElem_range, Nat.add_zero]
  by_cases hlo : i < coeffOff n W
  · exact berkGateCode_wf_lo hn hW hbase hlo
  · exact berkGateCode_wf_hi hn hW (Nat.le_of_not_lt hlo)

/-! #### 3.4 Gate-slice lookup lemmas -/

private theorem getElem?_berkGates {inLen n W i : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hi : i < berkTotalGates n W) :
    (berkGates inLen n W baseBitGate)[i]? = some (berkGateCode inLen n W baseBitGate i) := by
  simp only [berkGates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem getElem?_of_berkSlice {inLen gBase n W i : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} {gs : List (Op × List ℕ)} {g : Op × List ℕ}
    (hslice : ∀ j < berkTotalGates n W,
      gs[gBase + j]? = some (berkGateCode (inLen + gBase) n W baseBitGate j))
    (hget : (berkGates (inLen + gBase) n W baseBitGate)[i]? = some g) :
    gs[gBase + i]? = some g := by
  have hi : i < berkTotalGates n W := by
    rw [← length_berkGates (inLen := inLen + gBase) (baseBitGate := baseBitGate)]
    exact (List.getElem?_eq_some_iff.mp hget).1
  rw [hslice i hi, ← getElem?_berkGates hi, hget]

private theorem getElem?_berkGates_zero {inLen n W : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} :
    (berkGates inLen n W baseBitGate)[0]? = some (Op.const false, []) := by
  have := berkOff_mono n W
  rw [getElem?_berkGates (by omega)]; rfl

private theorem getElem?_berkGates_one {inLen n W : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} :
    (berkGates inLen n W baseBitGate)[1]? = some (Op.const true, []) := by
  have := berkOff_mono n W
  rw [getElem?_berkGates (by omega)]; rfl

private theorem getElem?_berkGates_base {inLen n W u v l : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hu : u < n) (hv : v < n) (hl : l < W) :
    (berkGates inLen n W baseBitGate)[baseOff + (u * n + v) * W + l]? =
      some (baseBitGate u v l) := by
  have hmo := berkOff_mono n W
  have hlt : baseOff + (u * n + v) * W + l < negAOff n W := by
    have := mul_add_lt_mul (mul_add_lt_mul hu hv) hl; dsimp only [negAOff]; omega
  rw [getElem?_berkGates (by omega)]; congr 1
  dsimp only [berkGateCode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt,
    show baseOff + (u * n + v) * W + l - baseOff = (u * n + v) * W + l by omega,
    Nat.mul_add_div_of_lt _ hl, Nat.mul_add_mod_of_lt hl,
    Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv]

private theorem getElem?_berkGates_negA {inLen n W u v idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hu : u < n) (hv : v < n) (hidx : idx < negWordSize W) :
    (berkGates inLen n W baseBitGate)[negAOff n W + (u * n + v) * negWordSize W + idx]? =
      some (negWordGateCode (zeroWire inLen) (oneWire inLen)
        (inLen + (negAOff n W + (u * n + v) * negWordSize W)) W (matAWire inLen n W u v) idx) := by
  have hmo := berkOff_mono n W
  have hlt : negAOff n W + (u * n + v) * negWordSize W + idx < sqOff n W := by
    have := mul_add_lt_mul (mul_add_lt_mul hu hv) hidx; dsimp only [sqOff]; omega
  rw [getElem?_berkGates (by omega)]; congr 1
  dsimp only [berkGateCode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt,
    show negAOff n W + (u * n + v) * negWordSize W + idx - negAOff n W =
      (u * n + v) * negWordSize W + idx by omega,
    Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx,
    Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv, Nat.add_assoc]

private theorem getElem?_berkGates_sq {inLen n W k s idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hk : k < n) (hs : s < Nat.size n) (hidx : idx < matMulSize n W) :
    (berkGates inLen n W baseBitGate)[sqBlockOff n W k s + idx]? =
      some (matMulGateCode inLen (sqBlockOff n W k s) n W
        (sqWire inLen n W k s) (sqWire inLen n W k s) idx) := by
  have hmo := berkOff_mono n W
  have hlt : sqBlockOff n W k s + idx < vecOff n W := by
    have := mul_add_lt_mul (mul_add_lt_mul hk hs) hidx; dsimp only [sqBlockOff, vecOff]; omega
  rw [getElem?_berkGates (by omega)]; congr 1
  dsimp only [berkGateCode]
  have hge : sqOff n W ≤ sqBlockOff n W k s := Nat.le_add_right _ _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hlt,
    show sqBlockOff n W k s + idx - sqOff n W = (k * Nat.size n + s) * matMulSize n W + idx by
      dsimp only [sqBlockOff]; omega,
    Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx,
    Nat.mul_add_div_of_lt _ hs, Nat.mul_add_mod_of_lt hs]

private theorem getElem?_berkGates_vec {inLen n W k m s j idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hk : k < n) (hm : m < n) (hs : s < Nat.size n) (hj : j < n) (hidx : idx < matEntrySize n W) :
    (berkGates inLen n W baseBitGate)[vecBlockOff n W k m s + j * matEntrySize n W + idx]? =
      some (matEntryGateCode (zeroWire inLen)
        (inLen + (vecBlockOff n W k m s + j * matEntrySize n W)) n W
        (vecWire inLen n W k m s)
        (fun p l => if bitAt m s then sqWire inLen n W k s p j l else idWire inLen p j l) idx) := by
  have hmo := berkOff_mono n W
  have hinBlk : j * matEntrySize n W + idx < vecStepSize n W := mul_add_lt_mul hj hidx
  have hlt : vecBlockOff n W k m s + j * matEntrySize n W + idx < coeffOff n W := by
    have := mul_add_lt_mul (mul_add_lt_mul (mul_add_lt_mul hk hm) hs) hinBlk
    dsimp only [vecBlockOff, coeffOff]; omega
  rw [getElem?_berkGates (by omega)]; congr 1
  dsimp only [berkGateCode]
  have hge : vecOff n W ≤ vecBlockOff n W k m s := Nat.le_add_right _ _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt,
    show vecBlockOff n W k m s + j * matEntrySize n W + idx - vecOff n W =
      ((k * n + m) * Nat.size n + s) * vecStepSize n W + (j * matEntrySize n W + idx) by
      dsimp only [vecBlockOff]; omega,
    Nat.mul_add_div_of_lt _ hinBlk, Nat.mul_add_mod_of_lt hinBlk,
    Nat.mul_add_div_of_lt _ hs, Nat.mul_add_mod_of_lt hs,
    Nat.mul_add_div_of_lt _ hm, Nat.mul_add_mod_of_lt hm,
    Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx, Nat.add_assoc]

private theorem getElem?_berkGates_coeff {inLen n W k m idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hk : k < n) (hm : m < n) (hidx : idx < matEntrySize n W) :
    (berkGates inLen n W baseBitGate)[coeffBlockOff n W k m + idx]? =
      some (matEntryGateCode (zeroWire inLen) (inLen + coeffBlockOff n W k m) n W
        (vecWire inLen n W k m (Nat.size n))
        (fun j l => if k < j then negAWire inLen n W j k l else zeroWire inLen) idx) := by
  have hmo := berkOff_mono n W
  have hlt : coeffBlockOff n W k m + idx < treeOff n W := by
    have := mul_add_lt_mul (mul_add_lt_mul hk hm) hidx
    dsimp only [coeffBlockOff, treeOff]
    omega
  rw [getElem?_berkGates (by omega),
    berkGateCode_ge_coeffOff (by dsimp only [coeffBlockOff]; omega), ite_eq_left hlt]
  congr 1
  dsimp only
  rw [show coeffBlockOff n W k m + idx - coeffOff n W = (k * n + m) * matEntrySize n W + idx by
      dsimp only [coeffBlockOff]; omega,
    Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx,
    Nat.mul_add_div_of_lt _ hm, Nat.mul_add_mod_of_lt hm]

private theorem getElem?_berkGates_tree {inLen n W m idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hm : m < leafCount n - 1) (hidx : idx < matMulSize (n + 1) W) :
    (berkGates inLen n W baseBitGate)[treeNodeOff n W m + idx]? =
      some (matMulGateCode inLen (treeNodeOff n W m) (n + 1) W
        (treeChildWire inLen n W (2 * m)) (treeChildWire inLen n W (2 * m + 1)) idx) := by
  have hmo := berkOff_mono n W
  have hlt : treeNodeOff n W m + idx < signOff n W := by
    have := mul_add_lt_mul hm hidx
    dsimp only [treeNodeOff, signOff]
    omega
  rw [getElem?_berkGates (by omega),
    berkGateCode_ge_coeffOff (by dsimp only [treeNodeOff]; omega),
    ite_eq_right (by dsimp only [treeNodeOff]; omega), ite_eq_left hlt]
  congr 1
  dsimp only
  rw [show treeNodeOff n W m + idx - treeOff n W = m * matMulSize (n + 1) W + idx by
      dsimp only [treeNodeOff]; omega,
    Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx]

private theorem getElem?_berkGates_sign {inLen n W idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hidx : idx < negWordSize W) :
    (berkGates inLen n W baseBitGate)[signOff n W + idx]? =
      some (negWordGateCode (zeroWire inLen) (oneWire inLen) (inLen + signOff n W) W
        (treeRootWire inLen n W n 0) idx) := by
  have hmo := berkOff_mono n W
  have hlt : signOff n W + idx < postOff n W := by dsimp only [postOff]; omega
  rw [getElem?_berkGates (by omega), berkGateCode_ge_coeffOff (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt, Nat.add_sub_cancel_left]

private theorem berkGateCode_ge_postOff {inLen n W i : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hi : postOff n W ≤ i) :
    berkGateCode inLen n W baseBitGate i =
      if i < postOff n W + orTreeSize W then
        orTreeGateCode (inLen + postOff n W) W (detOutWire inLen n W) (i - postOff n W)
      else if i = postOff n W + orTreeSize W then
        (Op.not, [orTreeOutWire (inLen + postOff n W) W])
      else
        (Op.not, [detOutWire inLen n W (W - 1)]) := by
  have hmo := berkOff_mono n W
  dsimp only [berkGateCode]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem getElem?_berkGates_orTree {inLen n W idx : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hidx : idx < orTreeSize W) :
    (berkGates inLen n W baseBitGate)[postOff n W + idx]? =
      some (orTreeGateCode (inLen + postOff n W) W (detOutWire inLen n W) idx) := by
  have hmo := berkOff_mono n W
  rw [getElem?_berkGates (by omega), berkGateCode_ge_postOff (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem getElem?_berkGates_detZero {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} :
    (berkGates inLen n W baseBitGate)[postOff n W + orTreeSize W]? =
      some (Op.not, [orTreeOutWire (inLen + postOff n W) W]) := by
  have hmo := berkOff_mono n W
  rw [getElem?_berkGates (by omega), berkGateCode_ge_postOff (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private theorem getElem?_berkGates_detNonneg {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} :
    (berkGates inLen n W baseBitGate)[postOff n W + orTreeSize W + 1]? =
      some (Op.not, [detOutWire inLen n W (W - 1)]) := by
  have hmo := berkOff_mono n W
  rw [getElem?_berkGates (by omega), berkGateCode_ge_postOff (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-! #### 3.5 Quadratic-logarithmic depth bound for all Berkowitz output wires -/

/-- Closed-form quadratic-logarithmic depth upper bound for a Berkowitz block. -/
@[expose] def berkDepthBound (n W : ℕ) : ℕ :=
  let stepD := 12 * Nat.size ((n + 1) * W) + 2 * Nat.size W + 8
  (3 * Nat.size n + 1) * stepD + 6 * Nat.size W + 22

/-- Depth bounds through the base, negated-matrix, and repeated-squaring stages of an embedded
Berkowitz block. -/
private theorem depth_berkGates_slice_sq_le {inLen gBase n W D₀ : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} {gs : List (Op × List ℕ)}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ i < berkTotalGates n W,
      gs[gBase + i]? = some (berkGateCode (inLen + gBase) n W baseBitGate i))
    (hdBase : ∀ u < n, ∀ v < n, ∀ l < W, ∀ w ∈ (baseBitGate u v l).2, depthW inLen gs w ≤ D₀) :
    let stepD := 12 * Nat.size ((n + 1) * W) + 2 * Nat.size W + 8
    depthW inLen gs (zeroWire (inLen + gBase)) = 1 ∧
    depthW inLen gs (oneWire (inLen + gBase)) = 1 ∧
    (∀ u < n, ∀ v < n, ∀ l < W, depthW inLen gs (matAWire (inLen + gBase) n W u v l) ≤ D₀ + 1) ∧
    (∀ u < n, ∀ v < n, ∀ l < W,
      depthW inLen gs (negAWire (inLen + gBase) n W u v l) ≤ D₀ + 2 * Nat.size W + 9) ∧
    (∀ s ≤ Nat.size n, ∀ k < n, ∀ u < n, ∀ v < n, ∀ l < W,
      depthW inLen gs (sqWire (inLen + gBase) n W k s u v l) ≤ D₀ + 1 + s * stepD) := by
  intro stepD
  have hstep_mono : 12 * Nat.size (n * W) + 2 * Nat.size W + 8 ≤ stepD := by
    have h1 := Nat.size_le_size (Nat.mul_le_mul_right W (by omega : n ≤ n + 1))
    dsimp only [stepD]
    omega
  have hdz : depthW inLen gs (zeroWire (inLen + gBase)) = 1 := by
    have h0 := getElem?_of_berkSlice hslice
      (getElem?_berkGates_zero (inLen := inLen + gBase) (n := n) (W := W)
        (baseBitGate := baseBitGate))
    simpa only [zeroWire, Nat.add_zero] using depth_gate_const hwf h0
  have hdo : depthW inLen gs (oneWire (inLen + gBase)) = 1 := by
    have h1 := getElem?_of_berkSlice hslice
      (getElem?_berkGates_one (inLen := inLen + gBase) (n := n) (W := W)
        (baseBitGate := baseBitGate))
    simpa only [oneWire, Nat.add_assoc] using depth_gate_const hwf h1
  have hdA : ∀ u < n, ∀ v < n, ∀ l < W,
      depthW inLen gs (matAWire (inLen + gBase) n W u v l) ≤ D₀ + 1 := by
    intro u hu v hv l hl
    have hget := getElem?_of_berkSlice hslice (getElem?_berkGates_base hu hv hl)
    have h := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate inLen 0)
      (by simpa only [List.length_replicate] using hwf) hget
    rw [List.length_replicate] at h
    dsimp only [matAWire]
    rw [show inLen + gBase + baseOff + (u * n + v) * W + l =
        inLen + (gBase + (baseOff + (u * n + v) * W + l)) by omega]
    change (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate inLen 0) gs).getD
      (inLen + (gBase + (baseOff + (u * n + v) * W + l))) 0 ≤ D₀ + 1
    rw [h]
    simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
    refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
    rcases ha : (baseBitGate u v l).2[a.val]? with _ | w
    · exact Nat.zero_le _
    · exact hdBase u hu v hv l hl w (List.mem_of_getElem? ha)
  have hdNegA : ∀ u < n, ∀ v < n, ∀ l < W,
      depthW inLen gs (negAWire (inLen + gBase) n W u v l) ≤ D₀ + 2 * Nat.size W + 9 := by
    intro u hu v hv l hl
    have h := depth_negWord_le
      (gBase := gBase + (negAOff n W + (u * n + v) * negWordSize W)) (D := D₀ + 1)
      hW hwf (fun idx hidx => by
        have hg := getElem?_of_berkSlice hslice (getElem?_berkGates_negA hu hv hidx)
        rw [Nat.add_assoc, hg]
        congr 1
        rw [Nat.add_assoc])
      (by omega) (by omega) (hdA u hu v hv) l hl
    dsimp only [negAWire]
    rw [show inLen + gBase + negAOff n W + (u * n + v) * negWordSize W =
        inLen + (gBase + (negAOff n W + (u * n + v) * negWordSize W)) by omega]
    omega
  have hdSq : ∀ s ≤ Nat.size n, ∀ k < n, ∀ u < n, ∀ v < n, ∀ l < W,
      depthW inLen gs (sqWire (inLen + gBase) n W k s u v l) ≤ D₀ + 1 + s * stepD := by
    intro s hs
    induction s with
    | zero =>
      intro k _ u hu v hv l hl
      simp only [sqWire, subMatWire, ↓reduceIte, zero_mul, Nat.add_zero]
      split_ifs
      · exact hdA u hu v hv l hl
      · omega
    | succ s ih =>
      intro k hk u hu v hv l hl
      have hs_lt : s < Nat.size n := hs
      have hm := depth_matMul_slice_le (gBase := gBase) (base := sqBlockOff n W k s)
        (D := D₀ + 1 + s * stepD) hn hW hwf (fun idx hidx => by
          rw [Nat.add_assoc]
          exact getElem?_of_berkSlice hslice (getElem?_berkGates_sq hk hs_lt hidx))
        (by omega) (ih hs_lt.le k hk) (ih hs_lt.le k hk) u hu v hv l hl
      simp only [sqWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  exact ⟨hdz, hdo, hdA, hdNegA, hdSq⟩

/-- Depth bound through the Toeplitz leaf matrices for an embedded Berkowitz block. -/
private theorem depth_berkGates_slice_leaf_le {inLen gBase n W D₀ : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} {gs : List (Op × List ℕ)}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ i < berkTotalGates n W,
      gs[gBase + i]? = some (berkGateCode (inLen + gBase) n W baseBitGate i))
    (hdBase : ∀ u < n, ∀ v < n, ∀ l < W, ∀ w ∈ (baseBitGate u v l).2, depthW inLen gs w ≤ D₀) :
    let stepD := 12 * Nat.size ((n + 1) * W) + 2 * Nat.size W + 8
    let D_leaf := D₀ + 1 + (2 * Nat.size n + 1) * stepD + 2 * Nat.size W + 9
    depthW inLen gs (zeroWire (inLen + gBase)) = 1 ∧
    depthW inLen gs (oneWire (inLen + gBase)) = 1 ∧
    (∀ k < n, ∀ u < n + 1, ∀ v < n + 1, ∀ l < W,
      depthW inLen gs (berkMatWire (inLen + gBase) n W k u v l) ≤ D_leaf) := by
  intro stepD D_leaf
  have hstep_mono : 12 * Nat.size (n * W) + 2 * Nat.size W + 8 ≤ stepD := by
    have h1 := Nat.size_le_size (Nat.mul_le_mul_right W (by omega : n ≤ n + 1))
    dsimp only [stepD]
    omega
  obtain ⟨hdz, hdo, hdA, hdNegA, hdSq⟩ :=
    depth_berkGates_slice_sq_le hn hW hwf hslice hdBase
  have hdid : ∀ u v l, depthW inLen gs (idWire (inLen + gBase) u v l) ≤ 1 := fun u v l => by
    dsimp only [idWire]
    split_ifs <;> omega
  have hdVec : ∀ s ≤ Nat.size n, ∀ k < n, ∀ m < n, ∀ j < n, ∀ l < W,
      depthW inLen gs (vecWire (inLen + gBase) n W k m s j l) ≤
        D₀ + 1 + (Nat.size n + s) * stepD := by
    intro s hs
    induction s with
    | zero =>
      intro k hk _ _ j hj l hl
      simp only [vecWire, row0Wire, ↓reduceIte, Nat.add_zero]
      split_ifs
      · exact (hdA k hk j hj l hl).trans (Nat.le_add_right _ _)
      · omega
    | succ s ih =>
      intro k hk m hm j hj l hl
      have hs_lt : s < Nat.size n := hs
      have hme := depth_matEntry_le
        (gBase := gBase + (vecBlockOff n W k m s + j * matEntrySize n W))
        (zeroW := zeroWire (inLen + gBase)) (D := D₀ + 1 + (Nat.size n + s) * stepD) hn hW hwf
        (fun idx hidx => by
          have hg := getElem?_of_berkSlice hslice (getElem?_berkGates_vec hk hm hs_lt hj hidx)
          rw [Nat.add_assoc, hg]
          congr 1
          rw [Nat.add_assoc])
        (by omega) (ih hs_lt.le k hk m hm)
        (fun p hp l' hl' => by
          split_ifs
          · exact (hdSq s hs_lt.le k hk p hp j hj l' hl').trans (by
              have : s * stepD ≤ (Nat.size n + s) * stepD :=
                Nat.mul_le_mul_right stepD (by omega)
              dsimp only [stepD] at this ⊢
              omega)
          · exact (hdid p j l').trans (by omega)) l hl
      simp only [vecWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have harg : inLen + gBase + vecBlockOff n W k m s + j * matEntrySize n W + ppSize n W =
          inLen + (gBase + (vecBlockOff n W k m s + j * matEntrySize n W)) + ppSize n W := by
        omega
      rw [harg, show Nat.size n + (s + 1) = (Nat.size n + s) + 1 by omega, Nat.add_mul,
        Nat.one_mul]
      omega
  have hdCoeff : ∀ k < n, ∀ m < n, ∀ l < W,
      depthW inLen gs (coeffWire (inLen + gBase) n W k m l) ≤ D_leaf := by
    intro k hk m hm l hl
    have hme := depth_matEntry_le (gBase := gBase + coeffBlockOff n W k m)
      (zeroW := zeroWire (inLen + gBase))
      (D := D₀ + 1 + 2 * Nat.size n * stepD + 2 * Nat.size W + 9)
      hn hW hwf (fun idx hidx => by
        have hg := getElem?_of_berkSlice hslice (getElem?_berkGates_coeff hk hm hidx)
        rw [Nat.add_assoc, hg]
        congr 1
        rw [Nat.add_assoc])
      (by omega)
      (fun j hj l' hl' => by
        have h := hdVec (Nat.size n) le_rfl k hk m hm j hj l' hl'
        rw [show Nat.size n + Nat.size n = 2 * Nat.size n by omega] at h
        omega)
      (fun j hj l' hl' => by
        split_ifs
        · exact (hdNegA j hj k hk l' hl').trans (by omega)
        · omega) l hl
    dsimp only [coeffWire, D_leaf]
    rw [show inLen + gBase + coeffBlockOff n W k m + ppSize n W =
        inLen + (gBase + coeffBlockOff n W k m) + ppSize n W by omega,
      Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨hdz, hdo, fun k hk u _ v _ l hl => ?_⟩
  dsimp only [berkMatWire]
  split_ifs with h1 h2 h3
  · exact (hdid 0 0 l).trans (by dsimp only [D_leaf]; omega)
  · exact (hdNegA k hk k hk l hl).trans (by dsimp only [D_leaf]; omega)
  · exact hdCoeff k hk (u - v - 2) (by omega) l hl
  · dsimp only [D_leaf]
    omega

/-- **Parallel depth bound for an embedded Berkowitz block**: if a Berkowitz block sits at gate
offset `gBase` in a larger circuit `gs` and every input wire read by `baseBitGate` has depth at
most `D₀` in `gs`, then every determinant output wire of the block has depth at most
`D₀ + berkDepthBound n W`. -/
theorem depth_berkGates_slice_outputs_le {inLen gBase n W D₀ : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} {gs : List (Op × List ℕ)}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hslice : ∀ i < berkTotalGates n W,
      gs[gBase + i]? = some (berkGateCode (inLen + gBase) n W baseBitGate i))
    (hdBase : ∀ u < n, ∀ v < n, ∀ l < W, ∀ w ∈ (baseBitGate u v l).2, depthW inLen gs w ≤ D₀) :
    (∀ l < W, depthW inLen gs (detOutWire (inLen + gBase) n W l) ≤ D₀ + berkDepthBound n W) ∧
    depthW inLen gs (detZeroOutWire (inLen + gBase) n W) ≤ D₀ + berkDepthBound n W ∧
    depthW inLen gs (detNonnegOutWire (inLen + gBase) n W) ≤ D₀ + berkDepthBound n W := by
  set stepD := 12 * Nat.size ((n + 1) * W) + 2 * Nat.size W + 8
  set D_leaf := D₀ + 1 + (2 * Nat.size n + 1) * stepD + 2 * Nat.size W + 9
  obtain ⟨hdz, hdo, hdBerkMat⟩ := depth_berkGates_slice_leaf_le hn hW hwf hslice hdBase
  have hdid : ∀ u v l, depthW inLen gs (idWire (inLen + gBase) u v l) ≤ 1 := fun u v l => by
    dsimp only [idWire]; split_ifs <;> omega
  set r := Nat.size n
  set P := leafCount n
  have hdTree : ∀ lvl ≤ r, ∀ q < 2 ^ (r - lvl), ∀ u < n + 1, ∀ v < n + 1, ∀ l < W,
      depthW inLen gs
          (treeChildWire (inLen + gBase) n W (2 * P - 2 ^ (r - lvl + 1) + q) u v l) ≤
        D_leaf + lvl * stepD := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq u hu v hv l hl
      obtain ⟨hidx, hqP⟩ := revHeap_zero hq
      rw [hidx, zero_mul, Nat.add_zero]
      dsimp only [treeChildWire]
      rw [ite_eq_left hqP]
      split_ifs with hqn
      · exact hdBerkMat q hqn u hu v hv l hl
      · exact (hdid u v l).trans (by dsimp only [D_leaf]; omega)
    | succ lvl ih =>
      intro q hq u hu v hv l hl
      obtain ⟨hgeP, hm_lt, hchild, hchild1, hq0, hq1⟩ := revHeap_step hn hlvl hq
      set m := 2 * P - 2 ^ (r - (lvl + 1) + 1) + q - P
      have hmm := depth_matMul_slice_le (gBase := gBase) (base := treeNodeOff n W m)
        (D := D_leaf + lvl * stepD) (by omega : 1 ≤ n + 1) hW hwf (fun idx hidx => by
          rw [Nat.add_assoc]
          exact getElem?_of_berkSlice hslice (getElem?_berkGates_tree hm_lt hidx))
        (by dsimp only [D_leaf]; omega)
        (by simpa only [hchild] using ih (by omega) (2 * q) hq0)
        (by simpa only [hchild1] using ih (by omega) (2 * q + 1) hq1) u hu v hv l hl
      dsimp only [treeChildWire]
      rw [ite_eq_right hgeP]
      change depthW inLen gs (matEntryOutWire (inLen + gBase) (n + 1) W (treeNodeOff n W m) u v l)
        ≤ _
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [stepD] at hmm ⊢; omega
  have hdRoot : ∀ l < W,
      depthW inLen gs (treeRootWire (inLen + gBase) n W n 0 l) ≤ D_leaf + r * stepD := by
    intro l hl
    have htop := hdTree r le_rfl 0 (by simp) n (Nat.lt_succ_self n) 0 (Nat.succ_pos n) l hl
    obtain ⟨hnotlt, hsub⟩ := revHeap_top hn
    dsimp only [P, treeChildWire] at htop
    simp only [Nat.sub_self, zero_add, pow_one, Nat.add_zero, hnotlt, ↓reduceIte, hsub] at htop
    exact htop
  have hdSign : ∀ l < W, depthW inLen gs (negWordOutWire (inLen + gBase + signOff n W) W l) ≤
      D_leaf + r * stepD + 2 * Nat.size W + 8 := by
    intro l hl
    have h := depth_negWord_le (gBase := gBase + signOff n W) (D := D_leaf + r * stepD) hW hwf
      (fun idx hidx => by
        have hg := getElem?_of_berkSlice hslice (getElem?_berkGates_sign hidx)
        rw [Nat.add_assoc, hg]; congr 1; rw [Nat.add_assoc])
      (by dsimp only [D_leaf]; omega) (by dsimp only [D_leaf]; omega) hdRoot l hl
    rwa [Nat.add_assoc]
  have hdDet : ∀ l < W, depthW inLen gs (detOutWire (inLen + gBase) n W l) ≤
      D_leaf + r * stepD + 2 * Nat.size W + 8 := by
    intro l hl
    dsimp only [detOutWire]
    split_ifs
    · exact (hdRoot l hl).trans (by omega)
    · exact hdSign l hl
  have hdOr := depth_orTree_le (gBase := gBase + postOff n W)
    (D := D_leaf + r * stepD + 2 * Nat.size W + 8) hW hwf (fun idx hidx => by
      have hg := getElem?_of_berkSlice hslice (getElem?_berkGates_orTree hidx)
      rw [Nat.add_assoc, hg]; congr 1; rw [Nat.add_assoc]) hdDet
  have hdZero : depthW inLen gs (detZeroOutWire (inLen + gBase) n W) ≤
      D_leaf + r * stepD + 3 * Nat.size W + 10 := by
    have h := depth_gate_not hwf (getElem?_of_berkSlice hslice
      (getElem?_berkGates_detZero (inLen := inLen + gBase) (n := n) (W := W)
        (baseBitGate := baseBitGate)))
    dsimp only [detZeroOutWire]
    rw [show inLen + gBase + postOff n W + orTreeSize W =
        inLen + (gBase + (postOff n W + orTreeSize W)) by omega, h]
    rw [show inLen + gBase + postOff n W = inLen + (gBase + postOff n W) by omega]
    omega
  have hdNonneg : depthW inLen gs (detNonnegOutWire (inLen + gBase) n W) ≤
      D_leaf + r * stepD + 2 * Nat.size W + 9 := by
    have h := depth_gate_not hwf (getElem?_of_berkSlice hslice
      (getElem?_berkGates_detNonneg (inLen := inLen + gBase) (n := n) (W := W)
        (baseBitGate := baseBitGate)))
    have htop := hdDet (W - 1) (by omega)
    dsimp only [detNonnegOutWire]
    rw [show inLen + gBase + postOff n W + orTreeSize W + 1 =
        inLen + (gBase + (postOff n W + orTreeSize W + 1)) by omega, h]
    omega
  have hsumD : D_leaf + r * stepD + 3 * Nat.size W + 10 ≤ D₀ + berkDepthBound n W := by
    dsimp only [D_leaf, berkDepthBound, r]
    have hmul : (2 * Nat.size n + 1) * stepD + Nat.size n * stepD =
        (3 * Nat.size n + 1) * stepD := by ring
    change D₀ + 1 + (2 * Nat.size n + 1) * stepD + 2 * Nat.size W + 9 + Nat.size n * stepD +
      3 * Nat.size W + 10 ≤ D₀ + ((3 * Nat.size n + 1) * stepD + 6 * Nat.size W + 22)
    omega
  exact ⟨fun l hl => (hdDet l hl).trans (by omega), hdZero.trans hsumD, hdNonneg.trans (by omega)⟩

private theorem depth_berkGates_outputs_le {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hbase : BerkBaseWf inLen n W baseBitGate) :
    let gs := berkGates inLen n W baseBitGate
    (∀ l < W, depthW inLen gs (detOutWire inLen n W l) ≤ berkDepthBound n W) ∧
    depthW inLen gs (detZeroOutWire inLen n W) ≤ berkDepthBound n W ∧
    depthW inLen gs (detNonnegOutWire inLen n W) ≤ berkDepthBound n W := by
  intro gs
  have h := depth_berkGates_slice_outputs_le (inLen := inLen) (gBase := 0) (D₀ := 0) hn hW
    (isCodeFrom_berkGates hn hW hbase)
    (fun i hi => by simpa only [Nat.zero_add, Nat.add_zero] using getElem?_berkGates hi)
    (fun u hu v hv l hl w hw => by
      have hlt : w < inLen := (hbase u hu v hv l hl).2 w hw
      change (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate inLen 0) gs).getD
        w 0 ≤ 0
      rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hlt)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt, ↓reduceIte,
        Option.getD_some, le_rfl])
  simpa only [Nat.add_zero, Nat.zero_add] using h

/-! #### 3.6 Exact `ZMod (2 ^ W)` evaluation of the Berkowitz circuit -/

/-- Padded `n × n` embedding of `trailingSubMat A k`: equals `A u v` when `k < u ∧ k < v`,
else `0`. -/
private def subMatPad {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u v => if k.val < u.val ∧ k.val < v.val then A u v else 0

private theorem sum_fin_gt_eq {K : Type*} [AddCommMonoid K] {n : ℕ} (k : Fin n)
    (f : Fin n → K) (hf0 : ∀ x : Fin n, ¬ k.val < x.val → f x = 0) :
    ∑ x : Fin n, f x = ∑ b : Fin (n - 1 - k.val), f ⟨k.val + 1 + b.val, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => k.val < x.val),
    Finset.sum_eq_zero (fun x hx => hf0 x (Finset.mem_filter.mp hx).2), add_zero]
  refine Finset.sum_bij (fun x hx => ⟨x.val - (k.val + 1), by
      have := (Finset.mem_filter.mp hx).2; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro b _
    exact ⟨⟨k.val + 1 + b.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩
  · intro x hx
    have hkx := (Finset.mem_filter.mp hx).2
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem subMatPad_pow_mul {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) (m : ℕ) :
    ∑ j : Fin n,
      ((Matrix.of fun (_ : Fin 1) (p : Fin n) => if k.val < p.val then A k p else 0) *
        (subMatPad A k) ^ m) 0 j * (if k.val < j.val then -A j k else 0) =
      berkowitzCoeff A k (m + 2) := by
  -- Prove by induction on `m` that `(row0 * subMatPad^m)` matches `R_k * M_k^m` on `> k`, else `0`.
  have hvec : ∀ t (j : Fin n),
      ((Matrix.of fun (_ : Fin 1) (p : Fin n) => if k.val < p.val then A k p else 0) *
        (subMatPad A k) ^ t) 0 j =
      if hj : k.val < j.val then
        ∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
          ((trailingSubMat A k) ^ t) a ⟨j.val - (k.val + 1), by omega⟩
      else 0 := by
    intro t
    induction t with
    | zero =>
      intro j
      simp only [pow_zero, Matrix.mul_one, Matrix.of_apply]
      by_cases hj : k.val < j.val
      · rw [ite_eq_left hj, dite_eq_left hj,
          Finset.sum_eq_single ⟨j.val - (k.val + 1), by omega⟩]
        · simp only [Matrix.one_apply_eq, mul_one]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · intro a _ hne; rw [Matrix.one_apply_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hj, dite_eq_right hj]
    | succ t ih =>
      intro j
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [ih]
      by_cases hj : k.val < j.val
      · rw [dite_eq_left hj,
          sum_fin_gt_eq k _ (fun x hx => by simp only [dite_eq_right hx, zero_mul])]
        have hsum : ∑ b : Fin (n - 1 - k.val),
            (if hx : k.val < k.val + 1 + b.val then
              ∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
                ((trailingSubMat A k) ^ t) a ⟨k.val + 1 + b.val - (k.val + 1), by omega⟩
            else 0) * subMatPad A k ⟨k.val + 1 + b.val, by omega⟩ j =
            ∑ b : Fin (n - 1 - k.val),
              (∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
                ((trailingSubMat A k) ^ t) a b) *
                trailingSubMat A k b ⟨j.val - (k.val + 1), by omega⟩ :=
          Finset.sum_congr rfl fun b _ => by
            simp only [show k.val < k.val + 1 + b.val by omega, ↓reduceDIte, subMatPad,
              trailingSubMat, Matrix.of_apply, hj, and_self, ↓reduceIte,
              show (⟨k.val + 1 + b.val - (k.val + 1), by omega⟩ : Fin (n - 1 - k.val)) = b from
                Fin.ext (Nat.add_sub_cancel_left _ _)]
            congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hsum]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      · rw [dite_eq_right hj]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [subMatPad, Matrix.of_apply, hj, and_false, ↓reduceIte, mul_zero]
  simp_rw [hvec m]
  rw [berkowitzCoeff, sum_fin_gt_eq k _ (fun j hj => by simp only [dite_eq_right hj, zero_mul])]
  have hbij : ∑ b : Fin (n - 1 - k.val),
      (if hj : k.val < k.val + 1 + b.val then
        ∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
          ((trailingSubMat A k) ^ m) a ⟨k.val + 1 + b.val - (k.val + 1), by omega⟩
      else 0) * (if k.val < k.val + 1 + b.val then -A ⟨k.val + 1 + b.val, by omega⟩ k else 0) =
      ∑ b : Fin (n - 1 - k.val),
        -(∑ a : Fin (n - 1 - k.val),
          A k ⟨k.val + 1 + a.val, by omega⟩ * ((trailingSubMat A k) ^ m) a b *
            A ⟨k.val + 1 + b.val, by omega⟩ k) :=
    Finset.sum_congr rfl fun b _ => by
      simp only [show k.val < k.val + 1 + b.val by omega, ↓reduceDIte, ↓reduceIte, mul_neg,
        Finset.sum_mul,
        show (⟨k.val + 1 + b.val - (k.val + 1), by omega⟩ : Fin (n - 1 - k.val)) = b from
          Fin.ext (Nat.add_sub_cancel_left _ _)]
  rw [hbij, Finset.sum_neg_distrib, Finset.sum_comm]

private theorem evalW_eq_baseGateEval {inLen idx : ℕ} {gs : List (Op × List ℕ)}
    {g : Op × List ℕ} (x : BitString inLen)
    (hwf : Program.IsCodeFrom signature inLen 0 gs)
    (hget : gs[idx]? = some g) (hin : ∀ w ∈ g.2, w < inLen) :
    evalW gs x (inLen + idx) = baseGateEval x g := by
  have h := getD_evalCode interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using hwf) hget
  rw [List.length_ofFn] at h
  refine h.trans (congrArg (interpretation g.1) (funext fun a => ?_))
  cases ha : g.2[a.val]? with
  | none => rfl
  | some w =>
    exact getD_evalCode_of_lt _ _ _ _
      (by rw [List.length_ofFn]; exact hin w (List.mem_of_getElem? ha))

private theorem eval_berkGates_sq {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hbase : BerkBaseWf inLen n W baseBitGate) (x : BitString inLen) :
    let gs := berkGates inLen n W baseBitGate
    let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun u v =>
      (wordVal (fun l => baseGateEval x (baseBitGate u.val v.val l)) W : ZMod (2 ^ W))
    evalW gs x (zeroWire inLen) = false ∧
    evalW gs x (oneWire inLen) = true ∧
    (∀ {D : ℕ} (u v : Fin D),
      (wordVal (fun l => evalW gs x (idWire inLen u.val v.val l)) W : ZMod (2 ^ W)) =
        (1 : Matrix (Fin D) (Fin D) (ZMod (2 ^ W))) u v) ∧
    (∀ u v : Fin n,
      (wordVal (fun l => evalW gs x (matAWire inLen n W u.val v.val l)) W : ZMod (2 ^ W)) =
        A u v) ∧
    (∀ u v : Fin n,
      (wordVal (fun l => evalW gs x (negAWire inLen n W u.val v.val l)) W : ZMod (2 ^ W)) =
        -A u v) ∧
    (∀ s ≤ Nat.size n, ∀ k u v : Fin n,
      (wordVal (fun l => evalW gs x (sqWire inLen n W k.val s u.val v.val l)) W : ZMod (2 ^ W)) =
        ((subMatPad A k) ^ (2 ^ s)) u v) := by
  intro gs A
  have hwf : Program.IsCodeFrom signature inLen 0 gs := isCodeFrom_berkGates hn hW hbase
  have hz : evalW gs x (zeroWire inLen) = false := by
    simpa only [zeroWire, Nat.add_zero] using eval_gate_const (x := x) hwf getElem?_berkGates_zero
  have ho : evalW gs x (oneWire inLen) = true := eval_gate_const (x := x) hwf getElem?_berkGates_one
  have hword_zero : (wordVal (fun _ => evalW gs x (zeroWire inLen)) W : ZMod (2 ^ W)) = 0 := by
    rw [wordVal_congr fun _ _ => hz, wordVal_false, Nat.cast_zero]
  have hid : ∀ {D : ℕ} (u v : Fin D),
      (wordVal (fun l => evalW gs x (idWire inLen u.val v.val l)) W : ZMod (2 ^ W)) =
        (1 : Matrix (Fin D) (Fin D) (ZMod (2 ^ W))) u v := by
    intro D u v
    by_cases huv : u = v
    · subst huv
      have hc : ∀ l < W, evalW gs x (idWire inLen u.val u.val l) = decide (l = 0) := by
        intro l _
        dsimp only [idWire]
        by_cases hl : l = 0
        · rw [ite_eq_left ⟨rfl, hl⟩, ho, decide_eq_true hl]
        · rw [ite_eq_right (fun h => hl h.2), hz, decide_eq_false hl]
      rw [wordVal_congr hc, wordVal_one_at_zero hW, Nat.cast_one, Matrix.one_apply_eq]
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hc : ∀ l < W, evalW gs x (idWire inLen u.val v.val l) = false := fun l _ => by
        dsimp only [idWire]
        rw [ite_eq_right (fun h => hne h.1), hz]
      rw [wordVal_congr hc, wordVal_false, Nat.cast_zero, Matrix.one_apply_ne huv]
  have hbase_eval : ∀ u v : Fin n,
      (wordVal (fun l => evalW gs x (matAWire inLen n W u.val v.val l)) W : ZMod (2 ^ W)) =
        A u v := by
    intro u v
    congr 1
    refine wordVal_congr fun l hl => ?_
    dsimp only [matAWire]
    rw [show inLen + baseOff + (u.val * n + v.val) * W + l =
        inLen + (baseOff + (u.val * n + v.val) * W + l) by omega]
    exact evalW_eq_baseGateEval x hwf (getElem?_berkGates_base u.isLt v.isLt hl)
      (hbase u.val u.isLt v.val v.isLt l hl).2
  have hnegA_eval : ∀ u v : Fin n,
      (wordVal (fun l => evalW gs x (negAWire inLen n W u.val v.val l)) W : ZMod (2 ^ W)) =
        -A u v := by
    intro u v
    have h := eval_negWord_zmod (gBase := negAOff n W + (u.val * n + v.val) * negWordSize W)
      (x := x) hW hwf (fun idx hidx => getElem?_berkGates_negA u.isLt v.isLt hidx) hz ho
    have heq : (fun l => evalW gs x (negAWire inLen n W u.val v.val l)) =
        fun l => evalW gs x (negWordOutWire
          (inLen + (negAOff n W + (u.val * n + v.val) * negWordSize W)) W l) := by
      funext l
      dsimp only [negAWire]
      rw [Nat.add_assoc]
    rw [heq, h, hbase_eval]
  have hsq_eval : ∀ s ≤ Nat.size n, ∀ k u v : Fin n,
      (wordVal (fun l => evalW gs x (sqWire inLen n W k.val s u.val v.val l)) W : ZMod (2 ^ W)) =
        ((subMatPad A k) ^ (2 ^ s)) u v := by
    intro s hs
    induction s with
    | zero =>
      intro k u v
      simp only [sqWire, subMatWire, ↓reduceIte, pow_zero, pow_one, subMatPad, Matrix.of_apply]
      by_cases hkuv : k.val < u.val ∧ k.val < v.val
      · simp only [hkuv]
        exact hbase_eval u v
      · simp only [hkuv, ↓reduceIte]
        exact hword_zero
    | succ s ih =>
      intro k u v
      have hs_lt : s < Nat.size n := hs
      have hm := eval_matMul (x := x) hn hW hwf
        (fun idx hidx => getElem?_berkGates_sq k.isLt hs_lt hidx) hz u v
      simp only [sqWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [hm, ZMod.natCast_mod, Nat.cast_sum, pow_succ, Nat.mul_two, pow_add, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, ih hs_lt.le k u p, ih hs_lt.le k p v]
  exact ⟨hz, ho, hid, hbase_eval, hnegA_eval, hsq_eval⟩

private theorem eval_berkGates_vec {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hbase : BerkBaseWf inLen n W baseBitGate) (x : BitString inLen) :
    let gs := berkGates inLen n W baseBitGate
    let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun u v =>
      (wordVal (fun l => baseGateEval x (baseBitGate u.val v.val l)) W : ZMod (2 ^ W))
    let row0Mat (k : Fin n) : Matrix (Fin 1) (Fin n) (ZMod (2 ^ W)) :=
      Matrix.of fun _ p => if k.val < p.val then A k p else 0
    ∀ s ≤ Nat.size n, ∀ k m j : Fin n,
      (wordVal (fun l => evalW gs x (vecWire inLen n W k.val m.val s j.val l)) W : ZMod (2 ^ W)) =
        (row0Mat k * (subMatPad A k) ^ (m.val % 2 ^ s)) 0 j := by
  intro gs A row0Mat s hs
  have hwf : Program.IsCodeFrom signature inLen 0 gs := isCodeFrom_berkGates hn hW hbase
  obtain ⟨hz, _, hid, hbase_eval, _, hsq_eval⟩ := eval_berkGates_sq hn hW hbase x
  have hword_zero : (wordVal (fun _ => evalW gs x (zeroWire inLen)) W : ZMod (2 ^ W)) = 0 := by
    rw [wordVal_congr fun _ _ => hz, wordVal_false, Nat.cast_zero]
  induction s with
  | zero =>
    intro k m j
    simp only [vecWire, row0Wire, ↓reduceIte, pow_zero, Nat.mod_one, Matrix.mul_one, row0Mat,
      Matrix.of_apply]
    by_cases hkj : k.val < j.val
    · simp only [hkj, ↓reduceIte]
      exact hbase_eval k j
    · simp only [hkj, ↓reduceIte]
      exact hword_zero
  | succ s ih =>
    intro k m j
    have hs_lt : s < Nat.size n := hs
    have hme := eval_matEntry (gBase := vecBlockOff n W k.val m.val s + j.val * matEntrySize n W)
      (x := x) hn hW hwf
      (fun idx hidx => getElem?_berkGates_vec k.isLt m.isLt hs_lt j.isLt hidx) hz
    simp only [vecWire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have harg : inLen + vecBlockOff n W k.val m.val s + j.val * matEntrySize n W + ppSize n W =
        inLen + (vecBlockOff n W k.val m.val s + j.val * matEntrySize n W) + ppSize n W := by
      omega
    rw [harg, hme, ZMod.natCast_mod, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    have hmod_step :
        m.val % 2 ^ (s + 1) = m.val % 2 ^ s + if bitAt m.val s then 2 ^ s else 0 := by
      by_cases hsm : s < Nat.size m.val
      · exact mod_two_pow_succ_eq hsm
      · have hge : m.val < 2 ^ s :=
          (Nat.lt_size_self m.val).trans_le (Nat.pow_le_pow_right two_pos (by omega))
        have hge1 : m.val < 2 ^ (s + 1) :=
          hge.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self s))
        have hbf : bitAt m.val s = false := by
          dsimp only [bitAt]
          rw [Nat.min_eq_right (by omega), Nat.div_eq_of_lt (Nat.lt_size_self m.val)]
          decide
        rw [Nat.mod_eq_of_lt hge1, Nat.mod_eq_of_lt hge, hbf]
        simp
    rw [hmod_step]
    by_cases hbit : bitAt m.val s = true
    · simp only [hbit, ↓reduceIte]
      rw [pow_add, ← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, ih hs_lt.le k m p, hsq_eval s hs_lt.le k p j]
    · have hbf : bitAt m.val s = false := Bool.eq_false_iff.mpr hbit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hm1 : (row0Mat k * (subMatPad A k) ^ (m.val % 2 ^ s)) *
          (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ W))) =
          row0Mat k * (subMatPad A k) ^ (m.val % 2 ^ s) := Matrix.mul_one _
      rw [← hm1, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, ih hs_lt.le k m p, hid p j]

private theorem eval_berkGates_berkMat {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hbase : BerkBaseWf inLen n W baseBitGate) (x : BitString inLen) :
    let gs := berkGates inLen n W baseBitGate
    let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun u v =>
      (wordVal (fun l => baseGateEval x (baseBitGate u.val v.val l)) W : ZMod (2 ^ W))
    ∀ (k : Fin n) (u v : Fin (n + 1)),
      (wordVal (fun l => evalW gs x (berkMatWire inLen n W k.val u.val v.val l)) W : ZMod (2 ^ W)) =
        berkowitzMatrix A k u v := by
  intro gs A
  have hwf : Program.IsCodeFrom signature inLen 0 gs := isCodeFrom_berkGates hn hW hbase
  obtain ⟨hz, _, hid, _, hnegA_eval, _⟩ := eval_berkGates_sq hn hW hbase x
  have hvec_eval := eval_berkGates_vec hn hW hbase x
  have hword_zero : (wordVal (fun _ => evalW gs x (zeroWire inLen)) W : ZMod (2 ^ W)) = 0 := by
    rw [wordVal_congr fun _ _ => hz, wordVal_false, Nat.cast_zero]
  let row0Mat (k : Fin n) : Matrix (Fin 1) (Fin n) (ZMod (2 ^ W)) :=
    Matrix.of fun _ p => if k.val < p.val then A k p else 0
  have hcoeff_eval : ∀ k m : Fin n,
      (wordVal (fun l => evalW gs x (coeffWire inLen n W k.val m.val l)) W : ZMod (2 ^ W)) =
        berkowitzCoeff A k (m.val + 2) := by
    intro k m
    have hme := eval_matEntry (gBase := coeffBlockOff n W k.val m.val) (x := x) hn hW hwf
      (fun idx hidx => getElem?_berkGates_coeff k.isLt m.isLt hidx) hz
    dsimp only [coeffWire]
    rw [hme, ZMod.natCast_mod, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    have hmod_n : m.val % 2 ^ Nat.size n = m.val :=
      Nat.mod_eq_of_lt (m.isLt.trans (Nat.lt_size_self n))
    have hsum : ∑ j : Fin n,
        ((wordVal (fun l => evalW gs x (vecWire inLen n W k.val m.val (Nat.size n) j.val l)) W *
          wordVal (fun l => evalW gs x (if k.val < j.val then negAWire inLen n W j.val k.val l
            else zeroWire inLen)) W : ℕ) : ZMod (2 ^ W)) =
        ∑ j : Fin n, (row0Mat k * (subMatPad A k) ^ m.val) 0 j *
          (if k.val < j.val then -A j k else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul, hvec_eval (Nat.size n) le_rfl k m j, hmod_n]
      congr 1
      by_cases hkj : k.val < j.val
      · simp only [hkj, ↓reduceIte]
        exact hnegA_eval j k
      · simp only [hkj, ↓reduceIte]
        exact hword_zero
    rw [hsum]
    exact subMatPad_pow_mul A k m.val
  intro k u v
  dsimp only [berkMatWire, berkowitzMatrix, Matrix.of_apply]
  by_cases h1 : v.val ≤ u.val ∧ u.val ≤ n - k.val ∧ v.val < n - k.val
  · simp only [h1, and_self, ↓reduceIte]
    by_cases h0 : u.val - v.val = 0
    · simp only [h0, ↓reduceIte, berkowitzCoeff]
      simpa only [Matrix.one_apply_eq, Fin.val_zero] using hid (D := 1) 0 0
    · simp only [h0, ↓reduceIte]
      by_cases h1' : u.val - v.val = 1
      · simp only [h1', ↓reduceIte, berkowitzCoeff]
        exact hnegA_eval k k
      · simp only [h1', ↓reduceIte]
        have hm : u.val - v.val - 2 < n := by omega
        have heq := hcoeff_eval k ⟨u.val - v.val - 2, hm⟩
        rwa [show u.val - v.val - 2 + 2 = u.val - v.val by omega] at heq
  · simp only [h1, ↓reduceIte]
    exact hword_zero

private theorem eval_berkGates_treeRoot {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hbase : BerkBaseWf inLen n W baseBitGate) (x : BitString inLen) :
    let gs := berkGates inLen n W baseBitGate
    let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun u v =>
      (wordVal (fun l => baseGateEval x (baseBitGate u.val v.val l)) W : ZMod (2 ^ W))
    (wordVal (fun l => evalW gs x (treeRootWire inLen n W n 0 l)) W : ZMod (2 ^ W)) =
      (-1 : ZMod (2 ^ W)) ^ n * A.det := by
  intro gs A
  have hwf : Program.IsCodeFrom signature inLen 0 gs := isCodeFrom_berkGates hn hW hbase
  obtain ⟨hz, _, hid, _, _, _⟩ := eval_berkGates_sq hn hW hbase x
  have hberkMat_eval := eval_berkGates_berkMat hn hW hbase x
  set r := Nat.size n
  set P := leafCount n
  let leafMat (j : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod (2 ^ W)) :=
    if hj : j < n then berkowitzMatrix A ⟨j, hj⟩ else 1
  have htree_eval : ∀ lvl ≤ r, ∀ q < 2 ^ (r - lvl), ∀ u v : Fin (n + 1),
      (wordVal (fun l => evalW gs x
          (treeChildWire inLen n W (2 * P - 2 ^ (r - lvl + 1) + q) u.val v.val l)) W :
          ZMod (2 ^ W)) =
        (((List.range (2 ^ lvl)).map fun t => leafMat (q * 2 ^ lvl + t)).prod) u v := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq u v
      obtain ⟨hidx, hqP⟩ := revHeap_zero hq
      rw [hidx]
      simp only [pow_zero, List.range_one, List.map_singleton, List.prod_singleton, mul_one,
        Nat.add_zero, treeChildWire, hqP, ↓reduceIte, leafMat]
      by_cases hqn : q < n
      · simp only [hqn, ↓reduceIte, ↓reduceDIte]
        exact hberkMat_eval ⟨q, hqn⟩ u v
      · simp only [hqn, ↓reduceIte, ↓reduceDIte]
        exact hid u v
    | succ lvl ih =>
      intro q hq u v
      obtain ⟨hgeP, hm_lt, hchild, _, hq0, hq1⟩ := revHeap_step hn hlvl hq
      set m := 2 * P - 2 ^ (r - (lvl + 1) + 1) + q - P
      have hmm := eval_matMul (x := x) (by omega : 1 ≤ n + 1) hW hwf
        (fun idx hidx => getElem?_berkGates_tree hm_lt hidx) hz u v
      dsimp only [treeChildWire, P, r]
      simp_rw [ite_eq_right hgeP]
      change (wordVal (fun l => evalW gs x
        (matEntryOutWire inLen (n + 1) W (treeNodeOff n W m) u.val v.val l)) W : ZMod (2 ^ W)) = _
      rw [hmm, ZMod.natCast_mod, Nat.cast_sum]
      have hL := ih (by omega) (2 * q) hq0
      have hR := ih (by omega) (2 * q + 1) hq1
      have hlist_split :
          (List.range (2 ^ (lvl + 1))).map (fun t => leafMat (q * 2 ^ (lvl + 1) + t)) =
          ((List.range (2 ^ lvl)).map (fun t => leafMat ((2 * q) * 2 ^ lvl + t))) ++
          ((List.range (2 ^ lvl)).map (fun t => leafMat ((2 * q + 1) * 2 ^ lvl + t))) := by
        rw [pow_succ', two_mul, List.range_add, List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          congr 1
          ring
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp_apply]
          congr 1
          ring
      rw [hlist_split, List.prod_append, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_mul, hchild, ← hL u p, show 2 * P - 2 ^ (r - lvl + 1) + 2 * q + 1 =
          2 * P - 2 ^ (r - lvl + 1) + (2 * q + 1) by omega, ← hR p v]
  have htop := htree_eval r le_rfl 0 (by simp) ⟨n, Nat.lt_succ_self n⟩ 0
  obtain ⟨hnotlt, hsub⟩ := revHeap_top hn
  dsimp only [P, treeChildWire] at htop
  simp only [Nat.sub_self, zero_add, pow_one, Nat.add_zero, zero_mul, hnotlt, ↓reduceIte,
    hsub] at htop
  have hsplitP : (List.range P).map leafMat =
      List.ofFn (berkowitzMatrix A) ++ List.replicate (P - n) 1 := by
    have hnP : n ≤ P := (Nat.lt_size_self n).le
    rw [show P = n + (P - n) by omega, List.range_add, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp only [List.length_map, List.length_range] at hj₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, leafMat, hj₁, ↓reduceDIte]
    · refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp only [List.length_map, List.length_range] at hj₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, leafMat,
        show ¬ n + j < n by omega, ↓reduceDIte]
  rw [show 2 ^ r = P from rfl, hsplitP, List.prod_append, List.prod_replicate, one_pow,
    Matrix.mul_one, berkowitz_prod_eq_charpoly A] at htop
  exact htop

/-- **Exact `ZMod (2 ^ W)` evaluation of the Berkowitz circuit**: for any well-formed depth-1
base matrix gate specification `baseBitGate` representing
`A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W))` on input `x`, `detOutWire` evaluates to `A.det` in
`ZMod (2 ^ W)`, and `detZeroOutWire`, `detOddOutWire`, `detNonnegOutWire` evaluate to the exact
zero, LSB, and sign bits of that word. -/
theorem eval_berkGates_det_zmod {inLen n W : ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W)
    (hbase : BerkBaseWf inLen n W baseBitGate) (x : BitString inLen) :
    let gs := berkGates inLen n W baseBitGate
    let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun u v =>
      ((∑ l ∈ Finset.range W, (baseGateEval x (baseBitGate u.val v.val l)).toNat * 2 ^ l : ℕ) :
        ZMod (2 ^ W))
    ((∑ l ∈ Finset.range W, (evalW gs x (detOutWire inLen n W l)).toNat * 2 ^ l : ℕ) :
      ZMod (2 ^ W)) = A.det ∧
    (evalW gs x (detZeroOutWire inLen n W) = true ↔
      ∀ l < W, evalW gs x (detOutWire inLen n W l) = false) ∧
    (evalW gs x (detNonnegOutWire inLen n W) = true ↔
      evalW gs x (detOutWire inLen n W (W - 1)) = false) := by
  intro gs A_sum
  let A : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun u v =>
    (wordVal (fun l => baseGateEval x (baseBitGate u.val v.val l)) W : ZMod (2 ^ W))
  change (wordVal (fun l => evalW gs x (detOutWire inLen n W l)) W : ZMod (2 ^ W)) = A.det ∧ _
  have hwf : Program.IsCodeFrom signature inLen 0 gs := isCodeFrom_berkGates hn hW hbase
  obtain ⟨hz, ho, _, _, _, _⟩ := eval_berkGates_sq hn hW hbase x
  have hroot_eval := eval_berkGates_treeRoot hn hW hbase x
  have hdet_eval :
      (wordVal (fun l => evalW gs x (detOutWire inLen n W l)) W : ZMod (2 ^ W)) = A.det := by
    dsimp only [detOutWire]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [hroot_eval]
      have hpow1 : (-1 : ZMod (2 ^ W)) ^ n = 1 := by
        rw [show n = 2 * (n / 2) by omega, pow_mul]
        norm_num
      rw [hpow1, one_mul]
    · simp only [hev, ↓reduceIte]
      have hsign := eval_negWord_zmod (gBase := signOff n W) (x := x) hW hwf
        (fun idx hidx => getElem?_berkGates_sign hidx) hz ho
      rw [hsign, hroot_eval]
      have hpow1 : (-1 : ZMod (2 ^ W)) ^ n = -1 := by
        rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hpow1]
      ring
  have hzero_eval : evalW gs x (detZeroOutWire inLen n W) = true ↔
      ∀ l < W, evalW gs x (detOutWire inLen n W l) = false := by
    have h := eval_gate_not (x := x) hwf (getElem?_berkGates_detZero (inLen := inLen) (n := n)
      (W := W) (baseBitGate := baseBitGate))
    have hor := eval_orTree_iff (gBase := postOff n W) (x := x) hW hwf
      (fun idx hidx => getElem?_berkGates_orTree hidx)
    dsimp only [detZeroOutWire]
    rw [show inLen + postOff n W + orTreeSize W = inLen + (postOff n W + orTreeSize W) by omega,
      h, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hor]
    simp only [not_exists, not_and, Bool.eq_false_iff]
  have hnonneg_eval : evalW gs x (detNonnegOutWire inLen n W) = true ↔
      evalW gs x (detOutWire inLen n W (W - 1)) = false := by
    have h := eval_gate_not (x := x) hwf (getElem?_berkGates_detNonneg (inLen := inLen) (n := n)
      (W := W) (baseBitGate := baseBitGate))
    dsimp only [detNonnegOutWire]
    rw [show inLen + postOff n W + orTreeSize W + 1 =
        inLen + (postOff n W + orTreeSize W + 1) by omega, h, Bool.not_eq_true']
  exact ⟨hdet_eval, hzero_eval, hnonneg_eval⟩

/-! #### 3.7 Multi-output exact determinant circuit `berkowitzDetCircuit` -/

/-- Depth-1 sign-extension base bit-gate for `(b + 1)`-bit signed `n × n` matrices
(`inLen = n * n * (b + 1)`): bit `l` of entry `(u, v)` reads input wire
`(u * n + v) * (b + 1) + min l b` via a 1-gate buffer `(Op.or, [w, w])`. -/
private def signedBaseBitGate (n b u v l : ℕ) : Op × List ℕ :=
  let w := (u * n + v) * (b + 1) + min l b
  (Op.or, [w, w])

private theorem berkBaseWf_signed (n b : ℕ) :
    BerkBaseWf (n * n * (b + 1)) n (detWordWidth n b) (signedBaseBitGate n b) := by
  intro u hu v hv l _
  refine ⟨rfl, fun w hw => ?_⟩
  simp only [signedBaseBitGate, List.mem_cons, List.not_mem_nil, or_false] at hw
  have hlt := mul_add_lt_mul (mul_add_lt_mul hu hv)
    ((Nat.min_le_right l b).trans_lt (Nat.lt_succ_self b))
  rcases hw with rfl | rfl <;> exact hlt

private theorem baseGateEval_buf {inLen : ℕ} (x : BitString inLen) (w : ℕ) :
    baseGateEval x (Op.or, [w, w]) = (List.ofFn x).getD w false := by
  simp only [baseGateEval, interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.elim_some, Bool.or_self]

/-- **Multi-output division-free Berkowitz determinant circuit** [Berkowitz1984]: given `n × n`
`(b + 1)`-bit signed two's-complement inputs (`inLen = n * n * (b + 1)`), computes the exact
`detWordWidth n b`-bit two's-complement value of `A.det` in depth `O((log (n + b + 2))²)`.
(Exact evaluation and depth are proved below; no polynomial-size or `L`-uniformity theorem is
proved for `berkowitzDetCircuit` itself — `LogspaceUniformNC 2` uniformity is proved only for the
single-output decision languages `det = 0`, `det ≥ 0`, and `0/1` parity.) -/
def berkowitzDetCircuit (n b : ℕ) :
    Circuit signature (n * n * (b + 1)) (detWordWidth n b) :=
  if hn : 1 ≤ n then
    let inLen := n * n * (b + 1)
    let W := detWordWidth n b
    (Circuit.ofCode inLen W (berkGates inLen n W (signedBaseBitGate n b),
      List.ofFn fun l : Fin W => detOutWire inLen n W l.val)).get <| by
      rw [Circuit.isSome_ofCode_iff]
      refine ⟨isCodeFrom_berkGates hn (by have := two_le_detWordWidth n b; omega)
        (berkBaseWf_signed n b), by simp, fun w hw => ?_⟩
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hw
      rw [length_berkGates]
      have h := detOutWire_lt_postOff (inLen := inLen) hn l.isLt
      dsimp only [berkTotalGates]; omega
  else
    let W := detWordWidth n b
    (Circuit.ofCode (n * n * (b + 1)) W ([(Op.const false, []), (Op.const true, [])],
      List.ofFn fun l : Fin W =>
        if l.val = 0 then n * n * (b + 1) + 1 else n * n * (b + 1))).get <| by
      rw [Circuit.isSome_ofCode_iff]
      refine ⟨Program.isCodeFrom_of_getElem fun i hi => ?_, by simp, fun w hw => ?_⟩
      · simp only [List.length_cons, List.length_nil] at hi
        match i with
        | 0 => exact ⟨rfl, fun _ h => by cases h⟩
        | 1 => exact ⟨rfl, fun _ h => by cases h⟩
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hw
        simp only [List.length_cons, List.length_nil]
        split_ifs <;> omega

private theorem code_berkowitzDetCircuit_pos {n b : ℕ} (hn : 1 ≤ n) :
    (berkowitzDetCircuit n b).code =
      (berkGates (n * n * (b + 1)) n (detWordWidth n b) (signedBaseBitGate n b),
        List.ofFn fun l : Fin (detWordWidth n b) =>
          detOutWire (n * n * (b + 1)) n (detWordWidth n b) l.val) := by
  unfold berkowitzDetCircuit
  rw [dite_eq_left hn]
  exact Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem code_berkowitzDetCircuit_zero {n b : ℕ} (hn : ¬ 1 ≤ n) :
    (berkowitzDetCircuit n b).code =
      ([(Op.const false, []), (Op.const true, [])],
        List.ofFn fun l : Fin (detWordWidth n b) =>
          if l.val = 0 then n * n * (b + 1) + 1 else n * n * (b + 1)) := by
  unfold berkowitzDetCircuit
  rw [dite_eq_right hn]
  exact Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem foldl_max_le {f : ℕ → ℕ} {L : List ℕ} {acc B : ℕ}
    (hacc : acc ≤ B) (hall : ∀ w ∈ L, f w ≤ B) :
    L.foldl (fun d w => max d (f w)) acc ≤ B := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons w ws ih =>
    rw [List.foldl_cons]
    exact ih (max_le hacc (hall w List.mem_cons_self))
      (fun u hu => hall u (List.mem_cons_of_mem w hu))

private theorem isCodeFrom_const_list {inLen : ℕ} (bs : List Bool) :
    Program.IsCodeFrom signature inLen 0 (bs.map fun b => (Op.const b, [])) :=
  Program.isCodeFrom_of_getElem fun i hi => by
    simp only [List.getElem_map]
    exact ⟨rfl, fun _ h => by cases h⟩

private theorem eval_berkGates_signedMat_det {inLen n b : ℕ}
    (hn : 1 ≤ n) (hL : n * n * (b + 1) = inLen) (x : BitString inLen) :
    let W := detWordWidth n b
    signedVal (fun l => evalW (berkGates inLen n W (signedBaseBitGate n b)) x
      (detOutWire inLen n W l)) W = (decodeSignedMat n b (List.ofFn x)).det := by
  intro W
  have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth n b)
  have hbW : b + 1 ≤ W := succ_le_detWordWidth hn b
  have hbwf : BerkBaseWf inLen n W (signedBaseBitGate n b) := by
    have h := berkBaseWf_signed n b
    rwa [hL] at h
  have hdet_zmod := (eval_berkGates_det_zmod hn hW hbwf x).1
  change (wordVal (fun l => evalW (berkGates inLen n W (signedBaseBitGate n b)) x
      (detOutWire inLen n W l)) W : ZMod (2 ^ W)) =
    (Matrix.of fun u v : Fin n =>
      (wordVal (fun l => baseGateEval x (signedBaseBitGate n b u.val v.val l)) W :
        ZMod (2 ^ W))).det at hdet_zmod
  set A_int := decodeSignedMat n b (List.ofFn x)
  have hA_bound : ∀ u v : Fin n, |A_int u v| ≤ (2 ^ b : ℕ) := by
    intro u v
    have ⟨hlo, hhi⟩ := signedVal_bounds
      (fun l => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + l) false)
      (Nat.succ_pos b)
    dsimp only [A_int, decodeSignedMat, Matrix.of_apply]
    rw [abs_le]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hlo hhi ⊢
    exact ⟨hlo, hhi.le⟩
  have hmat_eq : (Matrix.of fun u v : Fin n =>
      (wordVal (fun l => baseGateEval x (signedBaseBitGate n b u.val v.val l)) W :
        ZMod (2 ^ W))) = A_int.map (Int.castRingHom (ZMod (2 ^ W))) := by
    refine Matrix.ext fun u v => ?_
    simp only [Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom, A_int, decodeSignedMat,
      signedBaseBitGate]
    rw [wordVal_congr fun l _ => baseGateEval_buf x _]
    exact wordVal_signExt_zmod
      (fun l => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + l) false) hbW
  rw [hmat_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet_zmod
  exact signedVal_eq_of_zmod_eq hW (abs_det_lt_two_pow_detWordWidth hA_bound)
    (by simpa only [Int.coe_castRingHom] using hdet_zmod)

/-- **Quadratic-logarithmic depth bound for `berkowitzDetCircuit`** [Berkowitz1984]:
there is an absolute constant `C` such that for all `n, b : ℕ`,
`(berkowitzDetCircuit n b).depth ≤ C * (Nat.log 2 (n + b + 2) + 1) ^ 2`. -/
theorem depth_berkowitzDetCircuit_le :
    ∃ C : ℕ, ∀ n b : ℕ,
      (berkowitzDetCircuit n b).depth ≤ C * (Nat.log 2 (n + b + 2) + 1) ^ 2 := by
  refine ⟨1000, fun n b => ?_⟩
  by_cases hn : 1 ≤ n
  · set inLen := n * n * (b + 1)
    set W := detWordWidth n b
    have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth n b)
    rw [← depthCode_code, code_berkowitzDetCircuit_pos hn, depthCode]
    have hdep := (depth_berkGates_outputs_le hn hW (berkBaseWf_signed n b)).1
    have h1 := foldl_max_le (Nat.zero_le (berkDepthBound n W)) fun w hw => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hw
      exact hdep l.val l.isLt
    -- Bound `berkDepthBound n W` by `1000 * (Nat.log 2 (n + b + 2) + 1) ^ 2`.
    set L := Nat.log 2 (n + b + 2) + 1
    have hsz_nb : Nat.size (n + b + 2) ≤ L :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self one_lt_two _)
    have hsz_n : Nat.size n ≤ L := (Nat.size_le_size (by omega)).trans hsz_nb
    have hW_le : (n + 1) * W ≤ (n + b + 2) ^ 3 := by
      have hsz_le : Nat.size (n + 1) ≤ n + 1 := Nat.size_le_self (n + 1)
      have h1' : W ≤ (n + b + 2) ^ 2 := by dsimp only [W, detWordWidth]; nlinarith
      calc (n + 1) * W ≤ (n + b + 2) * (n + b + 2) ^ 2 := Nat.mul_le_mul (by omega) h1'
        _ = (n + b + 2) ^ 3 := by ring
    have hsz_nW : Nat.size ((n + 1) * W) ≤ 3 * L := by
      have hlt : (n + 1) * W < 2 ^ (3 * L) := by
        calc (n + 1) * W ≤ (n + b + 2) ^ 3 := hW_le
          _ < (2 ^ L) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two _) (by decide)
          _ = 2 ^ (3 * L) := by rw [← pow_mul, mul_comm]
      exact Nat.size_le.mpr hlt
    have hsz_W : Nat.size W ≤ 3 * L :=
      (Nat.size_le_size (Nat.le_mul_of_pos_left W (Nat.succ_pos n))).trans hsz_nW
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hLsq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
    have hbound : berkDepthBound n W ≤ 1000 * L ^ 2 := by
      dsimp only [berkDepthBound]
      have hstep_le : 12 * Nat.size ((n + 1) * W) + 2 * Nat.size W + 8 ≤ 50 * L := by omega
      have hmul : (3 * Nat.size n + 1) * (12 * Nat.size ((n + 1) * W) + 2 * Nat.size W + 8) ≤
          (4 * L) * (50 * L) := Nat.mul_le_mul (by omega) hstep_le
      nlinarith
    exact h1.trans hbound
  · rw [← depthCode_code, code_berkowitzDetCircuit_zero hn, depthCode]
    have hwf0 : Program.IsCodeFrom signature (n * n * (b + 1)) 0
        [(Op.const false, []), (Op.const true, [])] :=
      isCodeFrom_const_list [false, true]
    refine (foldl_max_le (Nat.zero_le 1) fun w hw => ?_).trans ?_
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hw
      split_ifs
      · exact (depth_gate_const hwf0 (i := 1) rfl).le
      · have h0 := depth_gate_const hwf0 (i := 0) rfl
        rw [Nat.add_zero] at h0
        exact h0.le
    · have : 1 ≤ (Nat.log 2 (n + b + 2) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      omega

private theorem circuit_eval_of_code_ofFn {m k : ℕ} (C : Circuit signature m k)
    {gs : List (Op × List ℕ)} {f : Fin k → ℕ}
    (hcode : C.code = (gs, List.ofFn f)) (x : BitString m) (l : Fin k) :
    C.eval interpretation x l = evalW gs x (f l) := by
  rw [Circuit.eval_eq_getD _ interpretation false x l]
  have hout : (C.outputs l).toNat = f l := by
    have hget := congrArg (fun L => L[l.val]?) (congrArg Prod.snd hcode)
    simp only [Circuit.code, List.getElem?_ofFn, l.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  rw [hout, congrArg Prod.fst hcode]

/-- **Exact evaluation of `berkowitzDetCircuit`** [Berkowitz1984]: on every input bitstring
`x : BitString (n * n * (b + 1))`, the signed two's-complement value of the circuit output equals
`(decodeSignedMat n b (List.ofFn x)).det` over `ℤ`. -/
theorem eval_berkowitzDetCircuit_eq (n b : ℕ) (x : BitString (n * n * (b + 1))) :
    twoComplementVal ((berkowitzDetCircuit n b).eval interpretation x) =
      (decodeSignedMat n b (List.ofFn x)).det := by
  by_cases hn : 1 ≤ n
  · let inLen := n * n * (b + 1)
    let W := detWordWidth n b
    let gs := berkGates inLen n W (signedBaseBitGate n b)
    have hval_eq : twoComplementVal ((berkowitzDetCircuit n b).eval interpretation x) =
        signedVal (fun l => evalW gs x (detOutWire inLen n W l)) W :=
      signedVal_congr fun l hl => by
        simp only [hl, ↓reduceDIte,
          circuit_eval_of_code_ofFn _ (code_berkowitzDetCircuit_pos (b := b) hn) x ⟨l, hl⟩]
        rfl
    rw [hval_eq]
    exact eval_berkGates_signedMat_det hn rfl x
  · have hn0 : n = 0 := by omega
    subst hn0
    let W := detWordWidth 0 b
    have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth 0 b)
    have hval : twoComplementVal ((berkowitzDetCircuit 0 b).eval interpretation x) = 1 := by
      have hcongr : ∀ l < W,
          (if hl : l < W then
            (berkowitzDetCircuit 0 b).eval interpretation x ⟨l, hl⟩
          else false) = decide (l = 0) := by
        intro l hl
        rw [dite_eq_left hl,
          circuit_eval_of_code_ofFn _ (code_berkowitzDetCircuit_zero (b := b) hn) x ⟨l, hl⟩]
        have hnil : List.ofFn (fun i : Fin (0 * 0 * (b + 1)) => x i) = [] :=
          List.eq_nil_of_length_eq_zero (by simp)
        change (evalCode interpretation false (List.ofFn fun i : Fin (0 * 0 * (b + 1)) => x i)
            [(Op.const false, []), (Op.const true, [])]).getD
            (if l = 0 then 0 * 0 * (b + 1) + 1 else 0 * 0 * (b + 1)) false = _
        rw [hnil]
        simp only [Nat.zero_mul, Nat.zero_add]
        by_cases hl0 : l = 0
        · subst hl0; rfl
        · simp only [hl0, ↓reduceIte, decide_false]; rfl
      rw [twoComplementVal, signedVal_congr hcongr]
      have hW2 : 2 ≤ W := two_le_detWordWidth 0 b
      rw [signedVal_eq_wordVal]
      rw [ite_eq_right (by omega : W ≠ 0),
        ite_eq_right (by simp only [decide_eq_true_eq]; omega), wordVal_one_at_zero hW]
      rfl
    rw [hval, Matrix.det_isEmpty]

/-! #### 3.8 Polynomial gate-count bound & linear-workspace certificates for `L`-uniformity -/

/-- Polynomial gate-count bound for a Berkowitz block. -/
theorem berkTotalGates_le {n W : ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W) :
    berkTotalGates n W ≤ 500 * (n + 1) ^ 5 * W ^ 2 := by
  have hPn := leafCount_le_two_mul hn
  have hPW := leafCount_le_two_mul hW
  have hsz_n := Nat.size_le_self n
  have hcla := claSize_le hW
  have hWsq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
  have hnw : negWordSize W ≤ 15 * W ^ 2 := by dsimp only [negWordSize]; omega
  have hme := matEntrySize_le hn hW
  have hmm := matMulSize_le hn hW
  have hmm1 := matMulSize_le (Nat.succ_pos n) hW
  have hscale {c k x : ℕ} (hk : k ≤ 5) (hx : x ≤ c * (n + 1) ^ k * W ^ 2) :
      x ≤ c * (n + 1) ^ 5 * W ^ 2 :=
    hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (Nat.succ_pos n) hk)))
  have hnpow {k : ℕ} : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
  have hR1 : n * n * W ≤ 1 * (n + 1) ^ 5 * W ^ 2 := hscale (k := 2) (by decide) <| by
    have := Nat.mul_le_mul (show n * n ≤ (n + 1) ^ 2 by nlinarith) hWsq; linarith
  have hR2 : n * n * negWordSize W ≤ 15 * (n + 1) ^ 5 * W ^ 2 := hscale (k := 2) (by decide) <| by
    have := Nat.mul_le_mul (show n * n ≤ (n + 1) ^ 2 by nlinarith) hnw; linarith
  have hR3 : n * Nat.size n * matMulSize n W ≤ 51 * (n + 1) ^ 5 * W ^ 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left n hsz_n) hmm
    have := Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul_left 51 (hnpow (k := 5)))
    linarith
  have hR4 : n * n * Nat.size n * vecStepSize n W ≤ 51 * (n + 1) ^ 5 * W ^ 2 := by
    dsimp only [vecStepSize]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (n * n) hsz_n) (Nat.mul_le_mul_left n hme)
    have := Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul_left 51 (hnpow (k := 5)))
    linarith
  have hR5 : n * n * matEntrySize n W ≤ 51 * (n + 1) ^ 5 * W ^ 2 :=
    hscale (k := 3) (by decide) <| by
      have := Nat.mul_le_mul_left (n * n) hme
      have := Nat.mul_le_mul_right (W ^ 2) (Nat.mul_le_mul_left 51 (hnpow (k := 3)))
      linarith
  have hR6 : (leafCount n - 1) * matMulSize (n + 1) W ≤ 102 * (n + 1) ^ 5 * W ^ 2 :=
    hscale (k := 4) (by decide) <| by
      have := Nat.mul_le_mul (show leafCount n - 1 ≤ 2 * (n + 1) by omega) hmm1; linarith
  have hR7 : negWordSize W ≤ 15 * (n + 1) ^ 5 * W ^ 2 :=
    hscale (k := 0) (by decide) (by simpa only [pow_zero, mul_one] using hnw)
  have hR8 : orTreeSize W + 4 ≤ 8 * (n + 1) ^ 5 * W ^ 2 :=
    hscale (k := 0) (by decide) (by dsimp only [orTreeSize]; rw [pow_zero, mul_one]; omega)
  dsimp only [berkTotalGates, postOff, signOff, treeOff, coeffOff, vecOff, sqOff, negAOff, baseOff]
  linarith

section SpaceCertificates

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem negWordSize_inSpace {W : α → ℕ} (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => negWordSize (W x)) encIn encNat Bs :=
  budget_natAdd hW (claSize_inSpace hW)

private theorem claOutWire_inSpace {claW W l : α → ℕ}
    (hc : ComputableInSpace claW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => claOutWire (claW x) (W x) (l x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natAdd
      (budget_natAdd (budget_natAdd hc (budget_natMul (budget_const 2) hW))
        (budget_natMul (budget_comp_linear natSize hW) (budget_natMul (budget_const 3) hW)))
      (budget_natMul (budget_const 9) hl))
    (budget_const 7)

private theorem negWordOutWire_inSpace {baseW W l : α → ℕ}
    (hb : ComputableInSpace baseW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => negWordOutWire (baseW x) (W x) (l x)) encIn encNat Bs :=
  claOutWire_inSpace (budget_natAdd hb hW) hW hl

private theorem negWordGateCode_inSpace {zeroW oneW baseW W idx : α → ℕ} {aW : α → ℕ → ℕ}
    (hz : ComputableInSpace zeroW encIn encNat Bs) (ho : ComputableInSpace oneW encIn encNat Bs)
    (hb : ComputableInSpace baseW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (ha : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aW x (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x => negWordGateCode (zeroW x) (oneW x) (baseW x) (W x) (aW x) (idx x))
      encIn encGate Bs := by
  have hnot := unaryGate_inSpace .not (ha hidx)
  have hcla := claGateCode_inSpace
    (aW := fun x l => baseW x + l)
    (bW := fun x l => if l = 0 then oneW x else zeroW x)
    hz (budget_natAdd hb hW) hW
    (fun hl => budget_natAdd hb hl)
    (fun hl => by
      simpa only [decide_eq_true_eq] using budget_ite (budget_natEq hl (budget_const 0)) ho hz)
    (budget_natSub hidx hW)
  simpa only [negWordGateCode, decide_eq_true_eq] using budget_ite (budget_natLt hidx hW) hnot hcla

/-- Linear-workspace computability of `orTreeSize`. -/
theorem orTreeSize_inSpace {W : α → ℕ} (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => orTreeSize (W x)) encIn encNat Bs :=
  budget_natSub (budget_natMul (budget_const 2) (leafCount_inSpace hW)) (budget_const 1)

/-- Linear-workspace computability of `orTreeOutWire`. -/
theorem orTreeOutWire_inSpace {baseW W : α → ℕ}
    (hb : ComputableInSpace baseW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => orTreeOutWire (baseW x) (W x)) encIn encNat Bs :=
  budget_natAdd hb (budget_natSub (budget_natMul (budget_const 2) (leafCount_inSpace hW))
    (budget_const 2))

/-- Linear-workspace computability of `orTreeGateCode`. -/
theorem orTreeGateCode_inSpace {baseW W idx : α → ℕ} {aW : α → ℕ → ℕ}
    (hb : ComputableInSpace baseW encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (ha : ∀ {l}, ComputableInSpace l encIn encNat Bs →
      ComputableInSpace (fun x => aW x (l x)) encIn encNat Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x => orTreeGateCode (baseW x) (W x) (aW x) (idx x))
      encIn encGate Bs := by
  have hP := leafCount_inSpace hW
  have hleaf := budget_ite (budget_natLt hidx hW) (binaryGate_inSpace .or (ha hidx) (ha hidx))
    (budget_const (encB := encGate) (Op.const false, []))
  have hm := budget_natSub hidx hP
  have hc1 := budget_natAdd hb (budget_natMul (budget_const 2) hm)
  have hc2 := budget_natAdd hc1 (budget_const 1)
  have hnode := binaryGate_inSpace .or hc1 hc2
  simpa only [orTreeGateCode, decide_eq_true_eq] using budget_ite (budget_natLt hidx hP) hleaf hnode

private theorem negAOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => negAOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (budget_const baseOff) (budget_natMul (budget_natMul hn hn) hW)

private theorem sqOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => sqOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (negAOff_inSpace hn hW)
    (budget_natMul (budget_natMul hn hn) (negWordSize_inSpace hW))

private theorem sqBlockOff_inSpace {n W k s : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs) :
    ComputableInSpace (fun x => sqBlockOff (n x) (W x) (k x) (s x)) encIn encNat Bs :=
  budget_natAdd (sqOff_inSpace hn hW)
    (budget_natMul (budget_natAdd (budget_natMul hk (budget_comp_linear natSize hn)) hs)
      (matMulSize_inSpace hn hW))

private theorem vecStepSize_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => vecStepSize (n x) (W x)) encIn encNat Bs :=
  budget_natMul hn (matEntrySize_inSpace hn hW)

private theorem vecOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => vecOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (sqOff_inSpace hn hW)
    (budget_natMul (budget_natMul hn (budget_comp_linear natSize hn)) (matMulSize_inSpace hn hW))

private theorem vecBlockOff_inSpace {n W k m s : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hm : ComputableInSpace m encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) :
    ComputableInSpace (fun x => vecBlockOff (n x) (W x) (k x) (m x) (s x)) encIn encNat Bs :=
  budget_natAdd (vecOff_inSpace hn hW)
    (budget_natMul
      (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hk hn) hm)
        (budget_comp_linear natSize hn)) hs)
      (vecStepSize_inSpace hn hW))

private theorem coeffOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => coeffOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (vecOff_inSpace hn hW)
    (budget_natMul (budget_natMul (budget_natMul hn hn) (budget_comp_linear natSize hn))
      (vecStepSize_inSpace hn hW))

private theorem coeffBlockOff_inSpace {n W k m : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hm : ComputableInSpace m encIn encNat Bs) :
    ComputableInSpace (fun x => coeffBlockOff (n x) (W x) (k x) (m x)) encIn encNat Bs :=
  budget_natAdd (coeffOff_inSpace hn hW)
    (budget_natMul (budget_natAdd (budget_natMul hk hn) hm) (matEntrySize_inSpace hn hW))

private theorem treeOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => treeOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (coeffOff_inSpace hn hW)
    (budget_natMul (budget_natMul hn hn) (matEntrySize_inSpace hn hW))

private theorem treeNodeOff_inSpace {n W m : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs)
    (hm : ComputableInSpace m encIn encNat Bs) :
    ComputableInSpace (fun x => treeNodeOff (n x) (W x) (m x)) encIn encNat Bs :=
  budget_natAdd (treeOff_inSpace hn hW)
    (budget_natMul hm (matMulSize_inSpace (budget_natAdd hn (budget_const 1)) hW))

private theorem signOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => signOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (treeOff_inSpace hn hW)
    (budget_natMul (budget_natSub (leafCount_inSpace hn) (budget_const 1))
      (matMulSize_inSpace (budget_natAdd hn (budget_const 1)) hW))

private theorem postOff_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => postOff (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (signOff_inSpace hn hW) (negWordSize_inSpace hW)

/-- Linear-workspace computability of `berkTotalGates`. -/
theorem berkTotalGates_inSpace {n W : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => berkTotalGates (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (budget_natAdd (postOff_inSpace hn hW) (orTreeSize_inSpace hW)) (budget_const 2)

private theorem matAWire_inSpace {inLen n W u v l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => matAWire (inLen x) (n x) (W x) (u x) (v x) (l x))
      encIn encNat Bs :=
  budget_natAdd (budget_natAdd (budget_natAdd hi (budget_const baseOff))
    (budget_natMul (budget_natAdd (budget_natMul hu hn) hv) hW)) hl

private theorem negAWire_inSpace {inLen n W u v l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => negAWire (inLen x) (n x) (W x) (u x) (v x) (l x))
      encIn encNat Bs :=
  negWordOutWire_inSpace
    (budget_natAdd (budget_natAdd hi (negAOff_inSpace hn hW))
      (budget_natMul (budget_natAdd (budget_natMul hu hn) hv) (negWordSize_inSpace hW))) hW hl

private theorem sqWire_inSpace {inLen n W k s u v l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hk : ComputableInSpace k encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => sqWire (inLen x) (n x) (W x) (k x) (s x) (u x) (v x) (l x))
      encIn encNat Bs := by
  have hsub : ComputableInSpace
      (fun x => subMatWire (inLen x) (n x) (W x) (k x) (u x) (v x) (l x)) encIn encNat Bs := by
    have hc := budget_boolAnd (budget_natLt hk hu) (budget_natLt hk hv)
    simpa only [subMatWire, zeroWire, Bool.and_eq_true, decide_eq_true_eq] using
      budget_ite hc (matAWire_inSpace hi hn hW hu hv hl) hi
  have hrec := matEntryOutWire_inSpace hi hn hW
    (sqBlockOff_inSpace hn hW hk (budget_natSub hs (budget_const 1))) hu hv hl
  simpa only [sqWire, decide_eq_true_eq] using
    budget_ite (budget_natEq hs (budget_const 0)) hsub hrec

private theorem vecWire_inSpace {inLen n W k m s j l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hk : ComputableInSpace k encIn encNat Bs)
    (hm : ComputableInSpace m encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => vecWire (inLen x) (n x) (W x) (k x) (m x) (s x) (j x) (l x))
      encIn encNat Bs := by
  have hrow0 : ComputableInSpace
      (fun x => row0Wire (inLen x) (n x) (W x) (k x) (j x) (l x)) encIn encNat Bs := by
    simpa only [row0Wire, zeroWire, decide_eq_true_eq] using
      budget_ite (budget_natLt hk hj) (matAWire_inSpace hi hn hW hk hj hl) hi
  have hrec := sumOutWire_inSpace
    (budget_natAdd
      (budget_natAdd (budget_natAdd hi (vecBlockOff_inSpace hn hW hk hm
        (budget_natSub hs (budget_const 1)))) (budget_natMul hj (matEntrySize_inSpace hn hW)))
      (ppSize_inSpace hn hW))
    (budget_natMul hn hW) hW hl
  simpa only [vecWire, decide_eq_true_eq] using
    budget_ite (budget_natEq hs (budget_const 0)) hrow0 hrec

private theorem coeffWire_inSpace {inLen n W k m l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hk : ComputableInSpace k encIn encNat Bs)
    (hm : ComputableInSpace m encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => coeffWire (inLen x) (n x) (W x) (k x) (m x) (l x))
      encIn encNat Bs :=
  sumOutWire_inSpace (budget_natAdd (budget_natAdd hi (coeffBlockOff_inSpace hn hW hk hm))
    (ppSize_inSpace hn hW)) (budget_natMul hn hW) hW hl

private theorem berkMatWire_inSpace {inLen n W k u v l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hk : ComputableInSpace k encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (hv : ComputableInSpace v encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => berkMatWire (inLen x) (n x) (W x) (k x) (u x) (v x) (l x))
      encIn encNat Bs := by
  have hnk := budget_natSub hn hk
  have hc := budget_boolAnd (budget_natLe hv hu)
    (budget_boolAnd (budget_natLe hu hnk) (budget_natLt hv hnk))
  have hdiff := budget_natSub hu hv
  have hinner := budget_ite (budget_natEq hdiff (budget_const 0))
    (idWire_inSpace hi (budget_const 0) (budget_const 0) hl)
    (budget_ite (budget_natEq hdiff (budget_const 1))
      (negAWire_inSpace hi hn hW hk hk hl)
      (coeffWire_inSpace hi hn hW hk (budget_natSub hdiff (budget_const 2)) hl))
  simpa only [berkMatWire, zeroWire, Bool.and_eq_true, decide_eq_true_eq] using
    budget_ite hc hinner hi

private theorem treeChildWire_inSpace {inLen n W c u v l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hc : ComputableInSpace c encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (hv : ComputableInSpace v encIn encNat Bs)
    (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => treeChildWire (inLen x) (n x) (W x) (c x) (u x) (v x) (l x))
      encIn encNat Bs := by
  have hP := leafCount_inSpace hn
  have hleaf := budget_ite (budget_natLt hc hn)
    (berkMatWire_inSpace hi hn hW hc hu hv hl) (idWire_inSpace hi hu hv hl)
  have hnode := matEntryOutWire_inSpace hi (budget_natAdd hn (budget_const 1)) hW
    (treeNodeOff_inSpace hn hW (budget_natSub hc hP)) hu hv hl
  simpa only [treeChildWire, decide_eq_true_eq] using budget_ite (budget_natLt hc hP) hleaf hnode

private theorem treeRootWire_inSpace {inLen n W u v l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => treeRootWire (inLen x) (n x) (W x) (u x) (v x) (l x))
      encIn encNat Bs :=
  matEntryOutWire_inSpace hi (budget_natAdd hn (budget_const 1)) hW
    (treeNodeOff_inSpace hn hW (budget_natSub (leafCount_inSpace hn) (budget_const 2))) hu hv hl

/-- Linear-workspace computability of `detOutWire`. -/
theorem detOutWire_inSpace {inLen n W l : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hl : ComputableInSpace l encIn encNat Bs) :
    ComputableInSpace (fun x => detOutWire (inLen x) (n x) (W x) (l x)) encIn encNat Bs := by
  have hev := budget_natEq (budget_natMod hn (budget_const 2)) (budget_const 0)
  have h0 := treeRootWire_inSpace hi hn hW hn (budget_const 0) hl
  have h1 := negWordOutWire_inSpace (budget_natAdd hi (signOff_inSpace hn hW)) hW hl
  simpa only [detOutWire, decide_eq_true_eq] using budget_ite hev h0 h1

private theorem detZeroOutWire_inSpace {inLen n W : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => detZeroOutWire (inLen x) (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (budget_natAdd hi (postOff_inSpace hn hW)) (orTreeSize_inSpace hW)

private theorem detNonnegOutWire_inSpace {inLen n W : α → ℕ}
    (hi : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) :
    ComputableInSpace (fun x => detNonnegOutWire (inLen x) (n x) (W x)) encIn encNat Bs :=
  budget_natAdd (detZeroOutWire_inSpace hi hn hW) (budget_const 1)

private theorem berkGateCode_hi_inSpace {inLen n W idx : α → ℕ}
    (hin : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace
      (fun x =>
        if idx x < treeOff (n x) (W x) then
          let rem := idx x - coeffOff (n x) (W x)
          let km := rem / matEntrySize (n x) (W x)
          let off := rem % matEntrySize (n x) (W x)
          let k := km / n x
          let m := km % n x
          matEntryGateCode (zeroWire (inLen x)) (inLen x + coeffBlockOff (n x) (W x) k m) (n x)
            (W x) (vecWire (inLen x) (n x) (W x) k m (Nat.size (n x)))
            (fun j l => if k < j then negAWire (inLen x) (n x) (W x) j k l else zeroWire (inLen x))
            off
        else if idx x < signOff (n x) (W x) then
          let rem := idx x - treeOff (n x) (W x)
          let m := rem / matMulSize (n x + 1) (W x)
          let off := rem % matMulSize (n x + 1) (W x)
          matMulGateCode (inLen x) (treeNodeOff (n x) (W x) m) (n x + 1) (W x)
            (treeChildWire (inLen x) (n x) (W x) (2 * m))
            (treeChildWire (inLen x) (n x) (W x) (2 * m + 1)) off
        else if idx x < postOff (n x) (W x) then
          negWordGateCode (zeroWire (inLen x)) (oneWire (inLen x))
            (inLen x + signOff (n x) (W x)) (W x) (treeRootWire (inLen x) (n x) (W x) (n x) 0)
            (idx x - signOff (n x) (W x))
        else if idx x < postOff (n x) (W x) + orTreeSize (W x) then
          orTreeGateCode (inLen x + postOff (n x) (W x)) (W x)
            (detOutWire (inLen x) (n x) (W x)) (idx x - postOff (n x) (W x))
        else if idx x = postOff (n x) (W x) + orTreeSize (W x) then
          (Op.not, [orTreeOutWire (inLen x + postOff (n x) (W x)) (W x)])
        else
          (Op.not, [detOutWire (inLen x) (n x) (W x) (W x - 1)]))
      encIn encGate Bs := by
  have hcf := coeffOff_inSpace hn hW
  have htr := treeOff_inSpace hn hW
  have hsg := signOff_inSpace hn hW
  have hps := postOff_inSpace hn hW
  have hsz := budget_comp_linear natSize hn
  have hme := matEntrySize_inSpace hn hW
  have hmm1 := matMulSize_inSpace (budget_natAdd hn (budget_const 1)) hW
  have hor := orTreeSize_inSpace hW
  have ho := budget_natAdd hin (budget_const 1)
  have hrem5 := budget_natSub hidx hcf
  have hkm5 := budget_natDiv hrem5 hme
  have hoff5 := budget_natMod hrem5 hme
  have hk5 := budget_natDiv hkm5 hn
  have hm5 := budget_natMod hkm5 hn
  have hbr5 := matEntryGateCode_inSpace
    (aW := fun x j l => vecWire (inLen x) (n x) (W x)
      ((idx x - coeffOff (n x) (W x)) / matEntrySize (n x) (W x) / n x)
      ((idx x - coeffOff (n x) (W x)) / matEntrySize (n x) (W x) % n x) (Nat.size (n x)) j l)
    (bW := fun x j l =>
      if (idx x - coeffOff (n x) (W x)) / matEntrySize (n x) (W x) / n x < j then
        negAWire (inLen x) (n x) (W x) j
          ((idx x - coeffOff (n x) (W x)) / matEntrySize (n x) (W x) / n x) l
      else zeroWire (inLen x))
    hin (budget_natAdd hin (coeffBlockOff_inSpace hn hW hk5 hm5)) hn hW
    (fun hj hl => vecWire_inSpace hin hn hW hk5 hm5 hsz hj hl)
    (fun hj hl => by
      simpa only [zeroWire, decide_eq_true_eq] using
        budget_ite (budget_natLt hk5 hj) (negAWire_inSpace hin hn hW hj hk5 hl) hin)
    hoff5
  have hrem6 := budget_natSub hidx htr
  have hm6 := budget_natDiv hrem6 hmm1
  have hoff6 := budget_natMod hrem6 hmm1
  have hc1 := budget_natMul (budget_const 2) hm6
  have hc2 := budget_natAdd hc1 (budget_const 1)
  have hbr6 := matMulGateCode_inSpace
    (aMat := fun x u v l => treeChildWire (inLen x) (n x) (W x)
      (2 * ((idx x - treeOff (n x) (W x)) / matMulSize (n x + 1) (W x))) u v l)
    (bMat := fun x u v l => treeChildWire (inLen x) (n x) (W x)
      (2 * ((idx x - treeOff (n x) (W x)) / matMulSize (n x + 1) (W x)) + 1) u v l)
    hin (treeNodeOff_inSpace hn hW hm6) (budget_natAdd hn (budget_const 1)) hW
    (fun hu hv hl => treeChildWire_inSpace hin hn hW hc1 hu hv hl)
    (fun hu hv hl => treeChildWire_inSpace hin hn hW hc2 hu hv hl) hoff6
  have hbr7 := negWordGateCode_inSpace
    (aW := fun x l => treeRootWire (inLen x) (n x) (W x) (n x) 0 l)
    hin ho (budget_natAdd hin hsg) hW
    (fun hl => treeRootWire_inSpace hin hn hW hn (budget_const 0) hl)
    (budget_natSub hidx hsg)
  have hbr8 := orTreeGateCode_inSpace
    (aW := fun x l => detOutWire (inLen x) (n x) (W x) l)
    (budget_natAdd hin hps) hW (fun hl => detOutWire_inSpace hin hn hW hl)
    (budget_natSub hidx hps)
  have hbr9 := unaryGate_inSpace .not (orTreeOutWire_inSpace (budget_natAdd hin hps) hW)
  have hbr10 := unaryGate_inSpace .not
    (detOutWire_inSpace hin hn hW (budget_natSub hW (budget_const 1)))
  simpa only [zeroWire, oneWire, decide_eq_true_eq] using
    budget_ite (budget_natLt hidx htr) hbr5
      (budget_ite (budget_natLt hidx hsg) hbr6
        (budget_ite (budget_natLt hidx hps) hbr7
          (budget_ite (budget_natLt hidx (budget_natAdd hps hor)) hbr8
            (budget_ite (budget_natEq hidx (budget_natAdd hps hor)) hbr9 hbr10))))

/-- Linear-workspace computability of `berkGateCode`. -/
theorem berkGateCode_inSpace {inLen n W idx : α → ℕ}
    {baseBitGate : α → ℕ → ℕ → ℕ → Op × List ℕ}
    (hin : ComputableInSpace inLen encIn encNat Bs) (hn : ComputableInSpace n encIn encNat Bs)
    (hW : ComputableInSpace W encIn encNat Bs) (hidx : ComputableInSpace idx encIn encNat Bs)
    (hbase : ComputableInSpace
      (fun x => baseBitGate x
        ((idx x - baseOff) / W x / n x) ((idx x - baseOff) / W x % n x) ((idx x - baseOff) % W x))
      encIn encGate Bs) :
    ComputableInSpace
      (fun x => berkGateCode (inLen x) (n x) (W x) (baseBitGate x) (idx x))
      encIn encGate Bs := by
  have hna := negAOff_inSpace hn hW
  have hsq := sqOff_inSpace hn hW
  have hvc := vecOff_inSpace hn hW
  have hcf := coeffOff_inSpace hn hW
  have hsz := budget_comp_linear natSize hn
  have hnw := negWordSize_inSpace hW
  have hme := matEntrySize_inSpace hn hW
  have hmm := matMulSize_inSpace hn hW
  have hvs := vecStepSize_inSpace hn hW
  have ho := budget_natAdd hin (budget_const 1)
  have hrem2 := budget_natSub hidx hna
  have hpair2 := budget_natDiv hrem2 hnw
  have hoff2 := budget_natMod hrem2 hnw
  have hbr2 := negWordGateCode_inSpace
    (aW := fun x l => matAWire (inLen x) (n x) (W x)
      ((idx x - negAOff (n x) (W x)) / negWordSize (W x) / n x)
      ((idx x - negAOff (n x) (W x)) / negWordSize (W x) % n x) l)
    hin ho (budget_natAdd (budget_natAdd hin hna) (budget_natMul hpair2 hnw)) hW
    (fun hl => matAWire_inSpace hin hn hW (budget_natDiv hpair2 hn) (budget_natMod hpair2 hn) hl)
    hoff2
  have hrem3 := budget_natSub hidx hsq
  have hblk3 := budget_natDiv hrem3 hmm
  have hoff3 := budget_natMod hrem3 hmm
  have hk3 := budget_natDiv hblk3 hsz
  have hs3 := budget_natMod hblk3 hsz
  have hbr3 := matMulGateCode_inSpace
    (aMat := fun x u v l => sqWire (inLen x) (n x) (W x)
      ((idx x - sqOff (n x) (W x)) / matMulSize (n x) (W x) / Nat.size (n x))
      ((idx x - sqOff (n x) (W x)) / matMulSize (n x) (W x) % Nat.size (n x)) u v l)
    (bMat := fun x u v l => sqWire (inLen x) (n x) (W x)
      ((idx x - sqOff (n x) (W x)) / matMulSize (n x) (W x) / Nat.size (n x))
      ((idx x - sqOff (n x) (W x)) / matMulSize (n x) (W x) % Nat.size (n x)) u v l)
    hin (sqBlockOff_inSpace hn hW hk3 hs3) hn hW
    (fun hu hv hl => sqWire_inSpace hin hn hW hk3 hs3 hu hv hl)
    (fun hu hv hl => sqWire_inSpace hin hn hW hk3 hs3 hu hv hl) hoff3
  have hrem4 := budget_natSub hidx hvc
  have hblk4 := budget_natDiv hrem4 hvs
  have hinB4 := budget_natMod hrem4 hvs
  have hkm4 := budget_natDiv hblk4 hsz
  have hs4 := budget_natMod hblk4 hsz
  have hk4 := budget_natDiv hkm4 hn
  have hm4 := budget_natMod hkm4 hn
  have hj4 := budget_natDiv hinB4 hme
  have hoff4 := budget_natMod hinB4 hme
  have hbit4 := bitAt_inSpace hm4 hs4
  have hbr4 := matEntryGateCode_inSpace
    (aW := fun x p l => vecWire (inLen x) (n x) (W x)
      ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) / Nat.size (n x) / n x)
      ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) / Nat.size (n x) % n x)
      ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) % Nat.size (n x)) p l)
    (bW := fun x p l =>
      if bitAt ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) / Nat.size (n x) % n x)
          ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) % Nat.size (n x)) then
        sqWire (inLen x) (n x) (W x)
          ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) / Nat.size (n x) / n x)
          ((idx x - vecOff (n x) (W x)) / vecStepSize (n x) (W x) % Nat.size (n x))
          p ((idx x - vecOff (n x) (W x)) % vecStepSize (n x) (W x) / matEntrySize (n x) (W x)) l
      else idWire (inLen x) p
        ((idx x - vecOff (n x) (W x)) % vecStepSize (n x) (W x) / matEntrySize (n x) (W x)) l)
    hin (budget_natAdd (budget_natAdd hin (vecBlockOff_inSpace hn hW hk4 hm4 hs4))
      (budget_natMul hj4 hme)) hn hW
    (fun hp hl => vecWire_inSpace hin hn hW hk4 hm4 hs4 hp hl)
    (fun hp hl => budget_ite hbit4 (sqWire_inSpace hin hn hW hk4 hs4 hp hj4 hl)
      (idWire_inSpace hin hp hj4 hl))
    hoff4
  simpa only [berkGateCode, zeroWire, oneWire, decide_eq_true_eq] using
    budget_ite (budget_natEq hidx (budget_const 0))
      (budget_const (encB := encGate) (Op.const false, []))
      (budget_ite (budget_natEq hidx (budget_const 1))
        (budget_const (encB := encGate) (Op.const true, []))
        (budget_ite (budget_natLt hidx hna) hbase
          (budget_ite (budget_natLt hidx hsq) hbr2
            (budget_ite (budget_natLt hidx hvc) hbr3
              (budget_ite (budget_natLt hidx hcf) hbr4
                (berkGateCode_hi_inSpace hin hn hW hidx))))))

/-- `intMatDim L` is computable in linear space `O((encNat L).length)` via `StoredCount.countWith`,
matching `InSpace.natSqrt`. -/
private theorem intMatDim_inSpace :
    ComputableInSpace intMatDim encNat encNat (fun L => (encNat L).length) := by
  let test : ℕ × ℕ → Bool := fun p => decide ((p.1 + 1) * (p.1 + 1) * (p.1 + 2) ≤ p.2)
  have hid : ComputableInSpace id encNat encNat (fun L => (encNat L).length) :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hp1 := budget_natSucc (fst encNat encNat)
  have hp2 := budget_natAdd (fst encNat encNat) (budget_const 2)
  have htest : ComputableInSpace test (encProd encNat encNat) encBool
      (fun p => (encNat p.1).length + (encNat p.2).length) :=
    (budget_natLe (budget_natMul (budget_natMul hp1 hp1) hp2) (snd encNat encNat)).weaken
      (.of_le_linear 2 2 fun p => by simp only [length_encProd]; omega)
  have hcount : ComputableInSpace (fun L => (List.range L).countP fun i => test (i, L))
      encNat encNat (fun L => (encNat L).length) :=
    (countWith hid htest).weaken (.of_le_linear 2 0 fun L => by
      have := Nat.log2_le_self (encNat L).length; omega)
  exact hcount.of_enc_eq fun _ => rfl

private theorem detWordWidth_inSpace {n b : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => detWordWidth (n x) (b x)) encIn encNat Bs :=
  budget_natAdd (budget_natMul hn
    (budget_natAdd hb (budget_comp_linear natSize (budget_natAdd hn (budget_const 1)))))
    (budget_const 2)

end SpaceCertificates

end CircuitCompiler

/-! ### Part 4: `L`-Uniform `NC²` Membership & `DSPACE((log₂ n)²)` Corollaries -/

section LogspaceUniformNC

private theorem stepIn_state_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1)
      WriterSpec.encStepIn encNat3 fun p => wBudget p.1 :=
  (ComputableInSpace.fst encNat3 encBool).weaken <| .of_le_linear 2 0 fun p => by
    simp only [length_encProd, encBool_apply, wBudget]
    enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]

private theorem stepIn_L_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
  fst' (snd' stepIn_state_inSpace)

private theorem stepIn_i_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.2)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
  snd' (snd' stepIn_state_inSpace)

private theorem fallbackGate_inSpace (emptyVal : Bool) :
    ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool =>
        (Op.const (if p.1.2.1 = 0 then emptyVal else false), ([] : List ℕ)))
      WriterSpec.encStepIn encGate fun p => wBudget p.1 := by
  have h0 := budget_ite (budget_natEq stepIn_L_inSpace (budget_const 0))
    (budget_const (encB := encGate) (Op.const emptyVal, []))
    (budget_const (encB := encGate) (Op.const false, []))
  exact h0.of_enc_eq fun p => congrArg encGate (by simp only [decide_eq_true_eq]; split_ifs <;> rfl)

private theorem eval_depth_const_singleton {L : ℕ} (fb : Bool) (x : BitString L) :
    evalW [(Op.const fb, [])] x L = fb ∧ depthW L [(Op.const fb, [])] L = 1 := by
  have hwf0 : Program.IsCodeFrom signature L 0 [(Op.const fb, [])] := isCodeFrom_const_list [fb]
  exact ⟨by simpa only [Nat.add_zero] using eval_gate_const (x := x) hwf0 (i := 0) rfl,
    by simpa only [Nat.add_zero] using depth_gate_const hwf0 (i := 0) rfl⟩

private theorem berkDepthBound_le_log_sq {L d W Kw : ℕ}
    (hd : d ≤ L + 1) (hW : W ≤ Kw * (L + 1) ^ 2 + Kw) :
    berkDepthBound d W ≤ 2000 * (Nat.size (2 * Kw + 4) + 4) * (Nat.log 2 L + 1) ^ 2 := by
  set lg := Nat.log 2 L + 1
  have hlg1 : 1 ≤ lg := Nat.succ_pos _
  have hL_lt : L + 1 ≤ 2 ^ lg := by
    by_cases hL0 : L = 0
    · subst hL0; decide
    · exact Nat.lt_pow_succ_log_self one_lt_two L
  have hsz_dim : Nat.size d ≤ lg + 2 := Nat.size_le.mpr <|
    calc d ≤ L + 1 := hd
      _ ≤ 2 ^ lg := hL_lt
      _ < 2 ^ (lg + 2) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hW_le : W ≤ (2 * Kw + 2) * (L + 1) ^ 2 := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L); nlinarith
  have hsz_nW : Nat.size ((d + 1) * W) ≤ Nat.size (2 * Kw + 4) + 3 * lg + 4 := by
    have h1' : (d + 1) * W ≤ 2 * (2 * Kw + 2) * (L + 1) ^ 3 :=
      calc (d + 1) * W ≤ (2 * (L + 1)) * ((2 * Kw + 2) * (L + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) hW_le
        _ = 2 * (2 * Kw + 2) * (L + 1) ^ 3 := by ring
    have h2' : 2 * (2 * Kw + 2) < 2 ^ (Nat.size (2 * Kw + 4) + 2) := by
      have := Nat.lt_size_self (2 * Kw + 4); rw [pow_add]; nlinarith
    have h3' : (L + 1) ^ 3 ≤ 2 ^ (3 * lg) :=
      calc (L + 1) ^ 3 ≤ (2 ^ lg) ^ 3 := Nat.pow_le_pow_left hL_lt 3
        _ = 2 ^ (3 * lg) := by rw [← pow_mul, mul_comm]
    refine Nat.size_le.mpr <|
      calc (d + 1) * W ≤ 2 * (2 * Kw + 2) * (L + 1) ^ 3 := h1'
        _ < 2 ^ (Nat.size (2 * Kw + 4) + 2) * 2 ^ (3 * lg) :=
            Nat.mul_lt_mul_of_lt_of_le' h2' h3' (Nat.pow_pos (Nat.succ_pos L))
        _ = 2 ^ (Nat.size (2 * Kw + 4) + 3 * lg + 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (Nat.size (2 * Kw + 4) + 3 * lg + 4) := Nat.pow_le_pow_right two_pos (by omega)
  have hsz_W : Nat.size W ≤ Nat.size (2 * Kw + 4) + 3 * lg + 4 :=
    (Nat.size_le_size (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hsz_nW
  set K := Nat.size (2 * Kw + 4) + 4
  have hK4 : 4 ≤ K := by dsimp only [K]; omega
  have hK_le : K ≤ K * lg := Nat.le_mul_of_pos_right K hlg1
  have hlg_le_Klg : lg ≤ K * lg := Nat.le_mul_of_pos_left lg (by omega)
  have h1_le_Klg : 1 ≤ K * lg := hlg1.trans hlg_le_Klg
  have hKlg_sq : K * lg ≤ K * lg ^ 2 :=
    Nat.mul_le_mul_left K (Nat.le_self_pow (by decide) lg)
  have hstep : 12 * Nat.size ((d + 1) * W) + 2 * Nat.size W + 8 ≤ 60 * K * lg := by
    have : 12 * Nat.size ((d + 1) * W) + 2 * Nat.size W + 8 ≤ 14 * K + 42 * lg + 8 := by
      dsimp only [K]; omega
    nlinarith
  have hmul : (3 * Nat.size d + 1) *
      (12 * Nat.size ((d + 1) * W) + 2 * Nat.size W + 8) ≤ 600 * K * lg ^ 2 :=
    calc (3 * Nat.size d + 1) * (12 * Nat.size ((d + 1) * W) + 2 * Nat.size W + 8)
        ≤ (10 * lg) * (60 * K * lg) := Nat.mul_le_mul (by omega) hstep
      _ = 600 * K * lg ^ 2 := by ring
  have htail : 6 * Nat.size W + 22 ≤ 50 * K * lg ^ 2 := by
    have : 6 * Nat.size W + 22 ≤ 6 * K + 18 * lg + 22 := by dsimp only [K]; omega
    nlinarith
  dsimp only [berkDepthBound]
  nlinarith

private theorem polynomiallyBounded_berkNumG {dim width : ℕ → ℕ} {valid : ℕ → Bool} {Kw : ℕ}
    (hdim_pos : ∀ L, valid L = true → 1 ≤ dim L)
    (hW_pos : ∀ L, valid L = true → 1 ≤ width L)
    (hdim_le : ∀ L, dim L ≤ L + 1)
    (hKw : ∀ L, width L ≤ Kw * (L + 1) ^ 2 + Kw) :
    PolynomiallyBounded fun L =>
      if valid L = true then berkTotalGates (dim L) (width L) else 1 := by
  have hdom : PolynomiallyBounded fun L => (500 * 32 * (2 * Kw + 2) ^ 2 + 10) * (L + 1) ^ 9 := by
    fun_prop
  refine hdom.mono_of_le fun L => ?_
  by_cases hv : valid L = true
  · rw [ite_eq_left hv]
    have htg := berkTotalGates_le (hdim_pos L hv) (hW_pos L hv)
    have hd1 : dim L + 1 ≤ 2 * (L + 1) := by have := hdim_le L; omega
    have hW1 : width L ≤ (2 * Kw + 2) * (L + 1) ^ 2 := by
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L)
      have := hKw L
      nlinarith
    calc berkTotalGates (dim L) (width L)
        ≤ 500 * (dim L + 1) ^ 5 * (width L) ^ 2 := htg
      _ ≤ 500 * (2 * (L + 1)) ^ 5 * ((2 * Kw + 2) * (L + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hd1 5))
            (Nat.pow_le_pow_left hW1 2)
      _ = 500 * 32 * (2 * Kw + 2) ^ 2 * (L + 1) ^ 9 := by ring
      _ ≤ (500 * 32 * (2 * Kw + 2) ^ 2 + 10) * (L + 1) ^ 9 :=
          Nat.mul_le_mul_right _ (by omega)
  · rw [ite_eq_right hv]
    exact (Nat.one_le_pow 9 _ (Nat.succ_pos L)).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Helper: build a single-output `LogspaceUniformNC 2` family from any logspace-computable slice
specification `(valid L, dim L, width L, baseBitGate L, outMode)` on length-`L` inputs. -/
private theorem mem_LogspaceUniformNC_two_of_berkSpec
    {Lang : Language Bool}
    (dim width : ℕ → ℕ) (valid : ℕ → Bool) (emptyVal : Bool)
    (baseBitGate : ℕ → ℕ → ℕ → ℕ → Op × List ℕ)
    (outSel : ℕ → ℕ → ℕ → ℕ)
    (hdim_pos : ∀ L, valid L = true → 1 ≤ dim L)
    (hW_pos : ∀ L, valid L = true → 1 ≤ width L)
    (hdim_le : ∀ L, dim L ≤ L + 1)
    (hW_poly : ∃ K : ℕ, ∀ L, width L ≤ K * (L + 1) ^ 2 + K)
    (hwf_base : ∀ L, valid L = true → BerkBaseWf L (dim L) (width L) (baseBitGate L))
    (hout_lt : ∀ L, valid L = true →
      outSel L (dim L) (width L) < L + berkTotalGates (dim L) (width L))
    (hout_depth : ∀ L, valid L = true →
      depthW L (berkGates L (dim L) (width L) (baseBitGate L)) (outSel L (dim L) (width L)) ≤
        berkDepthBound (dim L) (width L))
    (hdim_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => dim p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hW_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => width p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hval_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => valid p.1.2.1)
      WriterSpec.encStepIn encBool fun p => wBudget p.1)
    (hbase_sp : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool =>
        let L := p.1.2.1; let i := p.1.2.2; let n := dim L; let W := width L
        baseBitGate L ((i - baseOff) / W / n) ((i - baseOff) / W % n) ((i - baseOff) % W))
      WriterSpec.encStepIn encGate fun p => wBudget p.1)
    (hout_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool =>
        outSel p.1.2.1 (dim p.1.2.1) (width p.1.2.1))
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hsem : ∀ L (x : BitString L),
      (if valid L = true then
        evalW (berkGates L (dim L) (width L) (baseBitGate L)) x (outSel L (dim L) (width L))
      else if L = 0 then emptyVal else false) = Lang.slice L x) :
    Lang ∈ LogspaceUniformNC 2 := by
  let numG (L : ℕ) : ℕ := if valid L = true then berkTotalGates (dim L) (width L) else 1
  let gCode (L i : ℕ) : Op × List ℕ :=
    if valid L = true then berkGateCode L (dim L) (width L) (baseBitGate L) i
    else (Op.const (if L = 0 then emptyVal else false), [])
  let outW (L : ℕ) : ℕ := if valid L = true then outSel L (dim L) (width L) else L
  let C (L : ℕ) : Circuit signature L 1 :=
    (Circuit.ofCode L 1 ((List.range (numG L)).map (gCode L), [outW L])).get <| by
      rw [Circuit.isSome_ofCode_iff]
      by_cases hv : valid L = true
      · refine ⟨?_, rfl, fun w hw => ?_⟩
        · simpa only [numG, gCode, hv, ↓reduceIte, berkGates] using
            isCodeFrom_berkGates (hdim_pos L hv) (hW_pos L hv) (hwf_base L hv)
        · simp only [List.mem_singleton] at hw
          subst hw
          simp only [List.length_map, List.length_range, numG, outW, hv, ↓reduceIte]
          exact hout_lt L hv
      · have hvf : valid L = false := Bool.eq_false_iff.mpr hv
        refine ⟨?_, rfl, fun w hw => ?_⟩
        · simpa only [numG, gCode, hvf, Bool.false_eq_true, ↓reduceIte, List.range_one,
            List.map_singleton] using isCodeFrom_const_list (inLen := L)
              [if L = 0 then emptyVal else false]
        · simp only [List.mem_singleton] at hw
          subst hw
          simp only [List.length_map, List.length_range, numG, outW, hvf, Bool.false_eq_true,
            ↓reduceIte]
          omega
  have hcode (L : ℕ) : (C L).code = ((List.range (numG L)).map (gCode L), [outW L]) :=
    Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  obtain ⟨Kw, hKw⟩ := hW_poly
  have hpoly : PolynomiallyBounded numG :=
    polynomiallyBounded_berkNumG hdim_pos hW_pos hdim_le hKw
  have hnumG_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => numG p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 := by
    simpa only [numG, decide_eq_true_eq] using
      budget_ite hval_sp (berkTotalGates_inSpace hdim_sp hW_sp) (budget_const 1)
  have hgCode_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => gCode p.1.2.1 p.1.2.2)
      WriterSpec.encStepIn encGate fun p => wBudget p.1 := by
    simpa only [gCode, decide_eq_true_eq] using
      budget_ite hval_sp
        (berkGateCode_inSpace (baseBitGate := fun p => baseBitGate p.1.2.1)
          stepIn_L_inSpace hdim_sp hW_sp stepIn_i_inSpace hbase_sp)
        (fallbackGate_inSpace emptyVal)
  have houtW_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => outW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 := by
    simpa only [outW, decide_eq_true_eq] using budget_ite hval_sp hout_sp stepIn_L_inSpace
  have hgen :=
    computableInLogSpace_encCircuit C numG gCode outW hcode hpoly hnumG_sp hgCode_sp houtW_sp
  set C_dep := 2000 * (Nat.size (2 * Kw + 4) + 4)
  refine ⟨C, hgen, C_dep, fun L => ⟨fun x => ?_, ?_⟩⟩
  · funext j
    fin_cases j
    change (C L).eval interpretation x 0 = Lang.slice L x
    rw [Circuit.eval_eq_getD _ interpretation false x 0]
    have hout : ((C L).outputs 0).toNat = outW L := by
      have hc := congrArg Prod.snd (hcode L)
      simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
        and_true] at hc
      exact hc
    rw [hout, congrArg Prod.fst (hcode L)]
    by_cases hv : valid L = true
    · simp only [numG, gCode, outW, hv, ↓reduceIte]
      simpa only [hv, ↓reduceIte, berkGates] using hsem L x
    · have hvf : valid L = false := Bool.eq_false_iff.mpr hv
      simp only [numG, gCode, outW, hvf, Bool.false_eq_true, ↓reduceIte, List.range_one,
        List.map_singleton]
      change evalW [(Op.const (if L = 0 then emptyVal else false), [])] x L = Lang.slice L x
      rw [(eval_depth_const_singleton _ x).1]
      simpa only [hvf, Bool.false_eq_true, ↓reduceIte] using hsem L x
  · rw [← depthCode_code, hcode, depthCode]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
    by_cases hv : valid L = true
    · simp only [numG, gCode, outW, hv, ↓reduceIte]
      exact (hout_depth L hv).trans (berkDepthBound_le_log_sq (hdim_le L) (hKw L))
    · have hvf : valid L = false := Bool.eq_false_iff.mpr hv
      simp only [numG, gCode, outW, hvf, Bool.false_eq_true, ↓reduceIte, List.range_one,
        List.map_singleton]
      change depthW L [(Op.const (if L = 0 then emptyVal else false), [])] L ≤
        C_dep * (Nat.log 2 L + 1) ^ 2
      rw [(eval_depth_const_singleton _ (fun _ => false)).2]
      exact (Nat.one_le_pow 2 _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_left _ (by dsimp only [C_dep]; omega))

private theorem pos_of_sq_mul_eq {d s L : ℕ} (hL : 0 < L) (heq : d * d * s = L) : 1 ≤ d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  simp [hd0] at heq
  omega

private theorem berkDetPred_mem_LogspaceUniformNC_two
    (Lang : Language Bool) (dim bitW stride : ℕ → ℕ)
    (baseBitGate : ℕ → ℕ → ℕ → ℕ → Op × List ℕ)
    (decodeMat : ∀ L, List Bool → Matrix (Fin (dim L)) (Fin (dim L)) ℤ)
    (outSel : ℕ → ℕ → ℕ → ℕ) (P : ℤ → Prop) (emptyVal : Bool)
    (hLang : ∀ w : List Bool, w ∈ Lang ↔
      dim w.length * dim w.length * stride w.length = w.length ∧ P (decodeMat w.length w).det)
    (hP_one : P 1 ↔ emptyVal = true)
    (hdim0 : dim 0 = 0)
    (hdim_le : ∀ L, dim L ≤ L + 1)
    (hbitW_le : ∃ B : ℕ, ∀ L, bitW L ≤ L + B)
    (hwf_base : ∀ L, 0 < L → dim L * dim L * stride L = L →
      BerkBaseWf L (dim L) (detWordWidth (dim L) (bitW L)) (baseBitGate L))
    (hout_lt : ∀ L n W, 1 ≤ n → 1 ≤ W → outSel L n W < L + berkTotalGates n W)
    (hout_depth : ∀ L n W bg, 1 ≤ n → 1 ≤ W → BerkBaseWf L n W bg →
      depthW L (berkGates L n W bg) (outSel L n W) ≤ berkDepthBound n W)
    (hout_eval : ∀ L n W bg, 1 ≤ n → 1 ≤ W → BerkBaseWf L n W bg → ∀ x : BitString L,
      evalW (berkGates L n W bg) x (outSel L n W) = true ↔
        P (signedVal (fun l => evalW (berkGates L n W bg) x (detOutWire L n W l)) W))
    (hdim_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => dim p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hbitW_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => bitW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hstride_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => stride p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hbase_body : ∀ {u v l : (ℕ × ℕ × ℕ) × Bool → ℕ},
      ComputableInSpace u WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
      ComputableInSpace v WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
      ComputableInSpace l WriterSpec.encStepIn encNat (fun p => wBudget p.1) →
      ComputableInSpace (fun p => baseBitGate p.1.2.1 (u p) (v p) (l p))
        WriterSpec.encStepIn encGate fun p => wBudget p.1)
    (hout_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool =>
        outSel p.1.2.1 (dim p.1.2.1) (detWordWidth (dim p.1.2.1) (bitW p.1.2.1)))
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hdet_eval : ∀ L, 0 < L → dim L * dim L * stride L = L → ∀ x : BitString L,
      signedVal (fun l => evalW (berkGates L (dim L) (detWordWidth (dim L) (bitW L))
          (baseBitGate L)) x (detOutWire L (dim L) (detWordWidth (dim L) (bitW L)) l))
        (detWordWidth (dim L) (bitW L)) = (decodeMat L (List.ofFn x)).det) :
    Lang ∈ LogspaceUniformNC 2 := by
  obtain ⟨Bw, hBw⟩ := hbitW_le
  let width (L : ℕ) : ℕ := detWordWidth (dim L) (bitW L)
  let valid (L : ℕ) : Bool := decide (0 < L ∧ dim L * dim L * stride L = L)
  have hW_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => width p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    detWordWidth_inSpace hdim_sp hbitW_sp
  have hval_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => valid p.1.2.1)
      WriterSpec.encStepIn encBool fun p => wBudget p.1 :=
    budget_boolAnd (budget_natLt (budget_const 0) stepIn_L_inSpace)
      (budget_natEq (budget_natMul (budget_natMul hdim_sp hdim_sp) hstride_sp) stepIn_L_inSpace)
  have hbase_sp : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool =>
        let L := p.1.2.1
        let i := p.1.2.2
        let n := dim L
        let W := width L
        baseBitGate L ((i - baseOff) / W / n) ((i - baseOff) / W % n) ((i - baseOff) % W))
      WriterSpec.encStepIn encGate fun p => wBudget p.1 := by
    have hrem := budget_natSub stepIn_i_inSpace (budget_const baseOff)
    have hpair := budget_natDiv hrem hW_sp
    exact hbase_body (budget_natDiv hpair hdim_sp) (budget_natMod hpair hdim_sp)
      (budget_natMod hrem hW_sp)
  have hdim_pos : ∀ L, valid L = true → 1 ≤ dim L := fun L hv => by
    simp only [valid, decide_eq_true_eq] at hv
    exact pos_of_sq_mul_eq hv.1 hv.2
  have hW_pos : ∀ L, valid L = true → 1 ≤ width L := fun L _ =>
    Nat.le_of_succ_le (two_le_detWordWidth (dim L) (bitW L))
  have hW_poly : ∃ K : ℕ, ∀ L, width L ≤ K * (L + 1) ^ 2 + K := ⟨Bw + 4, fun L => by
    have h1 := hdim_le L
    have h2 := hBw L
    have h3 : Nat.size (dim L + 1) ≤ L + 2 := (Nat.size_le_self _).trans (by omega)
    have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
    dsimp only [width, detWordWidth]
    nlinarith⟩
  refine mem_LogspaceUniformNC_two_of_berkSpec dim width valid emptyVal baseBitGate outSel
    hdim_pos hW_pos hdim_le hW_poly
    (fun L hv => by
      simp only [valid, decide_eq_true_eq] at hv
      exact hwf_base L hv.1 hv.2)
    (fun L hv => hout_lt L (dim L) (width L) (hdim_pos L hv) (hW_pos L hv))
    (fun L hv => hout_depth L (dim L) (width L) (baseBitGate L) (hdim_pos L hv) (hW_pos L hv)
      (by
        simp only [valid, decide_eq_true_eq] at hv
        exact hwf_base L hv.1 hv.2))
    hdim_sp hW_sp hval_sp hbase_sp hout_sp fun L x => ?_
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  have hmem_iff (w : List Bool) (M : ℕ) (hM : w.length = M) :
      w ∈ Lang ↔ dim M * dim M * stride M = M ∧ P (decodeMat M w).det := by
    subst hM
    exact hLang w
  have hmem := hmem_iff (List.ofFn x) L List.length_ofFn
  by_cases hv : valid L = true
  · rw [ite_eq_left hv]
    have h1 := hdim_pos L hv
    simp only [valid, decide_eq_true_eq] at hv
    rw [hout_eval L (dim L) (width L) (baseBitGate L) h1 (hW_pos L (by simp [valid, hv]))
        (hwf_base L hv.1 hv.2) x, hdet_eval L hv.1 hv.2 x, hmem]
    simp only [hv.2, true_and]
  · rw [ite_eq_right hv]
    simp only [valid, decide_eq_true_eq, not_and_or, not_lt, Nat.le_zero] at hv
    rcases hv with rfl | hne
    · have : IsEmpty (Fin (dim 0)) := by
        rw [hdim0]
        infer_instance
      simp only [↓reduceIte, hmem, hdim0, Nat.zero_mul, true_and, Matrix.det_isEmpty, hP_one]
    · have hL0 : L ≠ 0 := fun h => hne (by simp [h, hdim0])
      simp only [hL0, ↓reduceIte, Bool.false_eq_true, false_iff, hmem]
      exact fun hm => hne hm.1

private theorem detZeroOut_eval {L n W : ℕ} {bg : ℕ → ℕ → ℕ → Op × List ℕ}
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hwf : BerkBaseWf L n W bg) (x : BitString L) :
    evalW (berkGates L n W bg) x (detZeroOutWire L n W) = true ↔
      signedVal (fun l => evalW (berkGates L n W bg) x (detOutWire L n W l)) W = 0 := by
  rw [(eval_berkGates_det_zmod hn hW hwf x).2.1, ← signedVal_eq_zero_iff _ hW]

/-! #### 4.1 Boolean `{0, 1}` matrix languages in `LogspaceUniformNC 2` -/

private def boolBaseBitGate (L u v l : ℕ) : Op × List ℕ :=
  let n := Nat.sqrt L
  if l = 0 then (Op.or, [u * n + v, u * n + v]) else (Op.const false, [])

private theorem berkBaseWf_bool {L : ℕ} (hsq : Nat.sqrt L * Nat.sqrt L = L) :
    BerkBaseWf L (Nat.sqrt L) (detWordWidth (Nat.sqrt L) 1) (boolBaseBitGate L) := by
  intro u hu v hv' l _
  dsimp only [boolBaseBitGate]
  split_ifs
  · refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> nlinarith [hsq]
  · exact ⟨rfl, fun _ h => by cases h⟩

private theorem eval_berkGates_boolMat_det {L : ℕ} (hL : 0 < L)
    (hsq : Nat.sqrt L * Nat.sqrt L = L) (x : BitString L) :
    let n := Nat.sqrt L
    let W := detWordWidth n 1
    signedVal (fun l => evalW (berkGates L n W (boolBaseBitGate L)) x
      (detOutWire L n W l)) W = (decodeBoolMat n (List.ofFn x)).det := by
  intro n W
  have h1 : 1 ≤ n := Nat.sqrt_pos.mpr hL
  have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth n 1)
  have hdet_z := (eval_berkGates_det_zmod h1 hW (berkBaseWf_bool hsq) x).1
  change (wordVal (fun l => evalW (berkGates L n W (boolBaseBitGate L)) x
      (detOutWire L n W l)) W : ZMod (2 ^ W)) =
    (Matrix.of fun u v : Fin n =>
      (wordVal (fun l => baseGateEval x (boolBaseBitGate L u.val v.val l)) W :
        ZMod (2 ^ W))).det at hdet_z
  set A_int := decodeBoolMat n (List.ofFn x)
  have hA_bd : ∀ u v : Fin n, |A_int u v| ≤ (2 ^ 1 : ℕ) := fun u v => by
    dsimp only [A_int, decodeBoolMat, Matrix.of_apply]; split_ifs <;> norm_num
  have hmat_eq : (Matrix.of fun u v : Fin n =>
      (wordVal (fun l => baseGateEval x (boolBaseBitGate L u.val v.val l)) W : ZMod (2 ^ W))) =
      A_int.map (Int.castRingHom (ZMod (2 ^ W))) := by
    refine Matrix.ext fun u v => ?_
    simp only [Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom, A_int, decodeBoolMat]
    have hcongr : ∀ l < W, baseGateEval x (boolBaseBitGate L u.val v.val l) =
        if l = 0 then (List.ofFn x).getD (u.val * n + v.val) false else false := fun l _ => by
      by_cases hl : l = 0
      · subst hl; rw [ite_eq_left rfl, boolBaseBitGate, ite_eq_left rfl]; exact baseGateEval_buf x _
      · rw [ite_eq_right hl, boolBaseBitGate, ite_eq_right hl]; rfl
    rw [wordVal_congr hcongr]
    cases (List.ofFn x).getD (u.val * n + v.val) false
    · have h0 : wordVal (fun l => if l = 0 then false else false) W = 0 :=
        (wordVal_congr fun _ _ => by simp).trans (wordVal_false _)
      simp only [h0, Nat.cast_zero, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
    · have h1' : wordVal (fun l => if l = 0 then true else false) W = 1 :=
        (wordVal_congr fun l _ => by by_cases hl : l = 0 <;> simp [hl]).trans
          (wordVal_one_at_zero hW)
      simp only [h1', Nat.cast_one, ↓reduceIte, Int.cast_one]
  rw [hmat_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet_z
  exact signedVal_eq_of_zmod_eq hW (abs_det_lt_two_pow_detWordWidth hA_bd)
    (by simpa only [Int.coe_castRingHom] using hdet_z)

private theorem boolMat_LogspaceUniformNC_helper (isZero : Bool) :
    (if isZero then boolMatDetZero else boolMatDetOdd) ∈ LogspaceUniformNC 2 := by
  have hdim_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => Nat.sqrt p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    budget_comp_linear natSqrt stepIn_L_inSpace
  have hW_sp := detWordWidth_inSpace hdim_sp (budget_const 1)
  refine berkDetPred_mem_LogspaceUniformNC_two _ Nat.sqrt (fun _ => 1) (fun _ => 1) boolBaseBitGate
    (fun L w => decodeBoolMat (Nat.sqrt L) w)
    (fun L n W => if isZero then detZeroOutWire L n W else detOddOutWire L n W)
    (fun d => if isZero then d = 0 else d % 2 ≠ 0) (!isZero)
    (fun _ => by cases isZero <;> simp only [Nat.mul_one, ↓reduceIte, Bool.false_eq_true] <;>
      exact Iff.rfl)
    (by cases isZero <;> decide) Nat.sqrt_zero
    (fun L => (Nat.sqrt_le_self L).trans (Nat.le_succ L)) ⟨1, fun _ => Nat.le_add_left 1 _⟩
    (fun _ _ heq => berkBaseWf_bool (by simpa only [Nat.mul_one] using heq))
    (fun L n W hn hW => by
      cases isZero
      · have h := detOutWire_lt_postOff (inLen := L) hn hW
        simp only [Bool.false_eq_true, ↓reduceIte, detOddOutWire, berkTotalGates]; omega
      · simp only [↓reduceIte, detZeroOutWire, berkTotalGates]; omega)
    (fun L n W bg hn hW hwf => by
      have hd := depth_berkGates_outputs_le hn hW hwf
      cases isZero
      · exact hd.1 0 hW
      · exact hd.2.1)
    (fun L n W bg hn hW hwf x => by
      cases isZero
      · simpa only [Bool.false_eq_true, ↓reduceIte, detOddOutWire] using
          (signedVal_mod_two_ne_zero_iff
            (fun l => evalW (berkGates L n W bg) x (detOutWire L n W l)) hW).symm
      · exact detZeroOut_eval hn hW hwf x)
    hdim_sp (budget_const 1) (budget_const 1)
    (fun hu hv hl => by
      have hw := budget_natAdd (budget_natMul hu hdim_sp) hv
      simpa only [boolBaseBitGate, decide_eq_true_eq] using
        budget_ite (budget_natEq hl (budget_const 0)) (binaryGate_inSpace .or hw hw)
          (budget_const (encB := encGate) (Op.const false, [])))
    (by
      cases isZero
      · exact detOutWire_inSpace stepIn_L_inSpace hdim_sp hW_sp (budget_const 0)
      · exact detZeroOutWire_inSpace stepIn_L_inSpace hdim_sp hW_sp)
    (fun _ hL heq x => eval_berkGates_boolMat_det hL (by simpa only [Nat.mul_one] using heq) x)

/-- **Boolean `{0, 1}` matrix singularity lies in `L`-uniform `NC²`** [Berkowitz1984]. -/
theorem boolMatDetZero_mem_LogspaceUniformNC_two : boolMatDetZero ∈ LogspaceUniformNC 2 := by
  simpa only [↓reduceIte] using boolMat_LogspaceUniformNC_helper true

/-- **Boolean `{0, 1}` matrix determinant parity lies in `L`-uniform `NC²`** [Berkowitz1984]. -/
theorem boolMatDetOdd_mem_LogspaceUniformNC_two : boolMatDetOdd ∈ LogspaceUniformNC 2 := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using boolMat_LogspaceUniformNC_helper false

/-! #### 4.2 Signed `b`-bit and full `n`-bit integer matrix languages in `LogspaceUniformNC 2` -/

private theorem signedMat_LogspaceUniformNC_helper (Lang : Language Bool) (dim : ℕ → ℕ)
    (bitW : ℕ → ℕ) (isZero : Bool)
    (hLang : ∀ w : List Bool, w ∈ Lang ↔
      let n := dim w.length
      let b := bitW w.length
      n * n * (b + 1) = w.length ∧
      if isZero then (decodeSignedMat n b w).det = 0 else 0 ≤ (decodeSignedMat n b w).det)
    (hdim_le : ∀ L, dim L ≤ L + 1)
    (hbitW_le : ∃ B : ℕ, ∀ L, bitW L ≤ L + B)
    (hdim_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => dim p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hbitW_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => bitW p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1)
    (hdim0 : dim 0 = 0) :
    Lang ∈ LogspaceUniformNC 2 := by
  have hW_sp := detWordWidth_inSpace hdim_sp hbitW_sp
  refine berkDetPred_mem_LogspaceUniformNC_two Lang dim bitW (fun L => bitW L + 1)
    (fun L u v l => signedBaseBitGate (dim L) (bitW L) u v l)
    (fun L w => decodeSignedMat (dim L) (bitW L) w)
    (fun L n W => if isZero then detZeroOutWire L n W else detNonnegOutWire L n W)
    (fun d => if isZero then d = 0 else 0 ≤ d) (!isZero)
    hLang (by cases isZero <;> decide) hdim0 hdim_le hbitW_le
    (fun L _ heq => by have h := berkBaseWf_signed (dim L) (bitW L); rwa [heq] at h)
    (fun _ _ _ _ _ => by
      cases isZero
      · simp only [Bool.false_eq_true, ↓reduceIte, detNonnegOutWire, berkTotalGates]; omega
      · simp only [↓reduceIte, detZeroOutWire, berkTotalGates]; omega)
    (fun L n W bg hn hW hwf => by
      have hd := depth_berkGates_outputs_le hn hW hwf
      cases isZero
      · exact hd.2.2
      · exact hd.2.1)
    (fun L n W bg hn hW hwf x => by
      cases isZero
      · simp only [Bool.false_eq_true, ↓reduceIte, (eval_berkGates_det_zmod hn hW hwf x).2.2]
        exact (signedVal_nonneg_iff
          (fun l => evalW (berkGates L n W bg) x (detOutWire L n W l)) hW).symm
      · exact detZeroOut_eval hn hW hwf x)
    hdim_sp hbitW_sp (budget_natAdd hbitW_sp (budget_const 1))
    (fun hu hv hl => by
      have hw := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hu hdim_sp) hv)
        (budget_natAdd hbitW_sp (budget_const 1))) (budget_natMin hl hbitW_sp)
      simpa only [signedBaseBitGate] using binaryGate_inSpace .or hw hw)
    (by
      cases isZero
      · exact detNonnegOutWire_inSpace stepIn_L_inSpace hdim_sp hW_sp
      · exact detZeroOutWire_inSpace stepIn_L_inSpace hdim_sp hW_sp)
    (fun _ hL heq x => eval_berkGates_signedMat_det (pos_of_sq_mul_eq hL heq) heq x)

private theorem signedMatDet_mem_LogspaceUniformNC_two_aux (b : ℕ) (isZero : Bool) :
    (if isZero then signedMatDetZero b else signedMatDetNonneg b) ∈ LogspaceUniformNC 2 :=
  signedMat_LogspaceUniformNC_helper _ (fun L => Nat.sqrt (L / (b + 1))) (fun _ => b) isZero
    (fun _ => by cases isZero <;> exact Iff.rfl)
    (fun _ => ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)).trans (Nat.le_succ _))
    ⟨b, fun _ => Nat.le_add_left b _⟩
    (budget_comp_linear natSqrt (budget_natDiv stepIn_L_inSpace (budget_const (b + 1))))
    (budget_const b) (by simp)

/-- **Fixed-width `b`-bit signed integer matrix singularity lies in `L`-uniform `NC²`**
[Berkowitz1984]. -/
theorem signedMatDetZero_mem_LogspaceUniformNC_two (b : ℕ) :
    signedMatDetZero b ∈ LogspaceUniformNC 2 :=
  signedMatDet_mem_LogspaceUniformNC_two_aux b true

/-- **Fixed-width `b`-bit signed integer matrix determinant sign lies in `L`-uniform `NC²`**
[Berkowitz1984]. -/
theorem signedMatDetNonneg_mem_LogspaceUniformNC_two (b : ℕ) :
    signedMatDetNonneg b ∈ LogspaceUniformNC 2 :=
  signedMatDet_mem_LogspaceUniformNC_two_aux b false

private theorem intMatDet_mem_LogspaceUniformNC_two_aux (isZero : Bool) :
    (if isZero then intMatDetZero else intMatDetNonneg) ∈ LogspaceUniformNC 2 := by
  have hdim_le (L : ℕ) : intMatDim L ≤ L + 1 := by
    have : intMatDim L ≤ (List.range L).length := List.countP_le_length
    rw [List.length_range] at this; omega
  have hdim_sp := budget_comp_linear intMatDim_inSpace stepIn_L_inSpace
  exact signedMat_LogspaceUniformNC_helper _ intMatDim intMatDim isZero
    (fun _ => by cases isZero <;> exact Iff.rfl) hdim_le ⟨1, hdim_le⟩ hdim_sp hdim_sp rfl

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix singularity lies in
`L`-uniform `NC²`** [Berkowitz1984]. -/
theorem intMatDetZero_mem_LogspaceUniformNC_two : intMatDetZero ∈ LogspaceUniformNC 2 :=
  intMatDet_mem_LogspaceUniformNC_two_aux true

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix determinant sign lies in
`L`-uniform `NC²`** [Berkowitz1984]. -/
theorem intMatDetNonneg_mem_LogspaceUniformNC_two : intMatDetNonneg ∈ LogspaceUniformNC 2 :=
  intMatDet_mem_LogspaceUniformNC_two_aux false

/-- **Signed integer matrix singularity lies in `DSPACE((log₂ n)²)`** (Borodin simulation). -/
theorem intMatDetZero_mem_DSPACE_log2_sq :
    (intMatDetZero : Set (List Bool)) ∈ DSPACE encBits (fun n => Nat.log2 n ^ 2) :=
  LogspaceUniformNC_subset_DSPACE_log2_pow (by decide : 1 ≤ 2)
    intMatDetZero_mem_LogspaceUniformNC_two

end LogspaceUniformNC

/-! ### Part 5: `NL`-Hardness of Integer Matrix Singularity via Layered Adjugate Cofactor -/

section NLHardness

open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Instr
  _root_.Turing.CounterProgram.Expr

/-- Adjacency matrix of the `I.n`-layer DAG of an `STCONInstance` `I` on `I.n * I.n` vertices,
indexed by `r = ℓ * I.n + u` (`0 ≤ ℓ < I.n`, `0 ≤ u < I.n`). Edges advance one layer and either
wait (`u = v`) or follow a directed arc `I.adj u v = true`. -/
@[expose] def layeredAdjMat (I : STCONInstance) :
    Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ :=
  Matrix.of fun r c =>
    if c.val / I.n = r.val / I.n + 1 ∧
      (r.val % I.n = c.val % I.n ∨
        I.adj ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true)
    then 1 else 0

/-- Source index `(0, I.s)` lies within `I.n * I.n`. -/
theorem layeredSrc_lt (I : STCONInstance) : I.s.val < I.n * I.n := by
  have := I.s.isLt
  have := I.n_pos
  nlinarith

/-- Target index `(I.n - 1, I.t)` lies within `I.n * I.n`. -/
theorem layeredTgt_lt (I : STCONInstance) : (I.n - 1) * I.n + I.t.val < I.n * I.n := by
  have := I.t.isLt
  have hn := I.n_pos
  have h1 : (I.n - 1) * I.n + I.n = I.n * I.n := by
    rw [show (I.n - 1) * I.n + I.n = (I.n - 1 + 1) * I.n by rw [Nat.add_mul, Nat.one_mul],
      Nat.sub_add_cancel hn]
  omega

/-- **Rank-1 cofactor matrix for `STCON`**: replaces the target row `(I.n - 1, I.t)` of
`1 - layeredAdjMat I` with the source unit row `Pi.single (0, I.s) 1`. Its entries lie in
`{-1, 0, 1}` and its determinant equals the number of directed walks from `(0, I.s)` to
`(I.n - 1, I.t)` in the layered DAG, hence `det = 0 ↔ I ∉ STCON`. -/
@[expose] def stconToDetMatrix (I : STCONInstance) :
    Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ :=
  Matrix.updateRow (1 - layeredAdjMat I)
    ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
    (Pi.single ⟨I.s.val, layeredSrc_lt I⟩ 1)

private theorem layeredAdjMat_nonneg (I : STCONInstance) (r c : Fin (I.n * I.n)) :
    0 ≤ layeredAdjMat I r c := by
  dsimp only [layeredAdjMat, Matrix.of_apply]
  split_ifs <;> norm_num

private theorem layeredAdjMat_pow_nonneg (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)), 0 ≤ (layeredAdjMat I ^ d) r c := by
  intro d
  induction d with
  | zero =>
    intro r c
    by_cases h : r = c
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ d ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih r k) (layeredAdjMat_nonneg I k c)

private theorem layeredAdjMat_pow_layer (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)),
      (layeredAdjMat I ^ d) r c ≠ 0 → c.val / I.n = r.val / I.n + d := by
  intro d
  induction d with
  | zero =>
    intro r c hne
    by_cases h : r = c
    · subst h; omega
    · simp [Matrix.one_apply_ne h] at hne
  | succ d ih =>
    intro r c hne
    rw [pow_succ, Matrix.mul_apply] at hne
    have hex : ∃ k : Fin (I.n * I.n), (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero fun k _ => hall k)
    obtain ⟨k, hk⟩ := hex
    have h1 : (layeredAdjMat I ^ d) r k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : layeredAdjMat I k c ≠ 0 := right_ne_zero_of_mul hk
    have hl1 := ih r k h1
    dsimp only [layeredAdjMat, Matrix.of_apply] at h2
    have hl2 : c.val / I.n = k.val / I.n + 1 := by
      by_contra hne'
      simp [hne'] at h2
    omega

private theorem layeredAdjMat_pow_n_eq_zero (I : STCONInstance) :
    layeredAdjMat I ^ I.n = 0 := by
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.zero_apply]
  by_contra hne
  have hl := layeredAdjMat_pow_layer I I.n r c hne
  have hc : c.val / I.n < I.n := Nat.div_lt_of_lt_mul c.isLt
  exact (Nat.le_add_left I.n (r.val / I.n)).not_gt (hl ▸ hc)

private theorem layeredAdjMat_pow_pos_iff (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)),
      0 < (layeredAdjMat I ^ d) r c ↔
        c.val / I.n = r.val / I.n + d ∧
        Relation.RelatesInSteps (Relation.ReflGen I.Adj)
          ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ d := by
  intro d
  induction d with
  | zero =>
    intro r c
    simp only [pow_zero, Nat.add_zero]
    constructor
    · intro hpos
      by_cases hrc : r = c
      · subst hrc; exact ⟨rfl, .refl _⟩
      · simp [Matrix.one_apply_ne hrc] at hpos
    · rintro ⟨hdiv, hrel⟩
      have hmod_fin : (⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) =
          ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ := by
        generalize ha : (⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = a at hrel
        generalize hb : (⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = b at hrel
        cases hrel; rfl
      have hval : r.val = c.val := by
        have hr := Nat.div_add_mod r.val I.n
        have hc := Nat.div_add_mod c.val I.n
        have hm : r.val % I.n = c.val % I.n := by simpa only [Fin.mk.injEq] using hmod_fin
        rw [← hr, ← hc, hdiv, hm]
      have hrc : r = c := Fin.ext hval
      subst hrc; simp
  | succ d ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply, Relation.RelatesInSteps.succ_iff]
    have hsum_pos :
        0 < ∑ k : Fin (I.n * I.n), (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ↔
          ∃ k : Fin (I.n * I.n), 0 < (layeredAdjMat I ^ d) r k ∧ 0 < layeredAdjMat I k c := by
      constructor
      · intro hpos
        by_contra hall
        push Not at hall
        have hle : ∑ k : Fin (I.n * I.n), (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ≤ 0 := by
          refine Finset.sum_nonpos fun k _ => ?_
          have h1 := layeredAdjMat_pow_nonneg I d r k
          have h2 := layeredAdjMat_nonneg I k c
          by_cases hp : 0 < (layeredAdjMat I ^ d) r k
          · have hle2 : layeredAdjMat I k c ≤ 0 := hall k hp
            have h0 : layeredAdjMat I k c = 0 := le_antisymm hle2 h2
            rw [h0, mul_zero]
          · have h0 : (layeredAdjMat I ^ d) r k = 0 := by omega
            rw [h0, zero_mul]
        omega
      · rintro ⟨k, h1, h2⟩
        have hsingle : (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ≤
            ∑ j : Fin (I.n * I.n), (layeredAdjMat I ^ d) r j * layeredAdjMat I j c :=
          Finset.single_le_sum (fun j _ =>
            mul_nonneg (layeredAdjMat_pow_nonneg I d r j) (layeredAdjMat_nonneg I j c))
            (Finset.mem_univ k)
        exact (mul_pos h1 h2).trans_le hsingle
    rw [hsum_pos]
    constructor
    · rintro ⟨k, h1, h2⟩
      obtain ⟨hdiv1, hrel1⟩ := (ih r k).mp h1
      dsimp only [layeredAdjMat, Matrix.of_apply] at h2
      have hcond : c.val / I.n = k.val / I.n + 1 ∧
          (k.val % I.n = c.val % I.n ∨
            I.adj ⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩
              ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true) := by
        by_contra hc; simp [hc] at h2
      refine ⟨by omega, ⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩, hrel1, ?_⟩
      rcases hcond.2 with heq | hadj
      · have hfeq : (⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) =
            ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ := Fin.ext heq
        rw [hfeq]
      · exact .single hadj
    · rintro ⟨hdiv, b, hrel1, hstep⟩
      have hc_div : c.val / I.n < I.n := Nat.div_lt_of_lt_mul c.isLt
      have hk_lt : (r.val / I.n + d) * I.n + b.val < I.n * I.n := by
        have hb := b.isLt
        have h1 : (r.val / I.n + d + 1) * I.n ≤ I.n * I.n :=
          Nat.mul_le_mul_right I.n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      let k : Fin (I.n * I.n) := ⟨(r.val / I.n + d) * I.n + b.val, hk_lt⟩
      have hk_div : k.val / I.n = r.val / I.n + d := Nat.mul_add_div_of_lt _ b.isLt
      have hk_mod : k.val % I.n = b.val := Nat.mul_add_mod_of_lt b.isLt
      refine ⟨k, (ih r k).mpr ⟨hk_div, ?_⟩, ?_⟩
      · have hkb : (⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = b := Fin.ext hk_mod
        rwa [hkb]
      · dsimp only [layeredAdjMat, Matrix.of_apply]
        have hcond : c.val / I.n = k.val / I.n + 1 ∧
            (k.val % I.n = c.val % I.n ∨
              I.adj ⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩
                ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true) := by
          refine ⟨by omega, ?_⟩
          cases hstep with
          | refl => exact Or.inl hk_mod
          | single hadj =>
            right
            have hkb : (⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = b := Fin.ext hk_mod
            rwa [hkb]
        rw [ite_eq_left hcond]; norm_num

private theorem det_one_sub_layeredAdjMat (I : STCONInstance) :
    (1 - layeredAdjMat I).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (I.n * I.n)))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, layeredAdjMat, Matrix.of_apply]
    rw [ite_eq_right (by omega), sub_zero]
  · intro σ _ hne
    have hex : ∃ i : Fin (I.n * I.n), i.val < (σ i).val := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin (I.n * I.n), (σ i).val = ∑ i : Fin (I.n * I.n), i.val :=
        Equiv.sum_comp σ Fin.val
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin (I.n * I.n))), (σ i).val = i.val :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp hsum
      exact hne (Equiv.ext fun i => Fin.ext (heq i (Finset.mem_univ i)))
    obtain ⟨i, hi⟩ := hex
    have hzero : (1 - layeredAdjMat I) (σ i) i = 0 := by
      have hne_i : σ i ≠ i := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      have hdiv_le : i.val / I.n ≤ (σ i).val / I.n := Nat.div_le_div_right hi.le
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hne_i, layeredAdjMat, Matrix.of_apply]
      rw [ite_eq_right (by omega), sub_zero]
    have hprod : ∏ j : Fin (I.n * I.n), (1 - layeredAdjMat I) (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact layered path-count determinant identity**: `(stconToDetMatrix I).det` equals the
`(0, I.s) → (I.n - 1, I.t)` entry of `(layeredAdjMat I) ^ (I.n - 1)`. -/
theorem det_stconToDetMatrix_eq (I : STCONInstance) :
    (stconToDetMatrix I).det =
      ((layeredAdjMat I) ^ (I.n - 1))
        ⟨I.s.val, layeredSrc_lt I⟩ ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩ := by
  let B := layeredAdjMat I
  let S : Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ := ∑ d ∈ Finset.range I.n, B ^ d
  have hS_mul : S * (1 - B) = 1 := by
    dsimp only [S]
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hshift : ∑ d ∈ Finset.range I.n, B ^ d * B = ∑ d ∈ Finset.range I.n, B ^ (d + 1) :=
      Finset.sum_congr rfl fun d _ => (pow_succ B d).symm
    rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun d => B ^ d) I.n,
      pow_zero, layeredAdjMat_pow_n_eq_zero I, sub_zero]
  have hadj : Matrix.adjugate (1 - B) = S := by
    calc Matrix.adjugate (1 - B)
        = 1 * Matrix.adjugate (1 - B) := (Matrix.one_mul _).symm
      _ = (S * (1 - B)) * Matrix.adjugate (1 - B) := by rw [hS_mul]
      _ = S * ((1 - B) * Matrix.adjugate (1 - B)) := Matrix.mul_assoc ..
      _ = S * ((1 - B).det • (1 : Matrix _ _ ℤ)) := by rw [Matrix.mul_adjugate]
      _ = S := by rw [det_one_sub_layeredAdjMat I, one_smul, Matrix.mul_one]
  let src : Fin (I.n * I.n) := ⟨I.s.val, layeredSrc_lt I⟩
  let tgt : Fin (I.n * I.n) := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  have hdet : (stconToDetMatrix I).det = S src tgt := by
    rw [← hadj, Matrix.adjugate_apply]; rfl
  rw [hdet]
  dsimp only [S]
  rw [Matrix.sum_apply, Finset.sum_eq_single (I.n - 1)]
  · intro d hd hne
    by_contra h0
    have hl := layeredAdjMat_pow_layer I d src tgt h0
    have hsrc_div : src.val / I.n = 0 := Nat.div_eq_of_lt I.s.isLt
    have htgt_div : tgt.val / I.n = I.n - 1 := Nat.mul_add_div_of_lt _ I.t.isLt
    omega
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by have := I.n_pos; omega)) hmem

/-- **Exact singularity equivalence for `stconToDetMatrix`**: `(stconToDetMatrix I).det = 0` iff
`I ∉ STCON` (equivalently, `I ∈ STCONᶜ`). -/
theorem det_stconToDetMatrix_eq_zero_iff (I : STCONInstance) :
    (stconToDetMatrix I).det = 0 ↔ I ∉ STCON := by
  let src : Fin (I.n * I.n) := ⟨I.s.val, layeredSrc_lt I⟩
  let tgt : Fin (I.n * I.n) := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  rw [det_stconToDetMatrix_eq I]
  have hnn := layeredAdjMat_pow_nonneg I (I.n - 1) src tgt
  have hzero_iff : ((layeredAdjMat I) ^ (I.n - 1)) src tgt = 0 ↔
      ¬ 0 < ((layeredAdjMat I) ^ (I.n - 1)) src tgt := by omega
  rw [hzero_iff, layeredAdjMat_pow_pos_iff]
  have hsrc_div : src.val / I.n = 0 := Nat.div_eq_of_lt I.s.isLt
  have hsrc_mod : (⟨src.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = I.s :=
    Fin.ext (Nat.mod_eq_of_lt I.s.isLt)
  have htgt_div : tgt.val / I.n = I.n - 1 := Nat.mul_add_div_of_lt _ I.t.isLt
  have htgt_mod : (⟨tgt.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = I.t :=
    Fin.ext (Nat.mul_add_mod_of_lt I.t.isLt)
  rw [hsrc_div, htgt_div, hsrc_mod, htgt_mod, zero_add]
  have hreach : Relation.RelatesInSteps (Relation.ReflGen I.Adj) I.s I.t (I.n - 1) ↔
      I ∈ STCON := by
    rw [← Relation.relatesWithinSteps_iff_relatesInSteps_reflGen,
      ← Relation.LayeredVertex.reachable_iff (T := I.n - 1)]
    change Relation.ReflTransGen (Relation.LayeredVertex.Step I.Adj (I.n - 1))
      (STCON.layeredStart I).val (STCON.layeredTarget I).val ↔ I ∈ STCON
    rw [← Relation.LayeredVertex.bounded_reachable_iff (a := STCON.layeredStart I)
      (b := STCON.layeredTarget I)]
    exact STCON.layered_reachable_iff I
  simp only [true_and, hreach]

/-! #### 5.1 Two's-complement bitstring encoding of `stconToDetMatrix` & logspace emitter -/

/-- Bit `l` of the `(N + 1)`-bit two's-complement entry `(r, c)` of `stconToDetMatrix I`
(`0` → all `false`, `+1` → `decide (l = 0)`, `-1` → all `true`). -/
@[expose] def stconDetBit (I : STCONInstance) (r c l : ℕ) : Bool :=
  if r = (I.n - 1) * I.n + I.t.val then
    if c = I.s.val then decide (l = 0) else false
  else if r = c then
    decide (l = 0)
  else if c / I.n = r / I.n + 1 ∧
      (r % I.n = c % I.n ∨
        I.adj ⟨r % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c % I.n, Nat.mod_lt _ I.n_pos⟩ = true) then
    true
  else false

/-- Row-major `(N + 1)`-bit two's-complement bitstring encoding of `stconToDetMatrix I`
(`N = I.n * I.n`, total length `N * N * (N + 1)`). -/
@[expose] def stconToDetBits (I : STCONInstance) : List Bool :=
  let N := I.n * I.n
  (List.range N).flatMap fun r =>
    (List.range N).flatMap fun c =>
      (List.range (N + 1)).map (stconDetBit I r c)

private theorem getElem?_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (m q rem : ℕ)
    (h : ∀ x ∈ L, (f x).length = m) (hrem : rem < m) :
    (L.flatMap f)[q * m + rem]? = (L[q]?).bind fun x => (f x)[rem]? := by
  induction L generalizing q with
  | nil => simp
  | cons a xs ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem?_cons_zero,
        Option.bind_some]
      rw [List.getElem?_append_left (by rw [h a List.mem_cons_self]; exact hrem)]
    | succ q =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      have hlen : (f a).length = m := h a List.mem_cons_self
      rw [List.getElem?_append_right (by rw [hlen]; rw [Nat.add_mul, Nat.one_mul]; omega)]
      rw [hlen, show (q + 1) * m + rem - m = q * m + rem by rw [Nat.add_mul, Nat.one_mul]; omega]
      exact ih q (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem length_stconToDetBits (I : STCONInstance) :
    (stconToDetBits I).length = (I.n * I.n) * (I.n * I.n) * (I.n * I.n + 1) := by
  dsimp only [stconToDetBits]
  rw [List.length_flatMap_of_forall_length_eq (k := (I.n * I.n) * (I.n * I.n + 1)) (fun _ _ => by
    rw [List.length_flatMap_of_forall_length_eq (k := I.n * I.n + 1) (fun _ _ => by simp),
      List.length_range]),
    List.length_range]
  ring

private theorem getD_stconToDetBits (I : STCONInstance) {r c l : ℕ}
    (hr : r < I.n * I.n) (hc : c < I.n * I.n) (hl : l < I.n * I.n + 1) :
    (stconToDetBits I).getD ((r * (I.n * I.n) + c) * (I.n * I.n + 1) + l) false =
      stconDetBit I r c l := by
  let N := I.n * I.n
  have h1 : (r * N + c) * (N + 1) + l = r * (N * (N + 1)) + (c * (N + 1) + l) := by ring
  have hrem1 : c * (N + 1) + l < N * (N + 1) := mul_add_lt_mul hc hl
  rw [List.getD_eq_getElem?_getD, h1]
  dsimp only [stconToDetBits]
  rw [getElem?_flatMap_const _ _ (N * (N + 1)) r (c * (N + 1) + l) (fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := N + 1) (fun _ _ => by simp [N]),
        List.length_range]) hrem1,
    List.getElem?_range hr, Option.bind_some,
    getElem?_flatMap_const _ _ (N + 1) c l (fun _ _ => by simp [N]) hl,
    List.getElem?_range hc, Option.bind_some, List.getElem?_map, List.getElem?_range hl]
  rfl

private theorem wordVal_true (W : ℕ) : wordVal (fun _ => true) W = 2 ^ W - 1 := by
  induction W with
  | zero => simp [wordVal]
  | succ W ih =>
    rw [wordVal, Finset.sum_range_succ]
    change wordVal (fun _ => true) W + (true).toNat * 2 ^ W = 2 ^ (W + 1) - 1
    rw [ih, Bool.toNat_true, one_mul, pow_succ']
    have : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 two_pos
    omega

private theorem decodeSignedMat_stconToDetBits (I : STCONInstance) :
    decodeSignedMat (I.n * I.n) (I.n * I.n) (stconToDetBits I) = stconToDetMatrix I := by
  let N := I.n * I.n
  have hN1 : 1 ≤ N := Nat.mul_pos I.n_pos I.n_pos
  refine Matrix.ext fun r c => ?_
  dsimp only [decodeSignedMat, Matrix.of_apply]
  rw [signedVal_congr fun l hl => getD_stconToDetBits I r.isLt c.isLt hl]
  dsimp only [stconDetBit, stconToDetMatrix]
  have hS0 : signedVal (fun _ => false) (N + 1) = 0 := by
    rw [signedVal_eq_wordVal, ite_eq_right (by omega), ite_eq_right (by decide), wordVal_false]
    rfl
  have hS1 : signedVal (fun l => decide (l = 0)) (N + 1) = 1 := by
    rw [signedVal_eq_wordVal]
    rw [ite_eq_right (by omega),
      ite_eq_right (by simp only [Nat.add_sub_cancel, decide_eq_true_eq]; omega),
      wordVal_one_at_zero (by omega)]
    rfl
  have hSm1 : signedVal (fun _ => true) (N + 1) = -1 := by
    rw [signedVal_eq_wordVal]
    rw [ite_eq_right (by omega), ite_eq_left rfl, wordVal_true]
    have h1 : (1 : ℕ) ≤ 2 ^ (N + 1) := Nat.one_le_pow _ 2 two_pos
    have hcast : ((2 ^ (N + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (N + 1) - 1 := by
      have := Nat.cast_sub (R := ℤ) h1
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
      exact this
    rw [hcast]
    ring
  let tgt : Fin N := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  let src : Fin N := ⟨I.s.val, layeredSrc_lt I⟩
  by_cases hrt : r.val = (I.n - 1) * I.n + I.t.val
  · have hrt' : r = tgt := Fin.ext hrt
    simp only [hrt, ↓reduceIte]
    rw [hrt', Matrix.updateRow_self]
    by_cases hcs : c.val = I.s.val
    · have hcs' : c = src := Fin.ext hcs
      simp only [hcs, ↓reduceIte]
      rw [hcs', Pi.single_eq_same]
      exact hS1
    · have hcs' : c ≠ src := fun h => hcs (congrArg Fin.val h)
      simp only [hcs, ↓reduceIte]
      rw [Pi.single_eq_of_ne hcs']
      exact hS0
  · have hrt' : r ≠ tgt := fun h => hrt (congrArg Fin.val h)
    simp only [hrt, ↓reduceIte]
    rw [Matrix.updateRow_ne hrt', Matrix.sub_apply]
    by_cases hrc : r.val = c.val
    · have hrc' : r = c := Fin.ext hrc
      simp only [hrc, ↓reduceIte]
      rw [hrc', Matrix.one_apply_eq]
      dsimp only [layeredAdjMat, Matrix.of_apply]
      rw [ite_eq_right (by omega), sub_zero]
      exact hS1
    · have hrc' : r ≠ c := fun h => hrc (congrArg Fin.val h)
      simp only [hrc, ↓reduceIte]
      rw [Matrix.one_apply_ne hrc', zero_sub]
      dsimp only [layeredAdjMat, Matrix.of_apply]
      by_cases hcond : c.val / I.n = r.val / I.n + 1 ∧
          (r.val % I.n = c.val % I.n ∨
            I.adj ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩
              ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true)
      · simp only [hcond, and_self, ↓reduceIte]
        exact hSm1
      · simp only [hcond, ↓reduceIte, neg_zero]
        exact hS0

private theorem intMatDim_exact (N : ℕ) : intMatDim (N * N * (N + 1)) = N := by
  set L := N * N * (N + 1)
  have hNL : N ≤ L := by
    cases N with
    | zero => exact le_rfl
    | succ m =>
      have : 1 ≤ (m + 1) * (m + 2) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos (m + 1))
      dsimp only [L]
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right (m + 1) this
  dsimp only [intMatDim]
  have hsplit : List.range L = List.range N ++ (List.range (L - N)).map (N + ·) := by
    conv_lhs => rw [show L = N + (L - N) by omega]
    exact List.range_add
  rw [hsplit, List.countP_append]
  have h1 : (List.range N).countP (fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)) = N := by
    rw [List.countP_eq_length.mpr, List.length_range]
    intro i hi
    rw [List.mem_range] at hi
    rw [decide_eq_true_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : ((List.range (L - N)).map (N + ·)).countP
      (fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)) = 0 := by
    rw [List.countP_eq_zero]
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [decide_eq_true_eq]
    have h1' : N * N ≤ (N + j + 1) * (N + j + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2' : N * N * (N + 1) < (N + j + 1) * (N + j + 1) * (N + j + 2) := by
      calc N * N * (N + 1) ≤ (N + j + 1) * (N + j + 1) * (N + 1) :=
              Nat.mul_le_mul_right (N + 1) h1'
        _ < (N + j + 1) * (N + j + 1) * (N + j + 2) :=
              Nat.mul_lt_mul_of_pos_left (by omega)
                (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    omega
  rw [h1, h2, Nat.add_zero]

private theorem stconToDetBits_mem_iff (I : STCONInstance) :
    stconToDetBits I ∈ intMatDetZero ↔ I ∈ STCONᶜ := by
  have hlen := length_stconToDetBits I
  have hdim : intMatDim (stconToDetBits I).length = I.n * I.n := by
    rw [hlen]; exact intMatDim_exact (I.n * I.n)
  have hmem (w : List Bool) (M : ℕ) (hM : intMatDim w.length = M) :
      w ∈ intMatDetZero ↔ M * M * (M + 1) = w.length ∧ (decodeSignedMat M M w).det = 0 := by
    subst hM; exact Iff.rfl
  rw [hmem (stconToDetBits I) (I.n * I.n) hdim, hlen, decodeSignedMat_stconToDetBits I]
  simp only [true_and, det_stconToDetMatrix_eq_zero_iff I, Set.mem_compl_iff]

/-! #### 5.2 Deterministic logarithmic-space `CounterProgram` emitter for `stconToDetBits` -/

private def stconDetTgtExpr : Expr :=
  add (mul (sub (reg 0) (const 1)) (reg 0)) (reg 2)

private def stconDetAdjPos : Expr :=
  add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3))
    (add (mul (mod (reg 3) (reg 0)) (reg 0)) (mod (reg 4) (reg 0)))

/-- Six-register `CounterProgram` emitting `stconToDetBits I` directly from `encSTCON I`.
Registers `[n, s, t, r, c, l]` stay at most `I.encode.length`. -/
private def stconToDetProgram : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    forCode 6 3 (mul (reg 0) (reg 0)) 9 24,
    forCode 9 4 (mul (reg 0) (reg 0)) 12 8,
    forCode 12 5 (add (mul (reg 0) (reg 0)) (const 1)) 15 11,
    [lt (const 0) (eqB (reg 3) stconDetTgtExpr) 16 18,
     lt (const 0) (eqB (reg 4) (reg 1)) 17 22,
     lt (const 0) (eqB (reg 5) (const 0)) 23 22,
     lt (const 0) (eqB (reg 3) (reg 4)) 17 19,
     lt (const 0) (eqB (div (reg 4) (reg 0)) (add (div (reg 3) (reg 0)) (const 1))) 20 22,
     lt (const 0) (eqB (mod (reg 3) (reg 0)) (mod (reg 4) (reg 0))) 23 21,
     read stconDetAdjPos 23 22 22,
     emit false 14,
     emit true 14,
     halt []]]
  registers := 6

private theorem stconDetRegs_le (I : STCONInstance) {B r c l : ℕ}
    (hB : I.n * I.n + 1 ≤ B) (hr : r ≤ I.n * I.n) (hc : c ≤ I.n * I.n) (hl : l ≤ I.n * I.n + 1) :
    ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, l], x ≤ B := by
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hn := I.n_pos
  have hnN : I.n ≤ I.n * I.n := Nat.le_mul_of_pos_right I.n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem reachesOut_eqB_branch {P : CounterProgram} {w : List Bool} {B pc lT lF pc' : ℕ}
    {rs rs' : List ℕ} {e₁ e₂ : Expr} {out : List Bool} {p : Prop}
    (hinstr : P.instr pc = lt (Expr.const 0) (eqB e₁ e₂) lT lF)
    (hb : ∀ x ∈ rs, x ≤ B) (hp : e₁.eval rs = e₂.eval rs ↔ p)
    (hT : p → P.ReachesOut w (P.Active B) (lT, rs) (pc', rs') out)
    (hF : ¬ p → P.ReachesOut w (P.Active B) (lF, rs) (pc', rs') out) :
    P.ReachesOut w (P.Active B) (pc, rs) (pc', rs') out := by
  apply ReachesOut.lt hinstr hb
  have hiff : (Expr.const 0).eval rs < (eqB e₁ e₂).eval rs ↔ p := by
    rw [← hp]; simp only [eval_const, eval_eqB]
    by_cases h : e₁.eval rs = e₂.eval rs <;> simp [h]
  by_cases h : p
  · rw [ite_eq_left (hiff.mpr h)]; exact hT h
  · rw [ite_eq_right (mt hiff.mp h)]; exact hF h

private theorem stconToDetProgram_bit (I : STCONInstance) {B r c l : ℕ}
    (hB : I.n * I.n + 1 ≤ B) (hr : r < I.n * I.n) (hc : c < I.n * I.n) (hl : l < I.n * I.n + 1) :
    stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      (15, [I.n, I.s, I.t, r, c, l]) (14, [I.n, I.s, I.t, r, c, l]) [stconDetBit I r c l] := by
  let rs : List ℕ := [I.n, I.s, I.t, r, c, l]
  have hb : ∀ x ∈ rs, x ≤ B := stconDetRegs_le I hB hr.le hc.le hl.le
  have hfalse : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      (22, rs) (14, rs) [false] :=
    ReachesOut.emit (show stconToDetProgram.instr 22 = _ from rfl) hb (ReachesOut.refl _)
  have htrue : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      (23, rs) (14, rs) [true] :=
    ReachesOut.emit (show stconToDetProgram.instr 23 = _ from rfl) hb (ReachesOut.refl _)
  have hl0 : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      (17, rs) (14, rs) [decide (l = 0)] :=
    reachesOut_eqB_branch (p := l = 0) (show stconToDetProgram.instr 17 = _ from rfl) hb Iff.rfl
      (fun h => by
        rw [decide_eq_true h]
        exact htrue)
      (fun h => by
        rw [decide_eq_false h]
        exact hfalse)
  refine reachesOut_eqB_branch (p := r = (I.n - 1) * I.n + I.t.val)
    (show stconToDetProgram.instr 15 = _ from rfl) hb Iff.rfl (fun hrt => ?_) (fun hrt => ?_)
  · rw [stconDetBit, ite_eq_left hrt]
    exact reachesOut_eqB_branch (p := c = I.s.val)
      (show stconToDetProgram.instr 16 = _ from rfl) hb Iff.rfl
      (fun hcs => by
        rw [ite_eq_left hcs]
        exact hl0)
      (fun hcs => by
        rw [ite_eq_right hcs]
        exact hfalse)
  · rw [stconDetBit, ite_eq_right hrt]
    refine reachesOut_eqB_branch (p := r = c)
      (show stconToDetProgram.instr 18 = _ from rfl) hb Iff.rfl
      (fun hrc => by
        rw [ite_eq_left hrc]
        exact hl0)
      (fun hrc => ?_)
    rw [ite_eq_right hrc]
    refine reachesOut_eqB_branch (p := c / I.n = r / I.n + 1)
      (show stconToDetProgram.instr 19 = _ from rfl) hb Iff.rfl
      (fun hlay => ?_)
      (fun hlay => by
        rw [ite_eq_right (fun h => hlay h.1)]
        exact hfalse)
    refine reachesOut_eqB_branch (p := r % I.n = c % I.n)
      (show stconToDetProgram.instr 20 = _ from rfl) hb Iff.rfl
      (fun hmod => by
        rw [ite_eq_left ⟨hlay, Or.inl hmod⟩]
        exact htrue)
      (fun hmod => ?_)
    apply ReachesOut.read (show stconToDetProgram.instr 21 = _ from rfl) hb
    have hpos : stconDetAdjPos.eval rs =
        I.n + I.s.val + I.t.val + 3 + (r % I.n * I.n + c % I.n) := by
      simp only [stconDetAdjPos, Expr.eval_add, Expr.eval_mul, eval_mod, eval_reg,
        eval_const, rs, List.getD_cons_succ, List.getD_cons_zero]
    have hr_mod : r % I.n < I.n := Nat.mod_lt r I.n_pos
    have hc_mod : c % I.n < I.n := Nat.mod_lt c I.n_pos
    rw [hpos, I.getElem?_encode_matrix hr_mod hc_mod]
    cases hadj : I.adj ⟨r % I.n, hr_mod⟩ ⟨c % I.n, hc_mod⟩
    · rw [readLabel, ite_eq_right (by simp [hmod])]
      exact hfalse
    · rw [readLabel, ite_eq_left ⟨hlay, Or.inr rfl⟩]
      exact htrue

/-- **Logarithmic-space computability of `stconToDetBits`**: `stconToDetProgram` emits the
exact two's-complement matrix string in deterministic logarithmic space. -/
theorem computableInLogSpace_stconToDetBits :
    ComputableInLogSpace stconToDetBits encSTCON encBits := by
  refine stconToDetProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
  let N := I.n * I.n
  set B := (I.encode.length + 1) ^ 1
  have hlen_enc := I.length_encode
  have hB : N + 1 ≤ B := by dsimp only [B, N]; rw [pow_one]; omega
  have hNB : N ≤ B := by omega
  have hnB : I.n ≤ B := (Nat.le_mul_of_pos_right I.n I.n_pos).trans hNB
  have hhdr : stconToDetProgram.CodeAt 0 (STCONInstance.headerCode 0) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc_r : stconToDetProgram.CodeAt 6 (forCode 6 3 (mul (reg 0) (reg 0)) 9 24) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc_c : stconToDetProgram.CodeAt 9 (forCode 9 4 (mul (reg 0) (reg 0)) 12 8) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc_l : stconToDetProgram.CodeAt 12
      (forCode 12 5 (add (mul (reg 0) (reg 0)) (const 1)) 15 11) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have h1 := I.reachesOut_headerCode (P := stconToDetProgram) (B := B) hhdr hnB (rest := [0, 0, 0])
    (by simp)
  obtain ⟨rs, hloop, c_end, l_end, rfl, _, hc_end, hl_end⟩ := reachesOut_forCode (w := I.encode)
    (B := B) (N := N)
    (o := fun r => (List.range N).flatMap fun c => (List.range (N + 1)).map (stconDetBit I r c))
    hc_r (fun r rs => ∃ c l, rs = [I.n, I.s, I.t, r, c, l] ∧ r ≤ N ∧ c ≤ N ∧ l ≤ N + 1) hNB
    (by
      rintro r rs ⟨c, l, rfl, hr, hc, hl⟩
      exact ⟨rfl, rfl, by simp, stconDetRegs_le I hB hr hc hl⟩)
    (by
      rintro r hr rs ⟨c, l, rfl, _, hc, hl⟩
      obtain ⟨rs₁, hmid, l₁, rfl, _, hl₁⟩ := reachesOut_forCode (w := I.encode) (B := B) (N := N)
        (o := fun c => (List.range (N + 1)).map (stconDetBit I r c))
        hc_c (fun c rs => ∃ l, rs = [I.n, I.s, I.t, r, c, l] ∧ c ≤ N ∧ l ≤ N + 1) hNB
        (by
          rintro c rs ⟨l, rfl, hc', hl'⟩
          exact ⟨rfl, rfl, by simp, stconDetRegs_le I hB hr.le hc' hl'⟩)
        (by
          rintro c hc' rs ⟨l, rfl, _, hl'⟩
          obtain ⟨rs₂, hinner, rfl, _⟩ := reachesOut_forCode (w := I.encode) (B := B)
            (N := N + 1) (o := fun l => [stconDetBit I r c l])
            hc_l (fun l rs => rs = [I.n, I.s, I.t, r, c, l] ∧ l ≤ N + 1) hB
            (by
              rintro l rs ⟨rfl, hl''⟩
              exact ⟨rfl, rfl, by simp, stconDetRegs_le I hB hr.le hc'.le hl''⟩)
            (by
              rintro l hl'' rs ⟨rfl, _⟩
              exact ⟨_, stconToDetProgram_bit I hB hr hc' hl'', rfl,
                stconDetRegs_le I hB hr.le hc'.le hl''.le, by simp, by omega⟩)
            [I.n, I.s, I.t, r, c, l] (stconDetRegs_le I hB hr.le hc'.le hl')
            ⟨by simp, Nat.zero_le _⟩
          exact ⟨_, by simpa only [← List.map_eq_flatMap] using hinner, rfl,
            stconDetRegs_le I hB hr.le hc'.le le_rfl, N + 1, by simp [N], by omega, le_rfl⟩)
        [I.n, I.s, I.t, r, c, l] (stconDetRegs_le I hB hr.le hc hl)
        ⟨l, by simp, Nat.zero_le _, hl⟩
      exact ⟨_, hmid, rfl, stconDetRegs_le I hB hr.le le_rfl hl₁, N, l₁, by simp, by omega,
        le_rfl, hl₁⟩)
    [I.n, I.s, I.t, 0, 0, 0] (stconDetRegs_le I hB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨(24, [I.n, I.s, I.t, N, c_end, l_end]), _, [], (h1.trans hloop).of_eq rfl, rfl, ?_,
    stconDetRegs_le I hB le_rfl hc_end hl_end⟩
  simp [encBits_apply, stconToDetBits, N]

/-- **Directed `s`–`t` non-connectivity reduces in deterministic logarithmic space to integer
matrix singularity**: `STCONᶜ ≤_L intMatDetZero`. -/
theorem STCON_compl_logSpaceReducible_intMatDetZero :
    LogSpaceReducible encSTCON encBits STCONᶜ intMatDetZero :=
  ⟨stconToDetBits, computableInLogSpace_stconToDetBits, fun I => (stconToDetBits_mem_iff I).symm⟩

/-- **Integer matrix singularity is `NL`-hard under deterministic logspace many-one reductions**:
every problem in `NL` reduces in logarithmic space to `intMatDetZero`. Combined with
`intMatDetZero_mem_LogspaceUniformNC_two` and `intMatDetZero_mem_DSPACE_log2_sq`, `intMatDetZero` is
`NL`-hard under `LogSpaceReducible` and lies in `LogspaceUniformNC 2 ⊆ DSPACE((log₂ n)²)`. -/
theorem logSpaceReducible_intMatDetZero_of_mem_NL {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ NL enc) :
    LogSpaceReducible enc encBits A intMatDetZero :=
  (STCON.compl_logSpaceComplete.2 enc A hA).trans STCON_compl_logSpaceReducible_intMatDetZero

end NLHardness

end Cslib.Circuits.Boolean.Berkowitz

