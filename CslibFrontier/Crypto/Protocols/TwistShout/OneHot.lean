/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.AuxZK
public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Probability.LinearCombination
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Computability.Interactive.RbrKnowledge
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Ring

/-!
# One-Hot Addressing, `d`-Dimensional Tensor Decomposition, and Batched One-Hot PIOPs

This module provides the shared algebraic and interactive-proof foundation for the **Twist and
Shout** memory-checking and lookup protocols of Setty, Thaler, and Zhu ([SettyThalerZhu2025],
IACR ePrint 2025/105):

1. **One-hot vectors and characteristic-aware characterizations (`oneHotVec`, `IsOneHot`)**:
   * **Characteristic-free characterization (`isOneHot_iff_boolean_orthog_sum`)**: over any
     integral domain `F` (including binary fields `GF(2^m)`), a vector `v : ι → F` is one-hot iff
     every entry is Boolean (`v k * (v k - 1) = 0`), distinct entries are pairwise orthogonal
     (`v k₁ * v k₂ = 0` for `k₁ ≠ k₂`), and `∑ k, v k = 1`. The multilinear identity
     `eval_mle_pairOrthogResid` expresses Booleanity + pairwise orthogonality via the single
     bivariate difference
     `ṽ(u₀) * ṽ(u₁) - ∑ k, v k * eq̃(u₀, k) * eq̃(u₁, k)`.
   * **Large-characteristic Twist & Shout characterization
     (`isOneHot_iff_boolean_and_sum_eq_one`)**:
     whenever `ringChar F = 0 ∨ Fintype.card ι ≤ ringChar F`, Booleanity plus Hamming-weight-1
     (`∑ k, v k = 1`) is necessary and sufficient for `IsOneHot v` (sharp at
     `Fintype.card ι = ringChar F + 1`, matching the small-characteristic subtlety noted in
     [SettyThalerZhu2025]).
2. **`d`-dimensional tensor address decomposition (`tensorAddr`, `honestChunkTable`)**:
   factoring a size-`2^(d*c)` address indicator `ra(k, j) = ∏ i, ra_i(k_i, j)` into `d` chunk
   indicators of size `2^c` preserves one-hotness (`isOneHot_tensorAddr`), factors at fixed
   Boolean cycles (`eval_mle_tensorAddr_at_cycle`), and satisfies the Shout/Twist virtualization
   identity `eval_mle_tensorAddr_eq_sum_cycle`:
   `rã(r_k, r_j) = ∑_{j ∈ {0,1}^t} eq̃(r_j, j) * ∏ i, rã_i(r_{k,i}, j)`.
3. **Reusable batched one-hot checking PIOPs (`boolCheckCore`, `hammingCheckCore`,
   `oneHotCheckCore`)**: polymorphic in the number of chunk tables `m` (`m = d` for Shout,
   `m = 2 * d` for Twist), with witness-independent verifiers, perfect completeness, and
   round-by-round soundness:
   * `boolCheckCore`: random batching `γ ∈ F^m` (`1/|F|`), zero-check point `rx ∈ F^(c+t)`
     (`(c+t)/|F|`), and `(c+t)`-round degree-3 sumcheck (`3(c+t)/|F|`), total error
     `(4*(c+t)+1)/|F|`.
   * `hammingCheckCore`: random batching `γ ∈ F^m` (`1/|F|`), cycle point `rJ ∈ F^t`
     (`t/|F|`), and `c`-round degree-1 sumcheck (`c/|F|`), total error `(c+t+1)/|F|`.
   * `oneHotCheckCore`: sequential product checking `AllChunksOneHot` under
     `ringChar F = 0 ∨ 2^c ≤ ringChar F`, total error `(5*c + 5*t + 2)/|F|`.

## References

* S. Setty, J. Thaler, and M. Zhu, *Twist and Shout: Faster memory checking arguments via one-hot
  addressing and increments* ([SettyThalerZhu2025], IACR ePrint 2025/105).
-/

public section

namespace Cslib.Crypto.Protocols.TwistShout

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Coordinate Flattening and Multilinear Extension Helpers -/

section Coordinates

/-- A single chunk address index of `c` bits (`2^c` chunk addresses). -/
abbrev ChunkIdx (c : ℕ) : Type := Fin c → Bool

/-- A `d`-dimensional decomposed address index of `d` chunks of `c` bits (`2^(d*c)` addresses). -/
abbrev AddrIdx (d c : ℕ) : Type := Fin d → Fin c → Bool

/-- A cycle / timestamp index of `t` bits (`2^t` execution cycles). -/
abbrev CycleIdx (t : ℕ) : Type := Fin t → Bool

/-- A family of `m` chunk-indicator tables, each indexed by a `c`-bit chunk address and a `t`-bit
cycle. -/
abbrev ChunkTable (F : Type*) (m c t : ℕ) : Type _ := Fin m → ChunkIdx c → CycleIdx t → F

/-- Flatten a `d × c` coordinate array into `Fin (d * c) → α` via `finProdFinEquiv`. -/
@[expose] def flatAddr {d c : ℕ} {α : Type*} (k : Fin d → Fin c → α) : Fin (d * c) → α :=
  fun idx =>
    let ⟨i, m⟩ := finProdFinEquiv.symm idx
    k i m

/-- Unflatten `Fin (d * c) → α` into a `d × c` coordinate array via `finProdFinEquiv`. -/
@[expose] def unflatAddr {d c : ℕ} {α : Type*} (k : Fin (d * c) → α) : Fin d → Fin c → α :=
  fun i m => k (finProdFinEquiv (i, m))

/-- Left projection of `Fin (a + b) → α` onto `Fin a → α`. -/
@[expose] def leftPair {a b : ℕ} {α : Type*} (z : Fin (a + b) → α) : Fin a → α :=
  fun i => z (Fin.castAdd b i)

/-- Right projection of `Fin (a + b) → α` onto `Fin b → α`. -/
@[expose] def rightPair {a b : ℕ} {α : Type*} (z : Fin (a + b) → α) : Fin b → α :=
  fun j => z (Fin.natAdd a j)

/-- Flatten a two-argument hypercube table `M : (Fin a → Bool) → (Fin b → Bool) → R` into a single
`(Fin (a + b) → Bool) → R` function. -/
@[expose] def flatPairTable {a b : ℕ} {R : Type*}
    (M : (Fin a → Bool) → (Fin b → Bool) → R) : (Fin (a + b) → Bool) → R :=
  fun z => M (leftPair z) (rightPair z)

/-- Equivalence between pairs of functions on `Fin a` and `Fin b` and functions on `Fin (a + b)`. -/
@[expose] def pairFunEquiv (a b : ℕ) (α : Type*) :
    ((Fin a → α) × (Fin b → α)) ≃ (Fin (a + b) → α) where
  toFun p := Fin.append p.1 p.2
  invFun z := (leftPair z, rightPair z)
  left_inv p := by
    ext i
    · simp [leftPair, Fin.append_left]
    · simp [rightPair, Fin.append_right]
  right_inv z := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [leftPair, Fin.append_left]
    · simp [rightPair, Fin.append_right]

/-- Equivalence between `d × c` arrays and `Fin (d * c)` vectors. -/
@[expose] def addrFunEquiv (d c : ℕ) (α : Type*) :
    (Fin d → Fin c → α) ≃ (Fin (d * c) → α) where
  toFun := flatAddr
  invFun := unflatAddr
  left_inv k := by
    ext i m
    simp [flatAddr, unflatAddr]
  right_inv k := by
    ext idx
    exact congrArg k (finProdFinEquiv.apply_symm_apply idx)

@[simp, scoped grind =]
theorem unflatAddr_flatAddr {d c : ℕ} {α : Type*} (k : Fin d → Fin c → α) :
    unflatAddr (flatAddr k) = k :=
  (addrFunEquiv d c α).left_inv k

@[simp, scoped grind =]
theorem flatAddr_unflatAddr {d c : ℕ} {α : Type*} (k : Fin (d * c) → α) :
    flatAddr (unflatAddr k) = k :=
  (addrFunEquiv d c α).right_inv k

@[simp, scoped grind =]
theorem leftPair_append {a b : ℕ} {α : Type*} (x : Fin a → α) (y : Fin b → α) :
    leftPair (Fin.append x y) = x := by
  ext i
  simp [leftPair, Fin.append_left]

@[simp, scoped grind =]
theorem rightPair_append {a b : ℕ} {α : Type*} (x : Fin a → α) (y : Fin b → α) :
    rightPair (Fin.append x y) = y := by
  ext j
  simp [rightPair, Fin.append_right]

@[simp, scoped grind =]
theorem append_leftPair_rightPair {a b : ℕ} {α : Type*} (z : Fin (a + b) → α) :
    Fin.append (leftPair z) (rightPair z) = z :=
  (pairFunEquiv a b α).right_inv z

@[simp, scoped grind =]
theorem flatPairTable_append {a b : ℕ} {R : Type*}
    (M : (Fin a → Bool) → (Fin b → Bool) → R) (x : Fin a → Bool) (y : Fin b → Bool) :
    flatPairTable M (Fin.append x y) = M x y := by
  simp [flatPairTable]

@[simp]
theorem bitPoint_append {R : Type*} [CommRing R] {a b : ℕ}
    (x : Fin a → Bool) (y : Fin b → Bool) :
    bitPoint (R := R) (Fin.append x y) =
      Fin.append (bitPoint (R := R) x) (bitPoint (R := R) y) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
    simp [bitPoint, Fin.append_left, Fin.append_right]

@[simp]
theorem bitPoint_flatAddr {R : Type*} [CommRing R] {d c : ℕ} (k : AddrIdx d c) :
    bitPoint (R := R) (flatAddr k) = flatAddr (fun i => bitPoint (R := R) (k i)) := by
  ext idx
  simp [bitPoint, flatAddr]

/-- `eqPoly` factors multiplicatively across `Fin.append`. -/
theorem eval_eqPoly_append {R : Type*} [CommRing R] {a b : ℕ}
    (u x : Fin a → R) (v y : Fin b → R) :
    eval (Fin.append x y) (eqPoly (Fin.append u v)) =
      eval x (eqPoly u) * eval y (eqPoly v) := by
  simp only [eval_eqPoly, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- `eqPoly` factors multiplicatively across `flatAddr`. -/
theorem eval_eqPoly_flatAddr {R : Type*} [CommRing R] {d c : ℕ}
    (u x : Fin d → Fin c → R) :
    eval (flatAddr x) (eqPoly (flatAddr u)) =
      ∏ i : Fin d, eval (x i) (eqPoly (u i)) := by
  simp only [eval_eqPoly]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun m _ => ?_
  simp [flatAddr]

/-- Evaluating a multilinear extension in the `eqPoly` basis. -/
theorem eval_multilinearExtension_eq_sum_eqPoly {R : Type*} [CommRing R] {s : ℕ}
    (f : (Fin s → Bool) → R) (r : Fin s → R) :
    eval r (multilinearExtension f) =
      ∑ b : Fin s → Bool, f b * eval (bitPoint (R := R) b) (eqPoly r) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_eqPoly_bitPoint]

/-- A multilinear extension vanishes as a polynomial iff its Boolean-hypercube table is zero. -/
theorem multilinearExtension_eq_zero_iff {R : Type*} [CommRing R] {s : ℕ}
    (f : (Fin s → Bool) → R) :
    multilinearExtension f = 0 ↔ ∀ b : Fin s → Bool, f b = 0 := by
  constructor
  · intro h b
    have hval := congrArg (eval (bitPoint (R := R) b)) h
    simpa only [eval_multilinearExtension, map_zero] using hval
  · intro h
    simp only [multilinearExtension, h, map_zero, zero_mul, Finset.sum_const_zero]

/-- The `eqPoly` basis weights sum to `1` over the Boolean hypercube `{0, 1}^s`. -/
@[simp]
theorem sum_eval_eqPoly_bitPoint {R : Type*} [CommRing R] {s : ℕ} (r : Fin s → R) :
    ∑ b : Fin s → Bool, eval (bitPoint (R := R) b) (eqPoly r) = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin s) (c : Bool) => if c then r i else 1 - r i)
  have h1 : (∏ i : Fin s, ∑ c : Bool, if c then r i else 1 - r i) = (1 : R) := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp
  calc ∑ b : Fin s → Bool, eval (bitPoint (R := R) b) (eqPoly r)
      = ∑ b : Fin s → Bool, ∏ i : Fin s, if b i then r i else 1 - r i := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [eval_eqPoly_bitPoint, eval_indicatorPoly_apply]
    _ = ∏ i : Fin s, ∑ c : Bool, if c then r i else 1 - r i := h.symm
    _ = 1 := h1

/-- The multilinear extension of a constant function evaluates to that constant everywhere. -/
@[simp]
theorem eval_multilinearExtension_const {R : Type*} [CommRing R] {s : ℕ} (a : R) (r : Fin s → R) :
    eval r (multilinearExtension fun _ : Fin s → Bool => a) = a := by
  rw [eval_multilinearExtension_eq_sum_eqPoly, ← Finset.mul_sum, sum_eval_eqPoly_bitPoint, mul_one]

/-- Currying a two-block multilinear extension by fixing the second block `ry` first. -/
theorem eval_multilinearExtension_flatPairTable_right {R : Type*} [CommRing R] {a b : ℕ}
    (M : (Fin a → Bool) → (Fin b → Bool) → R) (rx : Fin a → R) (ry : Fin b → R) :
    eval (Fin.append rx ry) (multilinearExtension (flatPairTable M)) =
      eval rx (multilinearExtension fun x => eval ry (multilinearExtension fun y => M x y)) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly,
    ← (pairFunEquiv a b Bool).sum_comp, Fintype.sum_prod_type]
  rw [eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_multilinearExtension_eq_sum_eqPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [pairFunEquiv, Equiv.coe_fn_mk, flatPairTable_append, bitPoint_append,
    eval_eqPoly_append]
  ring

/-- Currying a two-block multilinear extension by fixing the first block `rx` first. -/
theorem eval_multilinearExtension_flatPairTable_left {R : Type*} [CommRing R] {a b : ℕ}
    (M : (Fin a → Bool) → (Fin b → Bool) → R) (rx : Fin a → R) (ry : Fin b → R) :
    eval (Fin.append rx ry) (multilinearExtension (flatPairTable M)) =
      eval ry (multilinearExtension fun y => eval rx (multilinearExtension fun x => M x y)) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly,
    ← (pairFunEquiv a b Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [eval_multilinearExtension_eq_sum_eqPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pairFunEquiv, Equiv.coe_fn_mk, flatPairTable_append, bitPoint_append,
    eval_eqPoly_append]
  ring

end Coordinates

/-! ### Section 2: One-Hot Vectors and Characteristic-Aware Characterizations -/

section OneHotAlgebra

/-- The canonical one-hot unit vector at index `a : ι`. -/
@[expose] def oneHotVec {ι F : Type*} [DecidableEq ι] [Zero F] [One F] (a : ι) : ι → F :=
  fun k => if k = a then 1 else 0

@[simp, scoped grind =]
theorem oneHotVec_self {ι F : Type*} [DecidableEq ι] [Zero F] [One F] (a : ι) :
    oneHotVec (F := F) a a = 1 := by
  simp [oneHotVec]

@[simp, scoped grind =]
theorem oneHotVec_of_ne {ι F : Type*} [DecidableEq ι] [Zero F] [One F] {a k : ι} (h : k ≠ a) :
    oneHotVec (F := F) a k = 0 := by
  simp [oneHotVec, h]

@[simp]
theorem sum_oneHotVec_mul {ι F : Type*} [Fintype ι] [DecidableEq ι] [Semiring F]
    (a : ι) (f : ι → F) :
    ∑ k : ι, oneHotVec (F := F) a k * f k = f a := by
  simp [oneHotVec]

@[simp]
theorem sum_oneHotVec {ι F : Type*} [Fintype ι] [DecidableEq ι] [Semiring F] (a : ι) :
    ∑ k : ι, oneHotVec (F := F) a k = 1 := by
  simp [oneHotVec]

@[simp, scoped grind =]
theorem oneHotVec_mul_sub_one {ι F : Type*} [DecidableEq ι] [Ring F] (a k : ι) :
    oneHotVec (F := F) a k * (oneHotVec (F := F) a k - 1) = 0 := by
  by_cases h : k = a <;> simp [oneHotVec, h]

/-- Predicate that a vector `v : ι → F` is one-hot: equal to `1` at some index `a` and `0`
everywhere else. -/
@[expose] def IsOneHot {ι F : Type*} [Zero F] [One F] (v : ι → F) : Prop :=
  ∃ a : ι, v a = 1 ∧ ∀ k : ι, k ≠ a → v k = 0

/-- Every canonical `oneHotVec a` is one-hot. -/
theorem isOneHot_oneHotVec {ι F : Type*} [DecidableEq ι] [Zero F] [One F] (a : ι) :
    IsOneHot (oneHotVec (F := F) a) :=
  ⟨a, oneHotVec_self a, fun _ h => oneHotVec_of_ne h⟩

/-- A one-hot vector over a nontrivial semiring has a unique active address. -/
theorem IsOneHot.unique_addr {ι F : Type*} [Semiring F] [Nontrivial F] {v : ι → F} {a b : ι}
    (ha : v a = 1 ∧ ∀ k, k ≠ a → v k = 0) (hb : v b = 1) : b = a := by
  by_contra hne
  exact one_ne_zero (hb.symm.trans (ha.2 b hne))

/-- Inner product of a one-hot vector at `a` with any function `f` selects `f a`. -/
theorem IsOneHot.sum_mul {ι F : Type*} [Fintype ι] [Semiring F] {v : ι → F} {a : ι}
    (ha : v a = 1 ∧ ∀ k, k ≠ a → v k = 0) (f : ι → F) :
    ∑ k : ι, v k * f k = f a := by
  rw [Finset.sum_eq_single a (fun k _ hne => by simp [ha.2 k hne])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp [ha.1]

/-- Every one-hot vector sums to `1`. -/
theorem IsOneHot.sum_eq_one {ι F : Type*} [Fintype ι] [Semiring F] {v : ι → F}
    (hv : IsOneHot v) : ∑ k : ι, v k = 1 := by
  obtain ⟨a, ha⟩ := hv
  simpa only [mul_one] using IsOneHot.sum_mul ha (fun _ => (1 : F))

/-- Every entry of a one-hot vector is Boolean (`v k * (v k - 1) = 0`). -/
theorem IsOneHot.boolean {ι F : Type*} [Ring F] {v : ι → F}
    (hv : IsOneHot v) (k : ι) : v k * (v k - 1) = 0 := by
  obtain ⟨a, ha1, ha0⟩ := hv
  by_cases h : k = a
  · subst h; simp [ha1]
  · simp [ha0 k h]

/-- Distinct entries of a one-hot vector have zero product (`v k₁ * v k₂ = 0` for `k₁ ≠ k₂`). -/
theorem IsOneHot.pairwise_orthog {ι F : Type*} [Semiring F] {v : ι → F}
    (hv : IsOneHot v) {k₁ k₂ : ι} (hne : k₁ ≠ k₂) : v k₁ * v k₂ = 0 := by
  obtain ⟨a, _, ha0⟩ := hv
  by_cases h1 : k₁ = a
  · subst h1; simp [ha0 k₂ hne.symm]
  · simp [ha0 k₁ h1]

/-- **Characteristic-free one-hot characterization**: over any integral domain `F` (including
characteristic-2 fields), `v` is one-hot iff it is Boolean, pairwise orthogonal, and sums to `1`. -/
theorem isOneHot_iff_boolean_orthog_sum {ι F : Type*} [Fintype ι] [CommRing F] [IsDomain F]
    (v : ι → F) :
    IsOneHot v ↔
      (∀ k, v k * (v k - 1) = 0) ∧ (∀ k₁ k₂, k₁ ≠ k₂ → v k₁ * v k₂ = 0) ∧ ∑ k, v k = 1 := by
  refine ⟨fun hv => ⟨hv.boolean, fun _ _ h => hv.pairwise_orthog h, hv.sum_eq_one⟩, ?_⟩
  rintro ⟨hbool, horth, hsum⟩
  have hex : ∃ a : ι, v a ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ k : ι, v k = 0 := Finset.sum_eq_zero fun k _ => hall k
    exact one_ne_zero (hsum.symm.trans this)
  obtain ⟨a, ha0⟩ := hex
  have ha1 : v a = 1 := by
    rcases mul_eq_zero.mp (hbool a) with h0 | h1
    · exact absurd h0 ha0
    · exact sub_eq_zero.mp h1
  refine ⟨a, ha1, fun k hne => ?_⟩
  have hprod := horth a k hne.symm
  rw [ha1, one_mul] at hprod
  exact hprod

/-- Bivariate residual table encoding Booleanity on the diagonal (`k₁ = k₂`) and pairwise
orthogonality off the diagonal (`k₁ ≠ k₂`). -/
@[expose] def pairOrthogResid {c : ℕ} {F : Type*} [CommRing F] (v : ChunkIdx c → F) :
    (Fin (c + c) → Bool) → F :=
  flatPairTable fun k₁ k₂ => if k₁ = k₂ then v k₁ * (v k₁ - 1) else v k₁ * v k₂

/-- **Characteristic-free multilinear point-pair identity**: for every vector `v : {0,1}^c → F` over
any commutative ring `F`, the difference `ṽ(u₀) * ṽ(u₁) - ∑ k, v k * eq̃(u₀, k) * eq̃(u₁, k)` is
identically the multilinear extension of `pairOrthogResid v` at `(u₀, u₁)`. -/
theorem eval_mle_pairOrthogResid {c : ℕ} {F : Type*} [CommRing F]
    (v : ChunkIdx c → F) (u₀ u₁ : Fin c → F) :
    eval (Fin.append u₀ u₁) (multilinearExtension (pairOrthogResid v)) =
      eval u₀ (multilinearExtension v) * eval u₁ (multilinearExtension v) -
        ∑ k : ChunkIdx c, v k * eval (bitPoint (R := F) k) (eqPoly u₀) *
          eval (bitPoint (R := F) k) (eqPoly u₁) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly, ← (pairFunEquiv c c Bool).sum_comp,
    Fintype.sum_prod_type]
  rw [eval_multilinearExtension_eq_sum_eqPoly, eval_multilinearExtension_eq_sum_eqPoly,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  have hdiag :
      v k₁ * eval (bitPoint (R := F) k₁) (eqPoly u₀) * eval (bitPoint (R := F) k₁) (eqPoly u₁) =
        ∑ k₂ : ChunkIdx c,
          (if k₁ = k₂ then v k₁ else 0) * eval (bitPoint (R := F) k₁) (eqPoly u₀) *
            eval (bitPoint (R := F) k₂) (eqPoly u₁) := by
    rw [Finset.sum_eq_single k₁ (fun k₂ _ hne => by simp [hne.symm])
      (fun h => absurd (Finset.mem_univ k₁) h)]
    simp
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [pairOrthogResid, pairFunEquiv, Equiv.coe_fn_mk, flatPairTable_append,
    bitPoint_append, eval_eqPoly_append]
  by_cases h : k₁ = k₂
  · subst h; simp only [ite_true]; ring
  · simp only [h, ite_false]; ring

/-- **Twist & Shout large-characteristic one-hot characterization**: over any integral domain `F`
with `ringChar F = 0 ∨ Fintype.card ι ≤ ringChar F`, Booleanity plus Hamming-weight-1 is
equivalent to `IsOneHot`. -/
theorem isOneHot_iff_boolean_and_sum_eq_one {ι F : Type*} [Fintype ι] [CommRing F] [IsDomain F]
    (hchar : ringChar F = 0 ∨ Fintype.card ι ≤ ringChar F) (v : ι → F) :
    IsOneHot v ↔ (∀ k, v k * (v k - 1) = 0) ∧ ∑ k, v k = 1 := by
  classical
  refine ⟨fun hv => ⟨hv.boolean, hv.sum_eq_one⟩, ?_⟩
  rintro ⟨hbool, hsum⟩
  have h01 : ∀ k, v k = 0 ∨ v k = 1 := fun k =>
    (mul_eq_zero.mp (hbool k)).imp id sub_eq_zero.mp
  let S : Finset ι := Finset.univ.filter fun k => v k = 1
  have hsumS : ∑ k : ι, v k = (S.card : F) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases h01 k with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcardCast : (S.card : F) = 1 := hsumS.symm.trans hsum
  have hcardEq : S.card = 1 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, Nat.cast_zero] at hcardCast
      exact one_ne_zero hcardCast.symm
    · have hge2 : 2 ≤ S.card := by omega
      have hsub : ((S.card - 1 : ℕ) : F) = 0 := by
        rw [Nat.cast_sub (by omega), hcardCast, Nat.cast_one, sub_self]
      rcases hchar with hchar0 | hle
      · have : CharP F 0 := hchar0 ▸ ringChar.charP F
        have : CharZero F := CharP.charP_to_charZero F
        have : S.card - 1 = 0 := Nat.cast_eq_zero.mp hsub
        omega
      · have hdvd : ringChar F ∣ S.card - 1 := (ringChar.spec F (S.card - 1)).mp hsub
        have hlt : S.card - 1 < ringChar F :=
          lt_of_lt_of_le (by omega) ((Finset.card_le_univ S).trans hle)
        have : S.card - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
  obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hcardEq
  have haMem : a ∈ S := hSa ▸ Finset.mem_singleton_self a
  have ha1 : v a = 1 := (Finset.mem_filter.mp haMem).2
  refine ⟨a, ha1, fun k hne => ?_⟩
  rcases h01 k with h0 | h1
  · exact h0
  · have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
    rw [hSa, Finset.mem_singleton] at hmem
    exact absurd hmem hne

/-- Deterministic extraction of the active address from a vector `v : ι → F`: chooses an index
`a` with `v a = 1` when one exists, and an arbitrary default index otherwise. -/
@[expose] noncomputable def extractOneHot {ι F : Type*} [Nonempty ι] [One F] (v : ι → F) : ι :=
  letI := Classical.propDecidable (∃ a : ι, v a = 1)
  if h : ∃ a : ι, v a = 1 then h.choose else Classical.arbitrary ι

/-- When `v` is one-hot over a nontrivial semiring, `extractOneHot v` recovers its unique active
address. -/
theorem extractOneHot_spec {ι F : Type*} [Nonempty ι] [Semiring F] [Nontrivial F]
    {v : ι → F} (hv : IsOneHot v) :
    v (extractOneHot v) = 1 ∧ ∀ k, k ≠ extractOneHot v → v k = 0 := by
  obtain ⟨a, ha⟩ := hv
  have hex : ∃ b : ι, v b = 1 := ⟨a, ha.1⟩
  have hval : extractOneHot v = hex.choose := by
    simp only [extractOneHot, dite_eq_left hex]
  have heq : extractOneHot v = a := by
    rw [hval]
    exact IsOneHot.unique_addr ha hex.choose_spec
  rwa [heq]

end OneHotAlgebra

/-! ### Section 3: `d`-Dimensional Tensor Address Decomposition -/

section TensorDecomposition

variable {F : Type*}

/-- The `d`-dimensional virtual tensor-product address indicator
`ra(k, j) = ∏ i : Fin d, chunks i (k i) j`. -/
@[expose] def tensorAddr [CommSemiring F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (k : AddrIdx d c) (j : CycleIdx t) : F :=
  ∏ i : Fin d, chunks i (k i) j

/-- Honest `d`-chunk one-hot tables for an address sequence `addr : CycleIdx t → AddrIdx d c`. -/
@[expose] def honestChunkTable [Zero F] [One F] {d c t : ℕ}
    (addr : CycleIdx t → AddrIdx d c) : ChunkTable F d c t :=
  fun i k j => oneHotVec (addr j i) k

/-- All `m` chunk tables take Boolean values at every address chunk and cycle. -/
@[expose] def AllChunksBoolean [Ring F] {m c t : ℕ} (chunks : ChunkTable F m c t) : Prop :=
  ∀ i k j, chunks i k j * (chunks i k j - 1) = 0

/-- All `m` chunk tables have Hamming weight `1` at every cycle. -/
@[expose] def AllChunksHammingOne [Semiring F] {m c t : ℕ} (chunks : ChunkTable F m c t) : Prop :=
  ∀ i j, ∑ k : ChunkIdx c, chunks i k j = 1

/-- Every chunk table `chunks i` is one-hot at every cycle `j`. -/
@[expose] def AllChunksOneHot [Zero F] [One F] {m c t : ℕ} (chunks : ChunkTable F m c t) : Prop :=
  ∀ i j, IsOneHot fun k => chunks i k j

/-- Extracting the `d`-chunk address at cycle `j` from a `d`-chunk table. -/
@[expose] noncomputable def extractTensorAddr [One F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (j : CycleIdx t) : AddrIdx d c :=
  fun i => extractOneHot (fun k => chunks i k j)

/-- Honest chunk tables are one-hot at every chunk and cycle. -/
theorem allChunksOneHot_honestChunkTable [Zero F] [One F] {d c t : ℕ}
    (addr : CycleIdx t → AddrIdx d c) :
    AllChunksOneHot (honestChunkTable (F := F) addr) :=
  fun i j => isOneHot_oneHotVec (addr j i)

/-- Tensor product of honest chunk tables equals the full one-hot address indicator. -/
@[simp, scoped grind =]
theorem tensorAddr_honestChunkTable [CommSemiring F] {d c t : ℕ}
    (addr : CycleIdx t → AddrIdx d c) (k : AddrIdx d c) (j : CycleIdx t) :
    tensorAddr (honestChunkTable (F := F) addr) k j = oneHotVec (addr j) k := by
  unfold tensorAddr honestChunkTable oneHotVec
  by_cases h : k = addr j
  · subst h
    simp
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Under `ringChar F = 0 ∨ 2 ^ c ≤ ringChar F`, `AllChunksOneHot` is equivalent to
`AllChunksBoolean ∧ AllChunksHammingOne`. -/
theorem allChunksOneHot_iff [CommRing F] [IsDomain F] {m c t : ℕ}
    (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F) (chunks : ChunkTable F m c t) :
    AllChunksOneHot chunks ↔ AllChunksBoolean chunks ∧ AllChunksHammingOne chunks := by
  have hcard : Fintype.card (ChunkIdx c) = 2 ^ c := by
    simp [ChunkIdx]
  have hchar' : ringChar F = 0 ∨ Fintype.card (ChunkIdx c) ≤ ringChar F := hcard ▸ hchar
  constructor
  · intro h
    exact ⟨fun i k j => (h i j).boolean k, fun i j => (h i j).sum_eq_one⟩
  · rintro ⟨hb, hh⟩ i j
    exact (isOneHot_iff_boolean_and_sum_eq_one hchar' _).mpr ⟨fun k => hb i k j, hh i j⟩

/-- Tensor product of one-hot chunk slices at cycle `j` is one-hot at the combined address. -/
theorem isOneHot_tensorAddr [CommSemiring F] {d c t : ℕ}
    {chunks : ChunkTable F d c t} {j : CycleIdx t} {a : AddrIdx d c}
    (h : ∀ i : Fin d, chunks i (a i) j = 1 ∧ ∀ k, k ≠ a i → chunks i k j = 0) :
    tensorAddr chunks a j = 1 ∧ ∀ k, k ≠ a → tensorAddr chunks k j = 0 := by
  refine ⟨Finset.prod_eq_one fun i _ => (h i).1, fun k hne => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((h i).2 (k i) hi)

/-- When all chunks are one-hot over a nontrivial commutative semiring, `tensorAddr chunks · j` is
one-hot at `extractTensorAddr chunks j`. -/
theorem tensorAddr_extractTensorAddr [CommSemiring F] [Nontrivial F] {d c t : ℕ}
    {chunks : ChunkTable F d c t} (h : AllChunksOneHot chunks) (j : CycleIdx t) :
    tensorAddr chunks (extractTensorAddr chunks j) j = 1 ∧
      ∀ k, k ≠ extractTensorAddr chunks j → tensorAddr chunks k j = 0 :=
  isOneHot_tensorAddr fun i => extractOneHot_spec (h i j)

/-- Summing a function `f` against a one-hot tensor address indicator selects `f` at the extracted
address. -/
theorem sum_tensorAddr_mul [CommSemiring F] [Nontrivial F] {d c t : ℕ}
    {chunks : ChunkTable F d c t} (h : AllChunksOneHot chunks) (j : CycleIdx t)
    (f : AddrIdx d c → F) :
    ∑ k : AddrIdx d c, tensorAddr chunks k j * f k = f (extractTensorAddr chunks j) :=
  IsOneHot.sum_mul (tensorAddr_extractTensorAddr h j) f

/-- At a fixed Boolean cycle `j`, the multilinear extension of `tensorAddr chunks · j` factors
across the `d` chunk dimensions. -/
theorem eval_mle_tensorAddr_at_cycle [CommRing F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (rK : Fin d → Fin c → F) (j : CycleIdx t) :
    eval (flatAddr rK) (multilinearExtension fun k : Fin (d * c) → Bool =>
        tensorAddr chunks (unflatAddr k) j) =
      ∏ i : Fin d, eval (rK i) (multilinearExtension fun ki => chunks i ki j) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly, ← (addrFunEquiv d c Bool).sum_comp]
  simp_rw [eval_multilinearExtension_eq_sum_eqPoly]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [addrFunEquiv, Equiv.coe_fn_mk, unflatAddr_flatAddr, bitPoint_flatAddr,
    eval_eqPoly_flatAddr, tensorAddr, Finset.prod_mul_distrib]

/-- **Shout/Twist tensor virtualization identity**: the joint multilinear extension of the
`d`-dimensional tensor address table `tensorAddr chunks` at `(rK, rJ)` equals the `eqPoly`-weighted
sum over Boolean cycles `j` of the product of the `d` chunk MLEs at `(rK i, j)`. -/
theorem eval_mle_tensorAddr_eq_sum_cycle [CommRing F] {d c t : ℕ}
    (chunks : ChunkTable F d c t) (rK : Fin d → Fin c → F) (rJ : Fin t → F) :
    eval (Fin.append (flatAddr rK) rJ)
        (multilinearExtension (flatPairTable fun k : Fin (d * c) → Bool =>
          fun j => tensorAddr chunks (unflatAddr k) j)) =
      ∑ j : CycleIdx t,
        eval (bitPoint (R := F) j) (eqPoly rJ) *
          ∏ i : Fin d, eval (Fin.append (rK i) (bitPoint (R := F) j))
            (multilinearExtension (flatPairTable (chunks i))) := by
  rw [eval_multilinearExtension_flatPairTable_left, eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mle_tensorAddr_at_cycle, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_flatPairTable_left, eval_multilinearExtension]

end TensorDecomposition

/-! ### Section 4: Multilinear Chunk Oracle Interface -/

section ChunkOracle

/-- Query to a family of `m` chunk multilinear polynomials: selects chunk index `chunk` and
evaluation point `point : Fin (c + t) → F`. -/
structure ChunkQuery (F : Type) (m c t : ℕ) where
  /-- Which chunk polynomial `i ∈ Fin m` to evaluate. -/
  chunk : Fin m
  /-- The multilinear evaluation point `(r_k, r_j) ∈ F^(c + t)`. -/
  point : Fin (c + t) → F

/-- Multilinear evaluation oracle interface for a family of `m` chunk tables `ChunkTable F m c t`:
the verifier may only query multilinear evaluations `chunks̃_i(pt)` at chosen `(i, pt)`. -/
@[expose] noncomputable def chunkMleOracleInterface (F : Type) [CommRing F] (m c t : ℕ) :
    OracleInterface (ChunkTable F m c t) where
  Query := ChunkQuery F m c t
  Response _ := F
  answer chunks q := eval q.point (multilinearExtension (flatPairTable (chunks q.chunk)))

end ChunkOracle

/-! ### Section 5: Batched Booleanity Check Reduction (`boolCheckCore`) -/

section BoolCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m c t : ℕ}

/-- Challenges sampled in the batching stage of `boolCheckCore`: linear weights across the `m`
chunks and a random zero-check point on `F^(c + t)`. -/
structure BoolBatchParam (F : Type) (m c t : ℕ) where
  /-- Random linear combination weights across the `m` chunk tables. -/
  weights : Fin m → F
  /-- Random zero-check point on `F^(c + t)`. -/
  point : Fin (c + t) → F

/-- Round specification for the challenge-sampling stage of `boolCheckCore`. -/
abbrev boolBatchSpec (F : Type) (m c t : ℕ) : Spec :=
  [.verifier (Fin m → F), .verifier (Fin (c + t) → F)]

/-- Output statement of `boolCheckCore`: the batching parameters together with the final sumcheck
evaluation claim at a random point `r' : Fin (c + t) → F`. -/
abbrev BoolCheckEnd (F : Type) (m c t : ℕ) : Type :=
  Σ _ : BoolBatchParam F m c t, Sumcheck.Claim F (c + t)

/-- Combined round specification of `boolCheckCore`: challenge sampling followed by `c + t` rounds
of degree-3 sumcheck. -/
abbrev boolCheckSpec (F : Type) [Semiring F] (m c t : ℕ) : Spec :=
  boolBatchSpec F m c t ++ iterSpec (fun _ => Sumcheck.roundSpec F) (c + t)

/-- Intermediate statement emitted by `boolBatchStep` for the degree-3 Booleanity sumcheck. -/
abbrev BoolCheckStart (F : Type) (m c t : ℕ) : Type :=
  Σ _ : BoolBatchParam F m c t, Sumcheck.Claim F 0

private def boolResid (chunks : ChunkTable F m c t) (γ : Fin m → F)
    (x : Fin (c + t) → Bool) : F :=
  ∑ i : Fin m, γ i * (flatPairTable (chunks i) x * (flatPairTable (chunks i) x - 1))

/-- Batching and zero-check polynomial for `boolCheckCore`. -/
@[expose] noncomputable def boolSumcheckPoly (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) : MvPolynomial (Fin (c + t)) F :=
  eqPoly param.point *
    ∑ i : Fin m, C (param.weights i) *
      (multilinearExtension (flatPairTable (chunks i)) *
        (multilinearExtension (flatPairTable (chunks i)) - 1))

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_boolSumcheckPoly_le (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) (v : Fin (c + t)) :
    (boolSumcheckPoly chunks param).degreeOf v ≤ 3 := by
  have heq := degreeOf_eqPoly_le_one param.point v
  have hsum : (∑ i : Fin m, C (param.weights i) *
      (multilinearExtension (flatPairTable (chunks i)) *
        (multilinearExtension (flatPairTable (chunks i)) - 1))).degreeOf v ≤ 2 := by
    refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
    have hM := degreeOf_multilinearExtension_le_one (flatPairTable (chunks i)) v
    have hsub : (multilinearExtension (flatPairTable (chunks i)) - 1).degreeOf v ≤ 1 := by
      refine (degreeOf_sub_le v _ _).trans (max_le hM ?_)
      rw [← C_1, degreeOf_C]
      exact Nat.zero_le 1
    have hmul : (multilinearExtension (flatPairTable (chunks i)) *
        (multilinearExtension (flatPairTable (chunks i)) - 1)).degreeOf v ≤ 2 :=
      (degreeOf_mul_le v _ _).trans (by omega)
    exact (degreeOf_C_mul_le _ _ _).trans hmul
  exact (degreeOf_mul_le v _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_boolSumcheckPoly_zero (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (boolSumcheckPoly chunks param) r0 =
      eval param.point (multilinearExtension (boolResid chunks param.weights)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [boolSumcheckPoly, boolResid, map_mul, map_sum, eval_C, map_sub, map_one,
    eval_multilinearExtension, mul_comm]

/-- Final evaluation target of `boolCheckCore` in terms of the `m` chunk polynomial evaluations at
`claim.challenges`. -/
@[expose] noncomputable def boolCheckTarget (chunks : ChunkTable F m c t)
    (out : BoolCheckEnd F m c t) : Prop :=
  let ⟨param, claim⟩ := out
  eval claim.challenges (eqPoly param.point) *
    ∑ i : Fin m, param.weights i *
      (eval claim.challenges (multilinearExtension (flatPairTable (chunks i))) *
        (eval claim.challenges (multilinearExtension (flatPairTable (chunks i))) - 1)) =
    claim.value

omit [Fintype F] [DecidableEq F] in
private lemma eval_boolSumcheckPoly_eq (chunks : ChunkTable F m c t)
    (param : BoolBatchParam F m c t) (r : Fin (c + t) → F) :
    eval r (boolSumcheckPoly chunks param) =
      eval r (eqPoly param.point) *
        ∑ i : Fin m, param.weights i *
          (eval r (multilinearExtension (flatPairTable (chunks i))) *
            (eval r (multilinearExtension (flatPairTable (chunks i))) - 1)) := by
  simp only [boolSumcheckPoly, map_mul, map_sum, eval_C, map_sub, map_one]

/-- Challenge-sampling stage of `boolCheckCore`: samples linear weights `γ` and zero-check point
`rx`. -/
@[expose] noncomputable def boolBatchStep (F : Type) [Field F] [Fintype F] (m c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (boolBatchSpec F m c t)
      Unit Unit (BoolCheckStart F m c t) Unit where
  prover _ _ :=
    pure (show (Fin m → F) →
        ProbOracleComp OracleSpec.empty
          ((Fin (c + t) → F) → ProbOracleComp OracleSpec.empty (BoolCheckStart F m c t × Unit)) from
      fun γ => pure fun rx => pure (⟨⟨γ, rx⟩, ⟨Fin.elim0, 0⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin m → F), ProbComp.uniform (Fin (c + t) → F), ())
      decide := fun _ ⟨γ, rx, _⟩ => pure (some ⟨⟨γ, rx⟩, ⟨Fin.elim0, 0⟩⟩) }

omit [DecidableEq F] in
private theorem boolBatchStep_complete (chunks : ChunkTable F m c t) :
    (boolBatchStep F m c t).Complete World.plain (fun _ _ => AllChunksBoolean chunks)
      (fun x _ => x.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks x.1) 0)) 0 := by
  intro _ _ hbool
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [boolBatchStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ => ?_
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun rx => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0
  rw [partialSum_boolSumcheckPoly_zero]
  have hzero : boolResid chunks γ = 0 := by
    funext x
    exact Finset.sum_eq_zero fun i _ => by
      simp [flatPairTable, hbool i (leftPair x) (rightPair x)]
  rw [show multilinearExtension (boolResid chunks γ) = 0 from
    (multilinearExtension_eq_zero_iff _).mpr (fun x => congrFun hzero x), map_zero]

omit [DecidableEq F] in
private theorem boolBatchStep_rbrSound (chunks : ChunkTable F m c t) :
    (boolBatchStep F m c t).verifier.RbrSound
      {_u : Unit | AllChunksBoolean chunks}
      {x | x.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks x.1) 0)}
      (1 / (Fintype.card F : ℝ≥0∞), ((c + t : ℕ) : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun _ p => match p with
    | none => AllChunksBoolean chunks
    | some (γ, none) => ∀ x, boolResid chunks γ x = 0
    | some (γ, some (rx, _)) => Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0,
    fun _ hnb h => hnb h, fun _ =>
      ⟨fun hnb => ?_, fun γ => ⟨fun hS => ?_, fun rx hS ⟨y, hy, hout⟩ => ?_⟩⟩⟩
  · change (ProbComp.eval (ProbComp.uniform (Fin m → F))).toOuterMeasure
        {γ | ∀ x, boolResid chunks γ x = 0} ≤ 1 / (Fintype.card F : ℝ≥0∞)
    have hex : ∃ i₀ k₀ j₀, chunks i₀ k₀ j₀ * (chunks i₀ k₀ j₀ - 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnb hall
    obtain ⟨i₀, k₀, j₀, hne⟩ := hex
    let x₀ := Fin.append k₀ j₀
    have hsub : {γ : Fin m → F | ∀ x, boolResid chunks γ x = 0} ⊆
        {γ : Fin m → F | ∑ i : Fin m, γ i *
          (flatPairTable (chunks i) x₀ * (flatPairTable (chunks i) x₀ - 1)) = 0} :=
      fun γ hγ => hγ x₀
    have hne' : flatPairTable (chunks i₀) x₀ * (flatPairTable (chunks i₀) x₀ - 1) ≠ 0 := by
      simpa only [x₀, flatPairTable_append] using hne
    rw [ProbComp.eval_uniform]
    exact (MeasureTheory.measure_mono hsub).trans_eq
      (toOuterMeasure_uniform_linearComb_eq_zero hne')
  · change (ProbComp.eval (ProbComp.uniform (Fin (c + t) → F))).toOuterMeasure
        {rx | Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0} ≤
      ((c + t : ℕ) : ℝ≥0∞) / Fintype.card F
    have hne : multilinearExtension (boolResid chunks γ) ≠ 0 := by
      intro h0
      exact hS ((multilinearExtension_eq_zero_iff _).mp h0)
    have hset : {rx : Fin (c + t) → F |
          Sumcheck.partialSum (boolSumcheckPoly chunks ⟨γ, rx⟩) Fin.elim0 = 0} =
        {rx | eval rx (multilinearExtension (boolResid chunks γ)) = 0} := by
      ext rx
      simp only [Set.mem_ofPred_eq, partialSum_boolSumcheckPoly_zero]
    rw [hset]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin (c + t)))
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

/-- Witness-independent verifier for `boolCheckCore`. -/
@[expose] noncomputable def boolCheckCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m c t : ℕ) :
    Verifier OracleSpec.empty (boolCheckSpec F m c t) Unit (BoolCheckEnd F m c t) :=
  (boolBatchStep F m c t).verifier.append
    (Sumcheck.bundleVerifier F (BoolBatchParam F m c t) 3 (c + t))

/-- Batched Booleanity check core reduction on `m` chunk tables of size `2^c × 2^t`. -/
@[expose] noncomputable def boolCheckCore (chunks : ChunkTable F m c t) :
    Reduction OracleSpec.empty OracleSpec.empty (boolCheckSpec F m c t)
      Unit Unit (BoolCheckEnd F m c t) Unit :=
  (boolBatchStep F m c t).append (Sumcheck.bundleRounds 3 (boolSumcheckPoly chunks) (c + t))

/-- The verifier of `boolCheckCore chunks` is identically `boolCheckCoreVerifier F m c t`. -/
theorem boolCheckCore_verifier_eq (chunks : ChunkTable F m c t) :
    (boolCheckCore chunks).verifier = boolCheckCoreVerifier F m c t := by
  simp only [boolCheckCore, boolCheckCoreVerifier, Reduction.append, Sumcheck.bundleRounds_verifier]

/-- Per-challenge round-by-round soundness error profile of `boolCheckCore`. -/
@[expose] noncomputable def boolCheckCoreRbrError (F : Type) [Field F] [Fintype F]
    (m c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (boolCheckSpec F m c t) :=
  PerChallenge.append _ _
    (1 / (Fintype.card F : ℝ≥0∞), ((c + t : ℕ) : ℝ≥0∞) / Fintype.card F, ())
    (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) (c + t))

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `boolCheckCore`: `(4 * (c + t) + 1) / |F|`. -/
theorem sum_boolCheckCoreRbrError :
    PerChallenge.sum (boolCheckSpec F m c t) (boolCheckCoreRbrError F m c t) =
      ((4 * (c + t) + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [boolCheckCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

omit [Fintype F] [DecidableEq F] in
private lemma mem_boolEndLang_iff (chunks : ChunkTable F m c t) (out : BoolCheckEnd F m c t) :
    out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t)) ↔
      boolCheckTarget chunks out := by
  rcases out with ⟨param, claim⟩
  simp only [language, Sumcheck.rel, Sumcheck.partialSum_self, Set.mem_ofPred_eq,
    eval_boolSumcheckPoly_eq, boolCheckTarget, exists_const]

/-- Perfect completeness of `boolCheckCore`. -/
theorem boolCheckCore_complete (chunks : ChunkTable F m c t) :
    (boolCheckCore chunks).Complete World.plain (fun _ _ => AllChunksBoolean chunks)
      (fun out _ => boolCheckTarget chunks out) 0 := by
  have hsc := Sumcheck.bundleRounds_complete 3 (le_rfl (a := c + t)) (boolSumcheckPoly chunks)
    (degreeOf_boolSumcheckPoly_le chunks)
  have hAll : (boolCheckCore chunks).Complete World.plain (fun _ _ => AllChunksBoolean chunks)
      (fun out _ => out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t))) 0 := by
    unfold boolCheckCore
    simpa only [add_zero] using (boolBatchStep_complete chunks).append hsc
  simpa only [mem_boolEndLang_iff] using hAll

/-- Round-by-round soundness of `boolCheckCoreVerifier F m c t`. -/
theorem boolCheckCore_rbrSound (chunks : ChunkTable F m c t) :
    (boolCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksBoolean chunks}
      {out | boolCheckTarget chunks out}
      (boolCheckCoreRbrError F m c t) := by
  have hsc := Sumcheck.bundleRounds_rbrSound 3 (le_rfl (a := c + t)) (boolSumcheckPoly chunks)
    (degreeOf_boolSumcheckPoly_le chunks)
  have hAll : (boolCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksBoolean chunks}
      {out | out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t))}
      (boolCheckCoreRbrError F m c t) := by
    rw [← boolCheckCore_verifier_eq chunks]
    exact (boolBatchStep_rbrSound chunks).append hsc
  have hlang : {out : BoolCheckEnd F m c t |
        out.2 ∈ language (Sumcheck.rel (boolSumcheckPoly chunks out.1) (c + t))} =
      {out | boolCheckTarget chunks out} :=
    Set.ext (mem_boolEndLang_iff chunks)
  rwa [← hlang]

end BoolCheck

/-! ### Section 6: Batched Hamming-Weight-1 Check Reduction (`hammingCheckCore`) -/

section HammingCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m c t : ℕ}

/-- Challenges sampled in the batching stage of `hammingCheckCore`: linear weights across the `m`
chunks and a random cycle point on `F^t`. -/
structure HammingBatchParam (F : Type) (m t : ℕ) where
  /-- Random linear combination weights across the `m` chunk tables. -/
  weights : Fin m → F
  /-- Random cycle evaluation point on `F^t`. -/
  cyclePoint : Fin t → F

/-- Round specification for the challenge-sampling stage of `hammingCheckCore`. -/
abbrev hammingBatchSpec (F : Type) (m t : ℕ) : Spec :=
  [.verifier (Fin m → F), .verifier (Fin t → F)]

/-- Output statement of `hammingCheckCore`: the batching parameters together with the final
sumcheck evaluation claim at a random chunk address point `rK : Fin c → F`. -/
abbrev HammingCheckEnd (F : Type) (m c t : ℕ) : Type :=
  Σ _ : HammingBatchParam F m t, Sumcheck.Claim F c

/-- Combined round specification of `hammingCheckCore`: challenge sampling followed by `c` rounds
of degree-1 sumcheck. -/
abbrev hammingCheckSpec (F : Type) [Semiring F] (m c t : ℕ) : Spec :=
  hammingBatchSpec F m t ++ iterSpec (fun _ => Sumcheck.roundSpec F) c

/-- Intermediate statement emitted by `hammingBatchStep` for the degree-1 Hamming sumcheck. -/
abbrev HammingCheckStart (F : Type) (m t : ℕ) : Type :=
  Σ _ : HammingBatchParam F m t, Sumcheck.Claim F 0

private def hammingResid (chunks : ChunkTable F m c t) (γ : Fin m → F) (j : CycleIdx t) : F :=
  ∑ i : Fin m, γ i * ((∑ k : ChunkIdx c, chunks i k j) - 1)

/-- Partial multilinear extension of a chunk table `M` with its cycle variable fixed to `rJ`. -/
@[expose] noncomputable def chunkPartialAtCycle (M : ChunkIdx c → CycleIdx t → F)
    (rJ : Fin t → F) : MvPolynomial (Fin c) F :=
  multilinearExtension fun k => eval rJ (multilinearExtension fun j => M k j)

/-- Batched Hamming-weight-1 sumcheck polynomial for `hammingCheckCore`. -/
@[expose] noncomputable def hammingSumcheckPoly (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) : MvPolynomial (Fin c) F :=
  ∑ i : Fin m, C (param.weights i) * chunkPartialAtCycle (chunks i) param.cyclePoint

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_hammingSumcheckPoly_le (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) (v : Fin c) :
    (hammingSumcheckPoly chunks param).degreeOf v ≤ 1 := by
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ v)

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_hammingSumcheckPoly_sub (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (hammingSumcheckPoly chunks param) r0 - ∑ i : Fin m, param.weights i =
      eval param.cyclePoint (multilinearExtension (hammingResid chunks param.weights)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    eval_multilinearExtension_eq_sum_eqPoly]
  have hlhs :
      ∑ k : ChunkIdx c, eval (bitPoint (R := F) k) (hammingSumcheckPoly chunks param) =
        ∑ i : Fin m, param.weights i *
          ∑ j : CycleIdx t, (∑ k : ChunkIdx c, chunks i k j) *
            eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) := by
    simp only [hammingSumcheckPoly, chunkPartialAtCycle, map_sum, map_mul, eval_C,
      eval_multilinearExtension]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [eval_multilinearExtension_eq_sum_eqPoly]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  rw [hlhs, ← Finset.sum_sub_distrib]
  have hrhs :
      ∑ j : CycleIdx t, hammingResid chunks param.weights j *
          eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) =
        ∑ i : Fin m, param.weights i *
          ((∑ j : CycleIdx t, (∑ k : ChunkIdx c, chunks i k j) *
              eval (bitPoint (R := F) j) (eqPoly param.cyclePoint)) - 1) := by
    have hsum :
        ∑ j : CycleIdx t, hammingResid chunks param.weights j *
            eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) =
          ∑ i : Fin m, ∑ j : CycleIdx t,
            param.weights i * ((∑ k : ChunkIdx c, chunks i k j) - 1) *
              eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) := by
      simp only [hammingResid, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hones : ∑ j : CycleIdx t, eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) = 1 :=
      sum_eval_eqPoly_bitPoint param.cyclePoint
    calc ∑ j : CycleIdx t,
            param.weights i * ((∑ k : ChunkIdx c, chunks i k j) - 1) *
              eval (bitPoint (R := F) j) (eqPoly param.cyclePoint)
        = param.weights i * ∑ j : CycleIdx t,
            ((∑ k : ChunkIdx c, chunks i k j) *
              eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) -
              eval (bitPoint (R := F) j) (eqPoly param.cyclePoint)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = param.weights i *
            ((∑ j : CycleIdx t, (∑ k : ChunkIdx c, chunks i k j) *
                eval (bitPoint (R := F) j) (eqPoly param.cyclePoint)) - 1) := by
          rw [Finset.sum_sub_distrib, hones]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Final evaluation target of `hammingCheckCore` in terms of the `m` chunk polynomial evaluations
at `(claim.challenges, param.cyclePoint)`. -/
@[expose] noncomputable def hammingCheckTarget (chunks : ChunkTable F m c t)
    (out : HammingCheckEnd F m c t) : Prop :=
  let ⟨param, claim⟩ := out
  ∑ i : Fin m, param.weights i *
      eval (Fin.append claim.challenges param.cyclePoint)
        (multilinearExtension (flatPairTable (chunks i))) =
    claim.value

omit [Fintype F] [DecidableEq F] in
private lemma eval_hammingSumcheckPoly_eq (chunks : ChunkTable F m c t)
    (param : HammingBatchParam F m t) (rK : Fin c → F) :
    eval rK (hammingSumcheckPoly chunks param) =
      ∑ i : Fin m, param.weights i *
        eval (Fin.append rK param.cyclePoint)
          (multilinearExtension (flatPairTable (chunks i))) := by
  simp only [hammingSumcheckPoly, chunkPartialAtCycle, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_flatPairTable_right]

/-- Challenge-sampling stage of `hammingCheckCore`: samples linear weights `γ` and cycle point
`rJ`. -/
@[expose] noncomputable def hammingBatchStep (F : Type) [Field F] [Fintype F] (m t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (hammingBatchSpec F m t)
      Unit Unit (HammingCheckStart F m t) Unit where
  prover _ _ :=
    pure (show (Fin m → F) →
        ProbOracleComp OracleSpec.empty
          ((Fin t → F) → ProbOracleComp OracleSpec.empty (HammingCheckStart F m t × Unit)) from
      fun γ => pure fun rJ => pure (⟨⟨γ, rJ⟩, ⟨Fin.elim0, ∑ i : Fin m, γ i⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin m → F), ProbComp.uniform (Fin t → F), ())
      decide := fun _ ⟨γ, rJ, _⟩ => pure (some ⟨⟨γ, rJ⟩, ⟨Fin.elim0, ∑ i : Fin m, γ i⟩⟩) }

omit [DecidableEq F] in
private theorem hammingBatchStep_complete (chunks : ChunkTable F m c t) :
    (hammingBatchStep F m t).Complete World.plain (fun _ _ => AllChunksHammingOne chunks)
      (fun x _ => x.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks x.1) 0)) 0 := by
  intro _ _ hham
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [hammingBatchStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ => ?_
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun rJ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 = ∑ i : Fin m, γ i
  rw [← sub_eq_zero, partialSum_hammingSumcheckPoly_sub]
  have hzero : hammingResid chunks γ = 0 := by
    funext j
    exact Finset.sum_eq_zero fun i _ => by simp [hham i j]
  rw [show multilinearExtension (hammingResid chunks γ) = 0 from
    (multilinearExtension_eq_zero_iff _).mpr (fun j => congrFun hzero j), map_zero]

omit [DecidableEq F] in
private theorem hammingBatchStep_rbrSound (chunks : ChunkTable F m c t) :
    (hammingBatchStep F m t).verifier.RbrSound
      {_u : Unit | AllChunksHammingOne chunks}
      {x | x.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks x.1) 0)}
      (1 / (Fintype.card F : ℝ≥0∞), (t : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun _ p => match p with
    | none => AllChunksHammingOne chunks
    | some (γ, none) => ∀ j, hammingResid chunks γ j = 0
    | some (γ, some (rJ, _)) =>
        Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 = ∑ i : Fin m, γ i,
    fun _ hnh h => hnh h, fun _ =>
      ⟨fun hnh => ?_, fun γ => ⟨fun hS => ?_, fun rJ hS ⟨y, hy, hout⟩ => ?_⟩⟩⟩
  · change (ProbComp.eval (ProbComp.uniform (Fin m → F))).toOuterMeasure
        {γ | ∀ j, hammingResid chunks γ j = 0} ≤ 1 / (Fintype.card F : ℝ≥0∞)
    have hex : ∃ i₀ j₀, (∑ k : ChunkIdx c, chunks i₀ k j₀) - 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnh fun i j => sub_eq_zero.mp (hall i j)
    obtain ⟨i₀, j₀, hne⟩ := hex
    have hsub : {γ : Fin m → F | ∀ j, hammingResid chunks γ j = 0} ⊆
        {γ : Fin m → F | ∑ i : Fin m, γ i * ((∑ k : ChunkIdx c, chunks i k j₀) - 1) = 0} :=
      fun γ hγ => hγ j₀
    rw [ProbComp.eval_uniform]
    exact (MeasureTheory.measure_mono hsub).trans_eq
      (toOuterMeasure_uniform_linearComb_eq_zero hne)
  · change (ProbComp.eval (ProbComp.uniform (Fin t → F))).toOuterMeasure
        {rJ | Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 =
          ∑ i : Fin m, γ i} ≤ (t : ℝ≥0∞) / Fintype.card F
    have hne : multilinearExtension (hammingResid chunks γ) ≠ 0 := by
      intro h0
      exact hS ((multilinearExtension_eq_zero_iff _).mp h0)
    have hset : {rJ : Fin t → F |
          Sumcheck.partialSum (hammingSumcheckPoly chunks ⟨γ, rJ⟩) Fin.elim0 =
            ∑ i : Fin m, γ i} =
        {rJ | eval rJ (multilinearExtension (hammingResid chunks γ)) = 0} := by
      ext rJ
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sub_eq_zero,
        partialSum_hammingSumcheckPoly_sub]
    rw [hset]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin t))
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

/-- Witness-independent verifier for `hammingCheckCore`. -/
@[expose] noncomputable def hammingCheckCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m c t : ℕ) :
    Verifier OracleSpec.empty (hammingCheckSpec F m c t) Unit (HammingCheckEnd F m c t) :=
  (hammingBatchStep F m t).verifier.append
    (Sumcheck.bundleVerifier F (HammingBatchParam F m t) 1 c)

/-- Batched Hamming-weight-1 check core reduction on `m` chunk tables of size `2^c × 2^t`. -/
@[expose] noncomputable def hammingCheckCore (chunks : ChunkTable F m c t) :
    Reduction OracleSpec.empty OracleSpec.empty (hammingCheckSpec F m c t)
      Unit Unit (HammingCheckEnd F m c t) Unit :=
  (hammingBatchStep F m t).append (Sumcheck.bundleRounds 1 (hammingSumcheckPoly chunks) c)

/-- The verifier of `hammingCheckCore chunks` is identically `hammingCheckCoreVerifier F m c t`. -/
theorem hammingCheckCore_verifier_eq (chunks : ChunkTable F m c t) :
    (hammingCheckCore chunks).verifier = hammingCheckCoreVerifier F m c t := by
  simp only [hammingCheckCore, hammingCheckCoreVerifier, Reduction.append,
    Sumcheck.bundleRounds_verifier]

/-- Per-challenge round-by-round soundness error profile of `hammingCheckCore`. -/
@[expose] noncomputable def hammingCheckCoreRbrError (F : Type) [Field F] [Fintype F]
    (m c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (hammingCheckSpec F m c t) :=
  PerChallenge.append _ _
    (1 / (Fintype.card F : ℝ≥0∞), (t : ℝ≥0∞) / Fintype.card F, ())
    (PerChallenge.iterate (fun _ => (((1 : ℕ) : ℝ≥0∞) / Fintype.card F, ())) c)

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `hammingCheckCore`: `(c + t + 1) / |F|`. -/
theorem sum_hammingCheckCoreRbrError :
    PerChallenge.sum (hammingCheckSpec F m c t) (hammingCheckCoreRbrError F m c t) =
      ((c + t + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [hammingCheckCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

omit [Fintype F] [DecidableEq F] in
private lemma mem_hammingEndLang_iff (chunks : ChunkTable F m c t)
    (out : HammingCheckEnd F m c t) :
    out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c) ↔
      hammingCheckTarget chunks out := by
  rcases out with ⟨param, claim⟩
  simp only [language, Sumcheck.rel, Sumcheck.partialSum_self, Set.mem_ofPred_eq,
    eval_hammingSumcheckPoly_eq, hammingCheckTarget, exists_const]

/-- Perfect completeness of `hammingCheckCore`. -/
theorem hammingCheckCore_complete (chunks : ChunkTable F m c t) :
    (hammingCheckCore chunks).Complete World.plain (fun _ _ => AllChunksHammingOne chunks)
      (fun out _ => hammingCheckTarget chunks out) 0 := by
  have hsc := Sumcheck.bundleRounds_complete 1 (le_rfl (a := c)) (hammingSumcheckPoly chunks)
    (degreeOf_hammingSumcheckPoly_le chunks)
  have hAll : (hammingCheckCore chunks).Complete World.plain (fun _ _ => AllChunksHammingOne chunks)
      (fun out _ => out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c)) 0 := by
    unfold hammingCheckCore
    simpa only [add_zero] using (hammingBatchStep_complete chunks).append hsc
  simpa only [mem_hammingEndLang_iff] using hAll

/-- Round-by-round soundness of `hammingCheckCoreVerifier F m c t`. -/
theorem hammingCheckCore_rbrSound (chunks : ChunkTable F m c t) :
    (hammingCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksHammingOne chunks}
      {out | hammingCheckTarget chunks out}
      (hammingCheckCoreRbrError F m c t) := by
  have hsc := Sumcheck.bundleRounds_rbrSound 1 (le_rfl (a := c)) (hammingSumcheckPoly chunks)
    (degreeOf_hammingSumcheckPoly_le chunks)
  have hAll : (hammingCheckCoreVerifier F m c t).RbrSound
      {_u : Unit | AllChunksHammingOne chunks}
      {out | out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c)}
      (hammingCheckCoreRbrError F m c t) := by
    rw [← hammingCheckCore_verifier_eq chunks]
    exact (hammingBatchStep_rbrSound chunks).append hsc
  have hlang : {out : HammingCheckEnd F m c t |
        out.2 ∈ language (Sumcheck.rel (hammingSumcheckPoly chunks out.1) c)} =
      {out | hammingCheckTarget chunks out} :=
    Set.ext (mem_hammingEndLang_iff chunks)
  rwa [← hlang]

end HammingCheck

/-! ### Section 7: Combined One-Hot Check Core (`oneHotCheckCore`) -/

section OneHotCheck

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m c t : ℕ}

/-- Combined round specification of `oneHotCheckCore`: batched Booleanity followed by batched
Hamming-weight-1 check. -/
abbrev oneHotCheckSpec (F : Type) [Semiring F] (m c t : ℕ) : Spec :=
  boolCheckSpec F m c t ++ hammingCheckSpec F m c t

/-- Output statement of `oneHotCheckCore`: Booleanity evaluation target and Hamming-weight-1
evaluation target. -/
abbrev OneHotCheckEnd (F : Type) (m c t : ℕ) : Type :=
  BoolCheckEnd F m c t × HammingCheckEnd F m c t

/-- Combined output evaluation target for `oneHotCheckCore`. -/
@[expose] noncomputable def oneHotCheckTarget (chunks : ChunkTable F m c t)
    (out : OneHotCheckEnd F m c t) : Prop :=
  boolCheckTarget chunks out.1 ∧ hammingCheckTarget chunks out.2

/-- Witness-independent verifier for `oneHotCheckCore`. -/
@[expose] noncomputable def oneHotCheckCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m c t : ℕ) :
    Verifier OracleSpec.empty (oneHotCheckSpec F m c t) (Unit × Unit) (OneHotCheckEnd F m c t) :=
  (boolCheckCoreVerifier F m c t).seqProd (hammingCheckCoreVerifier F m c t)

/-- Combined batched one-hot check core reduction (`boolCheckCore.seqProd hammingCheckCore`). -/
@[expose] noncomputable def oneHotCheckCore (chunks : ChunkTable F m c t) :
    Reduction OracleSpec.empty OracleSpec.empty (oneHotCheckSpec F m c t)
      (Unit × Unit) (Unit × Unit) (OneHotCheckEnd F m c t) (Unit × Unit) :=
  (boolCheckCore chunks).seqProd (hammingCheckCore chunks)

/-- The verifier of `oneHotCheckCore chunks` is identically `oneHotCheckCoreVerifier F m c t`. -/
theorem oneHotCheckCore_verifier_eq (chunks : ChunkTable F m c t) :
    (oneHotCheckCore chunks).verifier = oneHotCheckCoreVerifier F m c t := by
  simp only [oneHotCheckCore, oneHotCheckCoreVerifier, Reduction.seqProd, Verifier.seqProd,
    Reduction.append, Reduction.liftFirst, Reduction.liftSecond,
    boolCheckCore_verifier_eq, hammingCheckCore_verifier_eq]

/-- Per-challenge round-by-round soundness error profile of `oneHotCheckCore`. -/
@[expose] noncomputable def oneHotCheckCoreRbrError (F : Type) [Field F] [Fintype F]
    (m c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (oneHotCheckSpec F m c t) :=
  PerChallenge.append _ _ (boolCheckCoreRbrError F m c t) (hammingCheckCoreRbrError F m c t)

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `oneHotCheckCore`: `(5 * c + 5 * t + 2) / |F|`. -/
theorem sum_oneHotCheckCoreRbrError :
    PerChallenge.sum (oneHotCheckSpec F m c t) (oneHotCheckCoreRbrError F m c t) =
      ((5 * c + 5 * t + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [oneHotCheckCoreRbrError, PerChallenge.sum_append, sum_boolCheckCoreRbrError,
    sum_hammingCheckCoreRbrError]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Perfect completeness of `oneHotCheckCore` whenever `AllChunksOneHot chunks`. -/
theorem oneHotCheckCore_complete (chunks : ChunkTable F m c t) :
    (oneHotCheckCore chunks).Complete World.plain
      (fun _ _ => AllChunksOneHot chunks)
      (fun out _ => oneHotCheckTarget chunks out) 0 := by
  have hprod := (boolCheckCore_complete chunks).seqProd (hammingCheckCore_complete chunks)
  simp only [add_zero] at hprod
  intro x w hone
  have hbh : relProd (fun (_ : Unit) (_ : Unit) => AllChunksBoolean chunks)
      (fun (_ : Unit) (_ : Unit) => AllChunksHammingOne chunks) x w :=
    ⟨fun i k j => (hone i j).boolean k, fun i j => (hone i j).sum_eq_one⟩
  unfold oneHotCheckCore
  exact hprod x w hbh

/-- Round-by-round soundness of `oneHotCheckCoreVerifier F m c t` whenever
`ringChar F = 0 ∨ 2 ^ c ≤ ringChar F`. -/
theorem oneHotCheckCore_rbrSound (hchar : ringChar F = 0 ∨ 2 ^ c ≤ ringChar F)
    (chunks : ChunkTable F m c t) :
    (oneHotCheckCoreVerifier F m c t).RbrSound
      {_u : Unit × Unit | AllChunksOneHot chunks}
      {out | oneHotCheckTarget chunks out}
      (oneHotCheckCoreRbrError F m c t) := by
  have hprod := (boolCheckCore_rbrSound chunks).seqProd (hammingCheckCore_rbrSound chunks)
  have hin : ({_u : Unit | AllChunksBoolean chunks} ×ˢ {_u : Unit | AllChunksHammingOne chunks}) =
      {_u : Unit × Unit | AllChunksOneHot chunks} := by
    ext ⟨_, _⟩
    simp only [Set.mem_prod, Set.mem_ofPred_eq, allChunksOneHot_iff hchar]
  have hout : ({out : BoolCheckEnd F m c t | boolCheckTarget chunks out} ×ˢ
        {out : HammingCheckEnd F m c t | hammingCheckTarget chunks out}) =
      {out | oneHotCheckTarget chunks out} := by
    ext ⟨_, _⟩
    rfl
  unfold oneHotCheckCoreVerifier oneHotCheckCoreRbrError
  simpa only [hin, hout] using hprod

end OneHotCheck

/-! ### Section 8: Generic Round-0 Prover Oracle Wrapper and Batch Query Helper -/

section ProverOracleWrapper

variable {M : Type} (I : OracleInterface M) {bodySpec : Spec}
  {Stmt WitIn BodyOut WitOut : Type}

/-- Answer handler for a Round-0 oracle message `msg : M` followed by a body transcript `τ`. -/
@[expose] def answerProverOracle (msg : M) (τ : Transcript bodySpec) :
    (q : Empty ⊕ MsgQuery (.prover M I :: bodySpec)) →
      (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) q :=
  OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
    (Transcript.answer (.prover M I :: bodySpec) (msg, τ))

/-- Lift a body verifier decision to the specification prefixed by a Round-0 prover oracle. -/
@[expose] def liftOracleBodyDecision {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec bodySpec) α) :
    OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun q => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inl q))
      (fun q => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inr (.inr q))))
    p

/-- Evaluating a lifted body decision ignores the Round-0 oracle message and uses `τ`. -/
theorem interpret_liftOracleBodyDecision {α : Type} (msg : M) (τ : Transcript bodySpec)
    (p : OracleComp (OracleSpec.empty ⊕ₒ msgSpec bodySpec) α) :
    OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (liftOracleBodyDecision I p) =
      OracleComp.interpret (m := Id)
        (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim) (Transcript.answer bodySpec τ))
        p := by
  refine (OracleComp.interpret_interpret (m := Id) _ _ _).trans ?_
  refine congrArg (OracleComp.interpret · p) (funext fun q => ?_)
  rcases q with e | _
  · exact e.elim
  · rfl

/-- Query a finite vector of `k` queries against a uniform-response Round-0 prover oracle `I`. -/
@[expose] def queryOracleFin {Resp : Type} (hresp : ∀ q : I.Query, I.Response q = Resp) :
    (k : ℕ) → (Fin k → I.Query) →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (Fin k → Resp)
  | 0, _ => pure Fin.elim0
  | k + 1, qs => do
    let headRaw ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) (.inr (.inl (qs 0)))
    let head : Resp := cast (hresp (qs 0)) headRaw
    let tail ← queryOracleFin hresp k (fun i => qs i.succ)
    return Fin.cons head tail

/-- Interpreting `queryOracleFin` under `answerProverOracle` evaluates `I.answer msg` pointwise. -/
theorem interpret_queryOracleFin {Resp : Type} (hresp : ∀ q : I.Query, I.Response q = Resp)
    (msg : M) (τ : Transcript bodySpec) :
    ∀ (k : ℕ) (qs : Fin k → I.Query),
      OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (queryOracleFin I hresp k qs) =
        fun i => cast (hresp (qs i)) (I.answer msg (qs i))
  | 0, _ => by
    funext i
    exact i.elim0
  | k + 1, qs => by
    simp only [queryOracleFin, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, interpret_queryOracleFin hresp msg τ k]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Verifier wrapping a body verifier `bodyV` behind a Round-0 prover oracle `I` and a final
oracle check `check`. -/
@[expose] def withProverOracleVerifier
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool) :
    Verifier OracleSpec.empty (.prover M I :: bodySpec) Stmt Unit where
  samplers := bodyV.samplers
  decide x c := do
    match ← liftOracleBodyDecision I (bodyV.decide x c) with
    | none => return none
    | some out =>
      let ok ← check out
      return if ok = true then some () else none

/-- Output characterization of `withProverOracleVerifier`. -/
theorem outputOn_withProverOracleVerifier
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool)
    (x : Stmt) (msg : M) (τ : Transcript bodySpec) :
    (withProverOracleVerifier I bodyV check).outputOn x (msg, τ) =
      match bodyV.outputOn x τ with
      | none => none
      | some out =>
        if (OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (check out)).run = true
          then some () else none := by
  change OracleComp.interpret (m := Id) (answerProverOracle I msg τ)
      ((withProverOracleVerifier I bodyV check).decide x _) = _
  simp only [withProverOracleVerifier]
  refine (OracleComp.interpret_bind (m := Id) _ _ _).trans ?_
  rw [interpret_liftOracleBodyDecision]
  change OracleComp.interpret (m := Id) (answerProverOracle I msg τ)
      (match bodyV.outputOn x τ with
        | none => pure none
        | some out => do
          let ok ← check out
          pure (if ok = true then some () else none)) = _
  cases bodyV.outputOn x τ with
  | none => rfl
  | some out =>
    exact (OracleComp.interpret_bind (m := Id) _ _ _).trans rfl

/-- Reduction wrapping a prover-oracle-parameterized body reduction `bodyR` behind a Round-0 oracle
message computed by `honestMsg`. -/
@[expose] def withProverOracle
    (honestMsg : Stmt → WitIn → M)
    (bodyR : M → Reduction OracleSpec.empty OracleSpec.empty bodySpec Stmt Unit BodyOut WitOut)
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool) :
    Reduction OracleSpec.empty OracleSpec.empty (.prover M I :: bodySpec) Stmt WitIn Unit Unit where
  prover x w :=
    let msg := honestMsg x w
    pure (show ProbOracleComp OracleSpec.empty
        (M × ProverStrategy (ProbOracleComp OracleSpec.empty) bodySpec (Unit × Unit)) from do
      let st ← (bodyR msg).prover x ()
      let st' ← ProverStrategy.bindLeaf bodySpec st fun _ _ => pure ((), ())
      return (msg, st'))
  verifier := withProverOracleVerifier I bodyV check

/-- Perfect completeness of `withProverOracle` given body completeness and check soundness. -/
theorem withProverOracle_complete
    (honestMsg : Stmt → WitIn → M)
    (bodyR : M → Reduction OracleSpec.empty OracleSpec.empty bodySpec Stmt Unit BodyOut WitOut)
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt BodyOut)
    (hV : ∀ msg, (bodyR msg).verifier = bodyV)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool)
    (rel : Stmt → WitIn → Prop) (bodyRel : M → Stmt → Prop) (target : M → BodyOut → Prop)
    (hHonest : ∀ x w, rel x w → bodyRel (honestMsg x w) x)
    (hCheck : ∀ msg τ out, target msg out →
      (OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (check out)).run = true)
    (hComp : ∀ msg, (bodyR msg).Complete World.plain (fun x _ => bodyRel msg x)
      (fun out _ => target msg out) 0) :
    (withProverOracle I honestMsg bodyR bodyV check).Complete World.plain rel Accept 0 := by
  intro x w hxw
  let msg := honestMsg x w
  have hlaw :
      plainLaw ((withProverOracle I honestMsg bodyR bodyV check).prover x w >>=
          runStrategy (.prover M I :: bodySpec) bodyV.samplers) =
        (plainLaw ((bodyR msg).prover x () >>=
            runStrategy bodySpec (bodyR msg).verifier.samplers)).map
          fun r => ((msg, r.1), ((), ())) := by
    rw [hV msg]
    simp only [withProverOracle, msg, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.map_bind]
    congr 1
    funext st
    rw [← PMF.bind_bind, ← plainLaw_bind, plainLaw_bindLeaf_pure_run]
    simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    rfl
  have hbody := hComp msg x () (hHonest x w hxw)
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hbody ⊢
  change (plainLaw ((withProverOracle I honestMsg bodyR bodyV check).prover x w >>=
      runStrategy _ bodyV.samplers)).toOuterMeasure _ ≤ 0
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) hbody
  rintro ⟨τ, out, _⟩ hr ⟨hout, htgt⟩
  dsimp only at hout htgt
  rw [hV msg] at hout
  apply hr
  refine ⟨?_, trivial⟩
  change (withProverOracleVerifier I bodyV check).outputOn x (msg, τ) = some ()
  rw [outputOn_withProverOracleVerifier, hout]
  exact ite_eq_left (hCheck msg τ out htgt)

/-- Straight-line round-by-round knowledge soundness of `withProverOracleVerifier` with extractor
`fun _ τ _ => extract τ.1`. -/
theorem withProverOracle_rbrKnowledgeSound
    (bodyV : Verifier OracleSpec.empty bodySpec Stmt BodyOut)
    (check : BodyOut →
      OracleComp (OracleSpec.empty ⊕ₒ msgSpec (.prover M I :: bodySpec)) Bool)
    (rel : Stmt → WitIn → Prop) (bodyRel : M → Stmt → Prop) (target : M → BodyOut → Prop)
    (extract : M → WitIn)
    (hExtract : ∀ msg x, bodyRel msg x → rel x (extract msg))
    (hCheckSound : ∀ msg τ out,
      (OracleComp.interpret (m := Id) (answerProverOracle I msg τ) (check out)).run = true →
      target msg out)
    {ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec}
    (hRbr : ∀ msg, bodyV.RbrSound {x | bodyRel msg x} {out | target msg out} ε) :
    (withProverOracleVerifier I bodyV check).RbrKnowledgeSound rel Accept
      (fun _ τ _ => extract τ.1) ε := by
  choose S hinit hround using hRbr
  unfold Verifier.RbrKnowledgeSound
  refine ⟨fun x p => match p with
      | none => False
      | some (msg, pb) => ¬ bodyRel msg x ∧ S msg x pb,
    fun _ => not_false, fun x => ⟨fun _ msg ⟨hnrel, hS⟩ => hinit msg x hnrel hS, fun msg => ?_⟩⟩
  by_cases hrel : bodyRel msg x
  · refine RbrFrom.congr (fun _ => by simp [hrel]) (fun τ => ?_)
      (rbrFrom_false bodySpec bodyV.samplers ε)
    exact ⟨False.elim, fun ⟨_, _, _, _, hnot⟩ => hnot (hExtract msg x hrel)⟩
  · refine RbrFrom.congr (fun _ => by simp [hrel]) (fun _ => Iff.rfl)
      (RbrFrom.mono_wins ?_ (hround msg x))
    rintro τ ⟨_, _, hout, _, _⟩
    rw [outputOn_withProverOracleVerifier] at hout
    rcases hb : bodyV.outputOn x τ with _ | out <;> simp only [hb] at hout
    · cases hout
    · split_ifs at hout with hchk
      exact ⟨out, hCheckSound msg τ out hchk, rfl⟩

end ProverOracleWrapper

end Cslib.Crypto.Protocols.TwistShout
