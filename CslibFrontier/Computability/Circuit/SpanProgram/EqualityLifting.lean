/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Computability.Pebbling.Pyramid
import CslibFrontier.Computability.Pebbling.Reversible
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality-Gadget Rank Lifting and Exponential Monotone Span Program Lower Bounds for `GEN_n`

This module proves an unconditional, characteristic-free, all-field exponential lower bound
`mSP_K(GEN_n) ≥ 2 ^ ((1 / 2) * n ^ (1 / 4))` for monotone span programs computing the monotone
generation problem `GEN_n` over every field `K` (including finite fields and characteristic `2`).

The proof follows the Nullstellensatz-to-monotone-span-program rank-lifting framework
(Robere–Pitassi–Rossman–Cook, FOCS 2016; Pitassi–Robere, STOC 2018, "Lifting Nullstellensatz to
Monotone Span Programs over Any Field"), combined with:

1. **Equality-gadget orthogonal-idempotent matrix lifting** (`eqProjOne`, `eqProjOrth`, `eqBlock`,
   `eqKronProj`, `eqLiftMatrix`, `mobiusWeight`, `rank_eqLiftMatrix_ge`, `rank_eqLiftMatrix_le`):
   Over any field `K` and gadget size `t ≥ 1` with `(t : K) ≠ 0`, `K^t = span(𝟏) ⊕ 𝟏^⊥` decomposes
   into orthogonal idempotents `eqProjOne K t` (rank `1`) and `eqProjOrth K t` (rank `t - 1`).
   Expanding the signed equality gadget block `eqBlock` in this basis gives an exact Kronecker
   spectral decomposition of `eqLiftMatrix w`, yielding:
   - a lower bound `(t - 1) ^ |V| ≤ (eqLiftMatrix w).rank` whenever `∑ z, w z ≠ 0`, and
   - an upper bound `∑ k ∈ Icc (r + 1) |V|, |V|.choose k * (t - 1) ^ (|V| - k)` whenever the
     superset sums `∑_{z ⊇ T} w z` vanish for all `|T| ≤ r`.
   Boolean Möbius inversion (`mobiusWeight`, `sum_mobiusWeight_superset`) converts any
   Nullstellensatz dual functional `L : Finset V → K` into weights `ψ = mobiusWeight L` with
   controlled superset sums. Choosing `t ∈ {4 * m + 1, 4 * m + 2}` so `(t : K) ≠ 0` (two
   consecutive natural numbers cannot both vanish in a field) makes the rank ratio exponential over
   every field `K`.
2. **Reversible-pebbling Nullstellensatz dual on the height-`h` pyramid `Π_h`**:
   The indicator `L(S) ∈ {0, 1}` of configurations `S ⊆ Π_h` reachable from `∅` in Bennett's
   reversible pebble game [Bennett1989] with budget `h + 1` satisfies `L ∅ = 1`, vanishes whenever
   `PyramidVertex.top h ∈ S` by Cook's pyramid black-pebbling lower bound [Cook1974],
   [Nordstrom2015Survey] (`Cslib.Pebbling.PyramidVertex.le_of_blackPebblable`), and is invariant
   under reversible pebbling steps at every source and internal vertex of `Π_h`.
3. **Embedding into `GEN_n` and Gál's Hadamard-rank criterion** ([Gal2001], [Jukna2012],
   Chapter 8):
   Embedding `Π_h × Fin t` into `Fin n` (with distinguished source `0` and target `n - 1`) maps
   every pair `(x, y)` of vertex labelings to a positive generation instance `aliceTriples x` and a
   negative generation instance `bobTriples y` whose positive witness slices are row-masked
   clause-weighted `eqLiftMatrix` matrices. Applying
   `Cslib.Circuits.MonotoneSpanProgram.rank_le_sum_rowDim_mul_rank_posWitnessSlice` yields
   `3 * 4 ^ (h - 1) ≤ 4 * P.size`, `2 ^ (2 * h - 3) ≤ P.size`, and for all `n ≥ 6561`
   `(2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)` over every field `K`.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.reindex`: relabeling the parties of a monotone span program
  along an equivalence.
* `Cslib.Circuits.MonotoneSpanProgram.eqProjOne`, `Cslib.Circuits.MonotoneSpanProgram.eqProjOrth`,
  `Cslib.Circuits.MonotoneSpanProgram.eqBlock`: 1-coordinate projectors onto `span(𝟏)` and `𝟏^⊥`,
  and the signed equality gadget block.
* `Cslib.Circuits.MonotoneSpanProgram.eqKronProj`: Kronecker projector on `V → Fin t`.
* `Cslib.Circuits.MonotoneSpanProgram.eqSet`, `Cslib.Circuits.MonotoneSpanProgram.eqLiftMatrix`,
  `Cslib.Circuits.MonotoneSpanProgram.mobiusWeight`: agreement set, equality-lifted weight matrix,
  and Boolean Möbius inversion weights.
* `Cslib.Circuits.MonotoneSpanProgram.IsGenClosed`,
  `Cslib.Circuits.MonotoneSpanProgram.GenReachable`: closure relation and the monotone generation
  problem `GEN_n` on `Fin n × Fin n × Fin n`.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.size_reindex`,
  `Cslib.Circuits.MonotoneSpanProgram.accepts_reindex`: size and acceptance invariance under party
  reindexing.
* `Cslib.Circuits.MonotoneSpanProgram.sum_mobiusWeight_superset`: Boolean Möbius inversion
  over any commutative ring.
* `Cslib.Circuits.MonotoneSpanProgram.eqProjOne_mul_eqProjOne`,
  `Cslib.Circuits.MonotoneSpanProgram.eqProjOne_mul_eqProjOrth`,
  `Cslib.Circuits.MonotoneSpanProgram.eqProjOrth_mul_eqProjOne`,
  `Cslib.Circuits.MonotoneSpanProgram.eqProjOrth_mul_eqProjOrth`,
  `Cslib.Circuits.MonotoneSpanProgram.eqBlock_eq_add_smul`,
  `Cslib.Circuits.MonotoneSpanProgram.eqKronProj_mul`: orthogonal-idempotent algebra and spectral
  expansion of the equality gadget block.
* `Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_ge`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_le`: general rank lower and upper bounds
  for equality-lifted matrices over any field `K` with `(t : K) ≠ 0`.
* `Cslib.Circuits.MonotoneSpanProgram.three_mul_four_pow_le_four_mul_size_of_separates_gen`,
  `Cslib.Circuits.MonotoneSpanProgram.two_pow_two_mul_sub_three_le_size_gen`: discrete all-field
  exponential lower bounds for monotone span programs separating `GenReachable n`.
* `Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen`,
  `Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen_equiv`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_exp_monotoneSpanProgram_lowerBound_gen`: explicit
  `2 ^ ((1 / 2) * n ^ (1 / 4))` monotone span program lower bound for `GEN_n` for all `n ≥ 6561`
  over every field `K`.

## References

* [Bennett1989] Charles H. Bennett, *Time/space trade-offs for reversible computation*,
  SIAM J. Comput. 18(4), 1989.
* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6.
* [Cook1974] Stephen A. Cook, *An observation on time-storage trade off*,
  J. Comput. System Sci. 9(3), 1974.
* [Gal2001] Anna Gál, *A Characterization of Span Program Size and Improved Lower Bounds for
  Monotone Span Programs*, Computational Complexity 10(4), 2001.
* [Jukna2012] Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*.
* [Nordstrom2015Survey] Jakob Nordström, *New wine into old wineskins: A survey of some pebbling
  classics with supplemental results*, 2015, Theorem 4.8.
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

universe u

/-! ### Section 0: Party reindexing for monotone span programs -/

section Reindex

/-- Relabel the party index type of a monotone span program along an equivalence `e`. -/
@[expose] def reindex {F Party Party' : Type*} (P : MonotoneSpanProgram F Party)
    (e : Party ≃ Party') : MonotoneSpanProgram F Party' where
  tailDim := P.tailDim
  rowDim j := P.rowDim (e.symm j)
  matrix j := P.matrix (e.symm j)

/-- Reindexing parties preserves the size of a monotone span program. -/
theorem size_reindex {F Party Party' : Type*} [Fintype Party] [Fintype Party']
    (P : MonotoneSpanProgram F Party) (e : Party ≃ Party') :
    (P.reindex e).size = P.size := by
  simpa only [size, reindex] using
    Fintype.sum_equiv e.symm (fun j => P.rowDim (e.symm j)) P.rowDim (fun _ => rfl)

/-- Reindexing parties preserves acceptance under `Finset.map e.symm.toEmbedding`. -/
theorem accepts_reindex {F Party Party' : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (e : Party ≃ Party') (s : Finset Party') :
    (P.reindex e).Accepts s ↔ P.Accepts (s.map e.symm.toEmbedding) := by
  constructor
  · intro hacc
    by_contra hnot
    obtain ⟨v, hv0, hnull⟩ := P.exists_nullVector_of_not_accepts hnot
    exact (P.reindex e).not_accepts_of_exists_nullVector v hv0
      (fun j hj => hnull (e.symm j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)) hacc
  · intro hacc
    by_contra hnot
    obtain ⟨v, hv0, hnull⟩ := (P.reindex e).exists_nullVector_of_not_accepts hnot
    refine P.not_accepts_of_exists_nullVector v hv0 (fun i hi => ?_) hacc
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    exact hnull j hj

end Reindex

/-! ### Section 1: Equality-gadget orthogonal-idempotent matrix lift -/

section EqLift

/-- 1-coordinate rank-`1` projector onto `span(𝟏) ⊆ K^t`, with all entries `(t : K)⁻¹`. -/
@[expose] noncomputable def eqProjOne (K : Type u) [Field K] (t : ℕ) :
    Matrix (Fin t) (Fin t) K :=
  Matrix.of fun _ _ => (t : K)⁻¹

/-- 1-coordinate rank-`(t - 1)` projector onto `𝟏^⊥ ⊆ K^t`: `I - eqProjOne K t`. -/
@[expose] noncomputable def eqProjOrth (K : Type u) [Field K] (t : ℕ) :
    Matrix (Fin t) (Fin t) K :=
  1 - eqProjOne K t

/-- Signed 1-coordinate equality gadget block: `I` when `b = true`, and `I - J` when `b = false`. -/
@[expose] def eqBlock (K : Type u) [Ring K] (t : ℕ) (b : Bool) :
    Matrix (Fin t) (Fin t) K :=
  Matrix.of fun i j => if b then (if i = j then 1 else 0) else (if i = j then 0 else -1)

/-- Kronecker product of 1-coordinate projectors on `V → Fin t`: `eqProjOne` on `S`,
`eqProjOrth` outside `S`. -/
@[expose] noncomputable def eqKronProj (K : Type u) [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] (t : ℕ) (S : Finset V) :
    Matrix (V → Fin t) (V → Fin t) K :=
  Matrix.of fun x y =>
    ∏ v : V, (if v ∈ S then eqProjOne K t else eqProjOrth K t) (x v) (y v)

/-- Agreement coordinate set `{v : V | x v = y v}` for `x, y : V → Fin t`. -/
@[expose] def eqSet {V : Type*} [Fintype V] {t : ℕ}
    (x y : V → Fin t) : Finset V :=
  Finset.univ.filter fun v => x v = y v

/-- Equality-lifted signed weight matrix on `V → Fin t`: entry `(x, y)` is
`w (eqSet x y) * (-1) ^ |V \ eqSet x y|`. -/
@[expose] def eqLiftMatrix {K : Type u} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (w : Finset V → K) : Matrix (V → Fin t) (V → Fin t) K :=
  Matrix.of fun x y => w (eqSet x y) * (-1 : K) ^ (Finset.univ \ eqSet x y).card

/-- Boolean Möbius inversion weights associated to a functional `L : Finset V → K`:
`mobiusWeight L z = ∑_{T ⊇ z} (-1) ^ (|T| - |z|) * L T`. -/
@[expose] def mobiusWeight {K : Type u} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset V → K) (z : Finset V) : K :=
  ∑ T ∈ Finset.univ.filter (z ⊆ ·), (-1 : K) ^ (T.card - z.card) * L T

/-- Boolean Möbius inversion: summing `mobiusWeight L z` over all supersets `z ⊇ S` recovers `L S`,
over any commutative ring `K` (including characteristic `2`). -/
theorem sum_mobiusWeight_superset {K : Type u} [CommRing K] {V : Type*} [Fintype V]
    [DecidableEq V] (L : Finset V → K) (S : Finset V) :
    ∑ z ∈ Finset.univ.filter (S ⊆ ·), mobiusWeight L z = L S := by
  have hswap :
      (∑ z ∈ Finset.univ.filter (S ⊆ ·), mobiusWeight L z) =
        ∑ T : Finset V,
          (∑ z ∈ Finset.univ.filter (fun z : Finset V => S ⊆ z ∧ z ⊆ T),
            (-1 : K) ^ (T.card - z.card)) * L T := by
    simp only [mobiusWeight]
    have h1 :
        (∑ z ∈ Finset.univ.filter (S ⊆ ·),
            ∑ T ∈ Finset.univ.filter (z ⊆ ·), (-1 : K) ^ (T.card - z.card) * L T) =
          ∑ z : Finset V, ∑ T : Finset V,
            if S ⊆ z ∧ z ⊆ T then (-1 : K) ^ (T.card - z.card) * L T else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hSz : S ⊆ z
      · simp [hSz, Finset.sum_filter]
      · simp [hSz]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hinner (T : Finset V) :
      (∑ z ∈ Finset.univ.filter (fun z : Finset V => S ⊆ z ∧ z ⊆ T),
        (-1 : K) ^ (T.card - z.card)) = if T = S then 1 else 0 := by
    by_cases hST : S ⊆ T
    · have hbij :
          (∑ z ∈ Finset.univ.filter (fun z : Finset V => S ⊆ z ∧ z ⊆ T),
            (-1 : K) ^ (T.card - z.card)) =
          ∑ D ∈ (T \ S).powerset, (-1 : K) ^ D.card := by
        refine Finset.sum_bij (fun z _ => T \ z) ?_ ?_ ?_ ?_
        · intro z hz
          have ⟨hSz, _⟩ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Finset.Subset.rfl hSz)
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz₁T : z₁ ⊆ T := (Finset.mem_filter.mp hz₁).2.2
          have hz₂T : z₂ ⊆ T := (Finset.mem_filter.mp hz₂).2.2
          rw [← Finset.sdiff_sdiff_eq_self hz₁T, ← Finset.sdiff_sdiff_eq_self hz₂T, heq]
        · intro D hD
          have hDsub : D ⊆ T \ S := Finset.mem_powerset.mp hD
          have hDT : D ⊆ T := hDsub.trans Finset.sdiff_subset
          refine ⟨T \ D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.sdiff_subset⟩,
            Finset.sdiff_sdiff_eq_self hDT⟩
          intro v hvS
          refine Finset.mem_sdiff.mpr ⟨hST hvS, fun hvD => ?_⟩
          exact (Finset.mem_sdiff.mp (hDsub hvD)).2 hvS
        · intro z hz
          have hzT : z ⊆ T := (Finset.mem_filter.mp hz).2.2
          rw [Finset.card_sdiff_of_subset hzT]
      rw [hbij]
      have hpow :
          (∑ D ∈ (T \ S).powerset, (-1 : K) ^ D.card) =
            ∏ _ ∈ (T \ S), ((-1 : K) + 1) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun D _ => ?_
        simp
      rw [hpow, neg_add_cancel, Finset.prod_const, zero_pow_eq]
      by_cases hTS : T = S
      · subst hTS; simp
      · have hne : (T \ S).card ≠ 0 := by
          intro hcard
          have hempty : T \ S = ∅ := Finset.card_eq_zero.mp hcard
          exact hTS (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hST)
        simp [hTS, hne]
    · have hne : T ≠ S := fun h => hST (h ▸ Finset.Subset.rfl)
      have hempty : Finset.univ.filter (fun z : Finset V => S ⊆ z ∧ z ⊆ T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ ⟨hSz, hzT⟩
        exact hST (hSz.trans hzT)
      simp [hempty, hne]
  simp only [hinner]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [hT]
  · intro hS; exact absurd (Finset.mem_univ S) hS

/-- Idempotence of the rank-`1` projector `eqProjOne` when `(t : K) ≠ 0`. -/
theorem eqProjOne_mul_eqProjOne {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOne K t * eqProjOne K t = eqProjOne K t := by
  ext i j
  simp only [Matrix.mul_apply, eqProjOne, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- Orthogonality `eqProjOne * eqProjOrth = 0`. -/
theorem eqProjOne_mul_eqProjOrth {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOne K t * eqProjOrth K t = 0 := by
  rw [eqProjOrth, Matrix.mul_sub, Matrix.mul_one, eqProjOne_mul_eqProjOne ht, sub_self]

/-- Orthogonality `eqProjOrth * eqProjOne = 0`. -/
theorem eqProjOrth_mul_eqProjOne {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOrth K t * eqProjOne K t = 0 := by
  rw [eqProjOrth, Matrix.sub_mul, Matrix.one_mul, eqProjOne_mul_eqProjOne ht, sub_self]

/-- Idempotence of `eqProjOrth` when `(t : K) ≠ 0`. -/
theorem eqProjOrth_mul_eqProjOrth {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOrth K t * eqProjOrth K t = eqProjOrth K t := by
  calc eqProjOrth K t * eqProjOrth K t
      = (1 - eqProjOne K t) * eqProjOrth K t := rfl
    _ = eqProjOrth K t - eqProjOne K t * eqProjOrth K t := by
        rw [Matrix.sub_mul, Matrix.one_mul]
    _ = eqProjOrth K t := by rw [eqProjOne_mul_eqProjOrth ht, sub_zero]

/-- Spectral expansion of `eqBlock K t b` in the orthogonal-idempotent basis
`{eqProjOrth, eqProjOne}`. -/
theorem eqBlock_eq_add_smul {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) (b : Bool) :
    eqBlock K t b = eqProjOrth K t + (if b then (1 : K) else 1 - (t : K)) • eqProjOne K t := by
  ext i j
  cases b with
  | true =>
    simp only [eqBlock, eqProjOrth, eqProjOne, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, one_mul, sub_add_cancel]
  | false =>
    simp only [eqBlock, eqProjOrth, eqProjOne, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
    have hmul : (1 - (t : K)) * (t : K)⁻¹ = (t : K)⁻¹ - 1 := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ ht]
    rw [hmul]
    split_ifs <;> ring

private def kronMat {K : Type u} [CommRing K] {V : Type*} [Fintype V] {t : ℕ}
    (A : V → Matrix (Fin t) (Fin t) K) : Matrix (V → Fin t) (V → Fin t) K :=
  Matrix.of fun x y => ∏ v : V, A v (x v) (y v)

private theorem kronMat_mul {K : Type u} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (A B : V → Matrix (Fin t) (Fin t) K) :
    kronMat A * kronMat B = kronMat (fun v => A v * B v) := by
  ext x y
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply]
  have h1 :
      (∑ z : V → Fin t, (∏ v : V, A v (x v) (z v)) * (∏ v : V, B v (z v) (y v))) =
        ∑ z : V → Fin t, ∏ v : V, A v (x v) (z v) * B v (z v) (y v) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [h1, ← Fintype.prod_sum (fun v j => A v (x v) j * B v j (y v))]

/-- Mutual orthogonality and idempotence of the Kronecker projectors `eqKronProj`. -/
theorem eqKronProj_mul {K : Type u} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht : (t : K) ≠ 0) (S S' : Finset V) :
    eqKronProj K t S * eqKronProj K t S' = if S = S' then eqKronProj K t S else 0 := by
  change kronMat (fun v => if v ∈ S then eqProjOne K t else eqProjOrth K t) *
      kronMat (fun v => if v ∈ S' then eqProjOne K t else eqProjOrth K t) = _
  rw [kronMat_mul]
  by_cases hEq : S = S'
  · subst hEq
    simp only [↓reduceIte]
    ext x y
    simp only [kronMat, eqKronProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, eqProjOne_mul_eqProjOne ht]
    · simp only [hv, ↓reduceIte, eqProjOrth_mul_eqProjOrth ht]
  · simp only [hEq, ↓reduceIte]
    have hdiff : ∃ v : V, (v ∈ S ∧ v ∉ S') ∨ (v ∉ S ∧ v ∈ S') := by
      by_contra hall
      push Not at hall
      apply hEq
      ext v
      exact ⟨fun hv => (hall v).1 hv, fun hv' => by_contra fun hv => (hall v).2 hv hv'⟩
    obtain ⟨v₀, hv₀⟩ := hdiff
    ext x y
    simp only [kronMat, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    rcases hv₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceIte, eqProjOne_mul_eqProjOrth ht, Matrix.zero_apply]
    · simp only [h1, h2, ↓reduceIte, eqProjOrth_mul_eqProjOne ht, Matrix.zero_apply]

private def eDiff {K : Type u} [Ring K] {q : ℕ} (a : Fin q) : Fin (q + 1) → K :=
  fun i => (if i = a.succ then 1 else 0) - (if i = 0 then 1 else 0)

private theorem eqProjOrth_mulVec_eDiff {K : Type u} [Field K] {q : ℕ} (a : Fin q) :
    eqProjOrth K (q + 1) *ᵥ eDiff a = eDiff a := by
  have h1 : eqProjOne K (q + 1) *ᵥ eDiff a = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, eqProjOne, Matrix.of_apply, Pi.zero_apply,
      ← Finset.mul_sum, eDiff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sub_self, mul_zero]
  rw [eqProjOrth, Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_zero]

private theorem eqProjOrth_eq_sum_eDiff {K : Type u} [Field K] {q : ℕ}
    (hq : ((q + 1 : ℕ) : K) ≠ 0) (i j : Fin (q + 1)) :
    eqProjOrth K (q + 1) i j =
      ∑ a : Fin q, eqProjOrth K (q + 1) i a.succ * eDiff a j := by
  refine Fin.cases ?_ (fun b => ?_) j
  · have hrow : ∑ k : Fin (q + 1), eqProjOrth K (q + 1) i k = 0 := by
      simp only [eqProjOrth, eqProjOne, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq, sub_self]
    rw [Fin.sum_univ_succ] at hrow
    have h0 : ∑ a : Fin q, eqProjOrth K (q + 1) i a.succ * eDiff a 0 =
        - ∑ a : Fin q, eqProjOrth K (q + 1) i a.succ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [eDiff, (Fin.succ_ne_zero a).symm]
    rw [h0]
    exact eq_neg_of_add_eq_zero_left hrow
  · rw [Finset.sum_eq_single b]
    · simp [eDiff, Fin.succ_ne_zero]
    · intro a _ hab
      have hne : b.succ ≠ a.succ := fun h => hab (Fin.succ_inj.mp h).symm
      simp [eDiff, hne, Fin.succ_ne_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb

private theorem rank_eqKronProj_empty_ge {K : Type u} [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] {t : ℕ} (ht_pos : 1 ≤ t) :
    (t - 1) ^ Fintype.card V ≤ (eqKronProj K t (∅ : Finset V)).rank := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let kronVec (a : V → Fin q) : (V → Fin (q + 1)) → K := fun x => ∏ v : V, eDiff (a v) (x v)
  have hfix (a : V → Fin q) : eqKronProj K (q + 1) ∅ *ᵥ kronVec a = kronVec a := by
    ext x
    simp only [Matrix.mulVec, dotProduct, eqKronProj, Matrix.of_apply, Finset.notMem_empty,
      ↓reduceIte, kronVec]
    have h1 :
        (∑ y : V → Fin (q + 1),
          (∏ v : V, eqProjOrth K (q + 1) (x v) (y v)) * (∏ v : V, eDiff (a v) (y v))) =
        ∑ y : V → Fin (q + 1),
          ∏ v : V, eqProjOrth K (q + 1) (x v) (y v) * eDiff (a v) (y v) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [h1, ← Fintype.prod_sum (fun v k => eqProjOrth K (q + 1) (x v) k * eDiff (a v) k)]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact congrFun (eqProjOrth_mulVec_eDiff (K := K) (a v)) (x v)
  have hli : LinearIndependent K kronVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hval := congrFun hc (fun v => (a v).succ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single a] at hval
    · have hone : kronVec a (fun v => (a v).succ) = 1 := by
        simp only [kronVec]
        refine Finset.prod_eq_one fun v _ => ?_
        simp [eDiff, Fin.succ_ne_zero]
      rwa [hone, mul_one] at hval
    · intro b _ hba
      have hne : ∃ v : V, b v ≠ a v := by
        by_contra hall
        push Not at hall
        exact hba (funext hall)
      obtain ⟨v₀, hv₀⟩ := hne
      have hzero : kronVec b (fun v => (a v).succ) = 0 := by
        simp only [kronVec]
        refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
        have hsucc : (a v₀).succ ≠ (b v₀).succ := fun h => hv₀ (Fin.succ_inj.mp h).symm
        simp [eDiff, hsucc, Fin.succ_ne_zero]
      rw [hzero, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let f : (V → Fin q) → LinearMap.range (eqKronProj K (q + 1) (∅ : Finset V)).mulVecLin :=
    fun a => ⟨kronVec a, kronVec a, hfix a⟩
  have hli_f : LinearIndependent K f :=
    hli.of_comp (LinearMap.range (eqKronProj K (q + 1) (∅ : Finset V)).mulVecLin).subtype
  have hcard : q ^ Fintype.card V ≤ (eqKronProj K (q + 1) (∅ : Finset V)).rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    simpa only [Fintype.card_fun, Fintype.card_fin] using hli_f.fintype_card_le_finrank
  exact hcard

private theorem rank_eqKronProj_le {K : Type u} [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] {t : ℕ} (ht_pos : 1 ≤ t) (ht_ne : (t : K) ≠ 0) (S : Finset V) :
    (eqKronProj K t S).rank ≤ (t - 1) ^ (Fintype.card V - S.card) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let I := {v : V // v ∉ S} → Fin q
  let L : Matrix (V → Fin (q + 1)) I K := Matrix.of fun x α =>
    ((q + 1 : ℕ) : K)⁻¹ ^ S.card *
      ∏ v : {v : V // v ∉ S}, eqProjOrth K (q + 1) (x v.val) (α v).succ
  let R : Matrix I (V → Fin (q + 1)) K := Matrix.of fun α y =>
    ∏ v : {v : V // v ∉ S}, eDiff (α v) (y v.val)
  have hfac : eqKronProj K (q + 1) S = L * R := by
    ext x y
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply, eqKronProj]
    have hmul :
        (∑ α : I,
          (((q + 1 : ℕ) : K)⁻¹ ^ S.card *
              ∏ v : {v : V // v ∉ S}, eqProjOrth K (q + 1) (x v.val) (α v).succ) *
            ∏ v : {v : V // v ∉ S}, eDiff (α v) (y v.val)) =
        ((q + 1 : ℕ) : K)⁻¹ ^ S.card *
          ∑ α : I,
            ∏ v : {v : V // v ∉ S},
              eqProjOrth K (q + 1) (x v.val) (α v).succ * eDiff (α v) (y v.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_assoc, Finset.prod_mul_distrib]
    rw [hmul, ← Fintype.prod_sum
      (fun (v : {v : V // v ∉ S}) (a : Fin q) =>
        eqProjOrth K (q + 1) (x v.val) a.succ * eDiff a (y v.val))]
    have hprod_compl :
        (∏ v : {v : V // v ∉ S},
          ∑ a : Fin q, eqProjOrth K (q + 1) (x v.val) a.succ * eDiff a (y v.val)) =
        ∏ v ∈ Sᶜ, eqProjOrth K (q + 1) (x v) (y v) := by
      have h1 :
          (∏ v : {v : V // v ∉ S},
            ∑ a : Fin q, eqProjOrth K (q + 1) (x v.val) a.succ * eDiff a (y v.val)) =
          ∏ v : {v : V // v ∉ S}, eqProjOrth K (q + 1) (x v.val) (y v.val) := by
        refine Finset.prod_congr rfl fun v _ => (eqProjOrth_eq_sum_eDiff ht_ne _ _).symm
      rw [h1]
      refine Finset.prod_bij (fun v _ => v.val)
        (fun v _ => Finset.mem_compl.mpr v.property)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, Finset.mem_compl.mp hv⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_compl]
    have hS_prod :
        ((q + 1 : ℕ) : K)⁻¹ ^ S.card = ∏ v ∈ S, eqProjOne K (q + 1) (x v) (y v) := by
      simp [eqProjOne]
    rw [hS_prod]
    rw [← Finset.prod_mul_prod_compl S (fun v =>
      (if v ∈ S then eqProjOne K (q + 1) else eqProjOrth K (q + 1)) (x v) (y v))]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => by simp [hv]
    · refine Finset.prod_congr rfl fun v hv => by
        have hnot : v ∉ S := Finset.mem_compl.mp hv
        simp [hnot]
  rw [hfac]
  calc (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card I := Matrix.rank_le_card_width L
    _ = q ^ (Fintype.card V - S.card) := by
      have hsub : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      simp only [I, Fintype.card_fun, Fintype.card_fin, hsub]
    _ = (q + 1 - 1) ^ (Fintype.card V - S.card) := by rw [Nat.add_sub_cancel]

private def eqCoeff (K : Type u) [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (w : Finset V → K) (S : Finset V) : K :=
  ∑ z : Finset V, w z * ∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))

private theorem eqLiftMatrix_eq_sum_eqKronProj {K : Type u} [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] {t : ℕ} (ht_ne : (t : K) ≠ 0) (w : Finset V → K) :
    eqLiftMatrix (t := t) w = ∑ S : Finset V, eqCoeff K t w S • eqKronProj K t S := by
  ext x y
  have hblock (z : Finset V) :
      (∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v)) =
        if z = eqSet x y then (-1 : K) ^ (Finset.univ \ eqSet x y).card else 0 := by
    by_cases hz : z = eqSet x y
    · subst hz
      simp only [↓reduceIte]
      rw [← Finset.prod_mul_prod_compl (eqSet x y)]
      have h1 : ∏ v ∈ eqSet x y, eqBlock K t (decide (v ∈ eqSet x y)) (x v) (y v) = 1 := by
        refine Finset.prod_eq_one fun v hv => ?_
        have hxy : x v = y v := (Finset.mem_filter.mp hv).2
        simp [eqBlock, hv, hxy]
      have h2 : ∏ v ∈ (eqSet x y)ᶜ, eqBlock K t (decide (v ∈ eqSet x y)) (x v) (y v) =
          (-1 : K) ^ (Finset.univ \ eqSet x y).card := by
        have hcompl : (eqSet x y)ᶜ = Finset.univ \ eqSet x y := by
          ext v; simp
        rw [hcompl]
        have hconst :
            (∏ v ∈ Finset.univ \ eqSet x y, eqBlock K t (decide (v ∈ eqSet x y)) (x v) (y v)) =
              ∏ _ ∈ Finset.univ \ eqSet x y, (-1 : K) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hnot : v ∉ eqSet x y := (Finset.mem_sdiff.mp hv).2
          have hxy : x v ≠ y v := by
            intro h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          simp [eqBlock, hnot, hxy]
        rw [hconst, Finset.prod_const]
      rw [h1, one_mul, h2]
    · simp only [hz, ↓reduceIte]
      have hdiff : ∃ v : V, (v ∈ z ∧ x v ≠ y v) ∨ (v ∉ z ∧ x v = y v) := by
        by_contra hall
        push Not at hall
        apply hz
        ext v
        simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hv => (hall v).1 hv, fun hxy => by_contra fun hnot => (hall v).2 hnot hxy⟩
      obtain ⟨v₀, hv₀⟩ := hdiff
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      rcases hv₀ with ⟨hmem, hne⟩ | ⟨hnot, heq⟩
      · simp [eqBlock, hmem, hne]
      · simp [eqBlock, hnot, heq]
  have hlhs :
      eqLiftMatrix (t := t) w x y =
        ∑ z : Finset V, w z * ∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v) := by
    simp only [hblock]
    rw [Finset.sum_eq_single (eqSet x y)]
    · simp [eqLiftMatrix]
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  have hexpand (z : Finset V) :
      (∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v)) =
        ∑ S : Finset V,
          (∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))) * eqKronProj K t S x y := by
    have hrewrite :
        (∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v)) =
          ∏ v ∈ Finset.univ,
            ((if v ∈ z then (1 : K) else 1 - (t : K)) * eqProjOne K t (x v) (y v) +
              eqProjOrth K t (x v) (y v)) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [eqBlock_eq_add_smul ht_ne (decide (v ∈ z))]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, decide_eq_true_eq]
      ring
    rw [hrewrite, Finset.prod_add]
    have hpow : (Finset.univ : Finset V).powerset = Finset.univ := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 1
    simp only [eqKronProj, Matrix.of_apply]
    rw [← Finset.prod_mul_prod_compl S (fun v =>
      (if v ∈ S then eqProjOne K t else eqProjOrth K t) (x v) (y v))]
    have hsdiff : Finset.univ \ S = Sᶜ := by ext v; simp
    rw [hsdiff]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => by simp [hv]
    · refine Finset.prod_congr rfl fun v hv => by
        have hnot : v ∉ S := Finset.mem_compl.mp hv
        simp [hnot]
  simp only [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, eqCoeff, Finset.sum_mul, mul_assoc]

private theorem eqCoeff_eq_sum_superset {K : Type u} [CommRing K] {V : Type*}
    [Fintype V] [DecidableEq V] (t : ℕ) (w : Finset V → K) (S : Finset V) :
    eqCoeff K t w S =
      ∑ T ∈ S.powerset,
        (t : K) ^ T.card * (1 - (t : K)) ^ (S.card - T.card) *
          ∑ z ∈ Finset.univ.filter (T ⊆ ·), w z := by
  simp only [eqCoeff]
  have hprod (z : Finset V) :
      (∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))) =
        ∑ T ∈ S.powerset,
          (t : K) ^ T.card * (1 - (t : K)) ^ (S.card - T.card) *
            (if T ⊆ z then (1 : K) else 0) := by
    have hrew :
        (∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))) =
          ∏ v ∈ S, ((if v ∈ z then (t : K) else 0) + (1 - (t : K))) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hrew, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hTS]
    by_cases hTz : T ⊆ z
    · have h1 : ∏ v ∈ T, (if v ∈ z then (t : K) else 0) = (t : K) ^ T.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun v hv => by simp [hTz hv]
      simp only [h1, hTz, ↓reduceIte, mul_one]
    · have h1 : ∏ v ∈ T, (if v ∈ z then (t : K) else 0) = 0 := by
        rw [Finset.not_subset] at hTz
        obtain ⟨v₀, hv₀T, hv₀z⟩ := hTz
        exact Finset.prod_eq_zero hv₀T (by simp [hv₀z])
      simp only [h1, hTz, ↓reduceIte, zero_mul, mul_zero]
  simp only [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- **General equality-lifting rank lower bound**: if `(t : K) ≠ 0` and the total weight
`∑ z, w z` is nonzero in `K`, then `(eqLiftMatrix w).rank ≥ (t - 1) ^ Fintype.card V`. -/
theorem rank_eqLiftMatrix_ge {K : Type u} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht_ne : (t : K) ≠ 0) {w : Finset V → K}
    (hw : ∑ z : Finset V, w z ≠ 0) :
    (t - 1) ^ Fintype.card V ≤ (eqLiftMatrix (t := t) w).rank := by
  have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h => ht_ne (by simp [h])
  have hmul :
      eqLiftMatrix (t := t) w * eqKronProj K t (∅ : Finset V) =
        (∑ z : Finset V, w z) • eqKronProj K t (∅ : Finset V) := by
    rw [eqLiftMatrix_eq_sum_eqKronProj ht_ne w, Finset.sum_mul]
    rw [Finset.sum_eq_single (∅ : Finset V)]
    · simp only [Matrix.smul_mul, eqKronProj_mul ht_ne ∅ ∅, ↓reduceIte]
      simp [eqCoeff]
    · intro S _ hS
      simp only [Matrix.smul_mul, eqKronProj_mul ht_ne S ∅, hS, ↓reduceIte, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc (t - 1) ^ Fintype.card V
      ≤ (eqKronProj K t (∅ : Finset V)).rank := rank_eqKronProj_empty_ge ht_pos
    _ = ((∑ z : Finset V, w z) • eqKronProj K t (∅ : Finset V)).rank :=
        (Matrix.rank_smul_of_mem_nonZeroDivisors _ (IsUnit.mk0 _ hw).mem_nonZeroDivisors).symm
    _ = (eqLiftMatrix (t := t) w * eqKronProj K t (∅ : Finset V)).rank := by rw [hmul]
    _ ≤ (eqLiftMatrix (t := t) w).rank := Matrix.rank_mul_le_left _ _

/-- **General equality-lifting rank upper bound**: if `(t : K) ≠ 0` and every superset
weight sum `∑_{z ⊇ T} w z` with `|T| ≤ r` vanishes in `K`, then
`(eqLiftMatrix w).rank ≤ ∑ k ∈ Icc (r + 1) |V|, |V|.choose k * (t - 1) ^ (|V| - k)`. -/
theorem rank_eqLiftMatrix_le {K : Type u} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {t r : ℕ} (ht_ne : (t : K) ≠ 0) {w : Finset V → K}
    (hr : ∀ T : Finset V, T.card ≤ r → ∑ z ∈ Finset.univ.filter (T ⊆ ·), w z = 0) :
    (eqLiftMatrix (t := t) w).rank ≤
      ∑ k ∈ Finset.Icc (r + 1) (Fintype.card V),
        (Fintype.card V).choose k * (t - 1) ^ (Fintype.card V - k) := by
  have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h => ht_ne (by simp [h])
  have hzero (S : Finset V) (hS : S.card ≤ r) : eqCoeff K t w S = 0 := by
    rw [eqCoeff_eq_sum_superset]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hcard : T.card ≤ r := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS
    rw [hr T hcard, mul_zero]
  have hdecomp :
      eqLiftMatrix (t := t) w =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => r < S.card),
          eqCoeff K t w S • eqKronProj K t S := by
    rw [eqLiftMatrix_eq_sum_eqKronProj ht_ne w]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
    have hle : S.card ≤ r := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    rw [hzero S hle, zero_smul]
  rw [hdecomp]
  calc (∑ S ∈ Finset.univ.filter (fun S : Finset V => r < S.card),
          eqCoeff K t w S • eqKronProj K t S).rank
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => r < S.card),
          (eqCoeff K t w S • eqKronProj K t S).rank :=
        Matrix.rank_finset_sum_le _ _
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => r < S.card),
          (t - 1) ^ (Fintype.card V - S.card) :=
        Finset.sum_le_sum fun S _ =>
          (Matrix.rank_smul_le _ _).trans (rank_eqKronProj_le ht_pos ht_ne S)
    _ = ∑ k ∈ Finset.Icc (r + 1) (Fintype.card V),
          (Fintype.card V).choose k * (t - 1) ^ (Fintype.card V - k) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset V => S.card)
          (t := Finset.Icc (r + 1) (Fintype.card V))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkr : r < k := by
            have := (Finset.mem_Icc.mp hk).1
            omega
          have hfiber :
              (Finset.univ.filter (fun S : Finset V => r < S.card)).filter
                  (fun S : Finset V => S.card = k) =
                Finset.powersetCard k (Finset.univ : Finset V) := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
              Finset.subset_univ]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hkr, h⟩⟩
          rw [hfiber]
          have hconst :
              (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset V),
                (t - 1) ^ (Fintype.card V - S.card)) =
              ∑ _ ∈ Finset.powersetCard k (Finset.univ : Finset V),
                (t - 1) ^ (Fintype.card V - k) :=
            Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
          rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
        · intro S hS
          have hlt : r < S.card := (Finset.mem_filter.mp hS).2
          exact Finset.mem_Icc.mpr ⟨hlt, Finset.card_le_univ S⟩

private theorem three_mul_geom_sum_four (N : ℕ) :
    3 * (∑ j ∈ Finset.range N, 4 ^ j) + 1 = 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

private theorem geometric_tail_bound {m q a : ℕ} (hq : 4 * m ≤ q) (ha : a ≤ m) :
    3 * 4 ^ a * (∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k)) ≤ 4 * q ^ m := by
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc a m) :
      4 ^ m * (m.choose k * q ^ (m - k)) ≤ 4 ^ (m - k) * q ^ m := by
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hpow : 4 ^ m = 4 ^ (m - k) * 4 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hqpow : q ^ k * q ^ (m - k) = q ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    have hch : m.choose k ≤ m ^ k :=
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans_eq
        (Nat.descFactorial_eq_factorial_mul_choose m k).symm).trans (Nat.descFactorial_le_pow m k)
    calc 4 ^ m * (m.choose k * q ^ (m - k))
        ≤ 4 ^ m * (m ^ k * q ^ (m - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
      _ = 4 ^ (m - k) * ((4 * m) ^ k * q ^ (m - k)) := by
          rw [hpow, mul_pow]; ring
      _ ≤ 4 ^ (m - k) * (q ^ k * q ^ (m - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq k))
      _ = 4 ^ (m - k) * q ^ m := by rw [hqpow]
  have hsum :
      4 ^ m * (∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k)) ≤
        (∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) * q ^ m := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hreindex :
      (∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) = ∑ j ∈ Finset.range (m - a + 1), 4 ^ j := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      have ⟨hak, hkm⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h₁ := (Finset.mem_Icc.mp hk₁).2
      have h₂ := (Finset.mem_Icc.mp hk₂).2
      omega
    · intro j hj
      have hjlt : j < m - a + 1 := Finset.mem_range.mp hj
      exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl
  have hgeom : 3 * (∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) ≤ 4 * 4 ^ (m - a) := by
    rw [hreindex]
    have h3 := three_mul_geom_sum_four (m - a + 1)
    rw [pow_succ'] at h3
    omega
  have hmul3 :
      4 ^ (m - a) * (3 * 4 ^ a * (∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k))) ≤
        4 ^ (m - a) * (4 * q ^ m) := by
    have hsplit : 4 ^ (m - a) * (3 * 4 ^ a) = 3 * 4 ^ m := by
      calc 4 ^ (m - a) * (3 * 4 ^ a) = 3 * (4 ^ (m - a) * 4 ^ a) := by ring
        _ = 3 * 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel ha]
    calc 4 ^ (m - a) * (3 * 4 ^ a * (∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k)))
        = 3 * (4 ^ m * (∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k))) := by
          rw [← mul_assoc, hsplit, mul_assoc]
      _ ≤ 3 * ((∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) * q ^ m) :=
          Nat.mul_le_mul_left 3 hsum
      _ = (3 * ∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) * q ^ m := by ring
      _ ≤ (4 * 4 ^ (m - a)) * q ^ m := Nat.mul_le_mul_right _ hgeom
      _ = 4 ^ (m - a) * (4 * q ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left hmul3 (by positivity)

private theorem rank_rowMask_le {K : Type u} [Field K] {U V : Type*} [Finite U] [Finite V]
    (p : U → Prop) [DecidablePred p] (A A' : Matrix U V K)
    (h : ∀ x y, A' x y = if p x then A x y else 0) :
    A'.rank ≤ A.rank := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hfac : A' = Matrix.diagonal (fun x => if p x then (1 : K) else 0) * A := by
    ext x y
    rw [h x y, Matrix.diagonal_mul]
    split_ifs <;> simp
  rw [hfac]
  exact Matrix.rank_mul_le_right _ A

private theorem exists_gadget_size_ne_zero (K : Type u) [Field K] (m : ℕ) :
    ∃ t : ℕ, (t = 4 * m + 1 ∨ t = 4 * m + 2) ∧ (t : K) ≠ 0 := by
  by_cases h1 : ((4 * m + 1 : ℕ) : K) ≠ 0
  · exact ⟨4 * m + 1, Or.inl rfl, h1⟩
  · refine ⟨4 * m + 2, Or.inr rfl, ?_⟩
    push Not at h1
    have h2 : ((4 * m + 2 : ℕ) : K) = ((4 * m + 1 : ℕ) : K) + 1 := by
      push_cast
      ring
    rw [h2, h1, zero_add]
    exact one_ne_zero

end EqLift

/-! ### Section 2: Reversible-pebbling Nullstellensatz dual on the pyramid `Π_h` -/

section PyramidDual

open Cslib.Pebbling

private def leftParent {h : ℕ} (w : PyramidVertex h) (hw : 1 ≤ w.level) : PyramidVertex h :=
  ⟨w.level - 1, w.pos, by have := w.le; omega⟩

private def rightParent {h : ℕ} (w : PyramidVertex h) (hw : 1 ≤ w.level) : PyramidVertex h :=
  ⟨w.level - 1, w.pos + 1, by have := w.le; omega⟩

private theorem pyramid_adj_iff_parents {h : ℕ} {w p : PyramidVertex h} (hw : 1 ≤ w.level) :
    (pyramid h).Adj p w ↔ p = leftParent w hw ∨ p = rightParent w hw := by
  simp only [pyramid_adj, PyramidVertex.ext_iff, leftParent, rightParent]
  omega

private def RevReachable (h : ℕ) (S : Finset (PyramidVertex h)) : Prop :=
  ∃ ms : List (Move (PyramidVertex h)), (reversiblePebbleGame (pyramid h) (h + 1)).MTr ∅ ms S

private theorem revReachable_empty (h : ℕ) : RevReachable h ∅ :=
  ⟨[], .refl⟩

private theorem not_revReachable_of_top_mem {h : ℕ} (hh : 1 ≤ h) {S : Finset (PyramidVertex h)}
    (htop : PyramidVertex.top h ∈ S) : ¬ RevReachable h S := by
  rintro ⟨ms, hms⟩
  have hrev : ReversiblePebblable (pyramid h) (h + 1) (PyramidVertex.top h) :=
    ⟨ms, S, hms, htop⟩
  have hle : (PyramidVertex.top h).level + 2 ≤ h + 1 :=
    PyramidVertex.le_of_blackPebblable (by simp only [PyramidVertex.top_level]; omega)
      hrev.blackPebblable
  simp only [PyramidVertex.top_level] at hle
  omega

private theorem revReachable_iff_of_revStep {h : ℕ} {C D : Finset (PyramidVertex h)}
    {m : Move (PyramidVertex h)} (hstep : RevStep (pyramid h) C m D)
    (hC : C.card ≤ h + 1) (hD : D.card ≤ h + 1) :
    RevReachable h C ↔ RevReachable h D := by
  have hloopless : ∀ v : PyramidVertex h, ¬ (pyramid h).Adj v v := by
    intro v hv
    simp only [pyramid_adj] at hv
    omega
  constructor
  · rintro ⟨ms, hms⟩
    exact ⟨ms ++ [m], LTS.MTr.stepR _ hms ⟨hstep, hD⟩⟩
  · rintro ⟨ms, hms⟩
    exact ⟨ms ++ [m.swap], LTS.MTr.stepR _ hms ⟨hstep.swap hloopless, hC⟩⟩

private theorem revReachable_source_iff {h : ℕ} {s : PyramidVertex h} (hs : s.level = 0)
    {T : Finset (PyramidVertex h)} (hcard : (insert s T).card ≤ h + 1) :
    RevReachable h T ↔ RevReachable h (insert s T) := by
  by_cases hmem : s ∈ T
  · rw [Finset.insert_eq_of_mem hmem]
  · have hstep : RevStep (pyramid h) T (.place s) (insert s T) :=
      .place hmem (fun u hu => by simp only [pyramid_adj, hs] at hu; omega)
    exact revReachable_iff_of_revStep hstep
      ((Finset.card_le_card (Finset.subset_insert s T)).trans hcard) hcard

private theorem revReachable_internal_iff {h : ℕ} {w : PyramidVertex h} (hw : 1 ≤ w.level)
    {T : Finset (PyramidVertex h)}
    (hcard : (insert w (insert (leftParent w hw) (insert (rightParent w hw) T))).card ≤ h + 1) :
    RevReachable h (insert (leftParent w hw) (insert (rightParent w hw) T)) ↔
      RevReachable h (insert w (insert (leftParent w hw) (insert (rightParent w hw) T))) := by
  set C := insert (leftParent w hw) (insert (rightParent w hw) T)
  by_cases hmem : w ∈ C
  · rw [Finset.insert_eq_of_mem hmem]
  · have hpred : ∀ p : PyramidVertex h, (pyramid h).Adj p w → p ∈ C := by
      intro p hp
      rcases (pyramid_adj_iff_parents hw).mp hp with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hstep : RevStep (pyramid h) C (.place w) (insert w C) := .place hmem hpred
    exact revReachable_iff_of_revStep hstep
      ((Finset.card_le_card (Finset.subset_insert w C)).trans hcard) hcard

private theorem sum_mobiusWeight_not_mem {K : Type u} [CommRing K] {V : Type*}
    [Fintype V] [DecidableEq V] (L : Finset V → K) (a : V) (U : Finset V) :
    (∑ z ∈ Finset.univ.filter (U ⊆ ·), if a ∉ z then mobiusWeight L z else 0) =
      L U - L (insert a U) := by
  have h1 :
      (∑ z ∈ Finset.univ.filter (U ⊆ ·), if a ∈ z then mobiusWeight L z else 0) =
        L (insert a U) := by
    rw [← sum_mobiusWeight_superset L (insert a U)]
    rw [Finset.sum_filter]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hUz : U ⊆ z
    · by_cases haz : a ∈ z
      · simp [hUz, haz, Finset.insert_subset_iff]
      · simp [hUz, haz, Finset.insert_subset_iff]
    · have hnot : ¬ insert a U ⊆ z := fun h => hUz ((Finset.subset_insert a U).trans h)
      simp [hUz, hnot]
  rw [← sum_mobiusWeight_superset L U, ← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases haz : a ∈ z <;> simp [haz]

end PyramidDual

/-! ### Section 3: `GEN_n` embedding and all-field exponential lower bounds -/

section GenLowerBound

open Cslib.Pebbling

/-- A vertex subset `C ⊆ Fin n` is closed under a triple set `S ⊆ Fin n × Fin n × Fin n` if
whenever `(u, v, w) ∈ S` with `u ∈ C` and `v ∈ C`, also `w ∈ C`. -/
@[expose] def IsGenClosed {n : ℕ} (S : Finset (Fin n × Fin n × Fin n))
    (C : Finset (Fin n)) : Prop :=
  ∀ u v w : Fin n, (u, v, w) ∈ S → u ∈ C → v ∈ C → w ∈ C

/-- The monotone generation problem `GEN_n` on `n` vertices: `0 < n` and every `S`-closed subset of
`Fin n` containing `0` also contains `n - 1`. -/
@[expose] def GenReachable (n : ℕ) (S : Finset (Fin n × Fin n × Fin n)) : Prop :=
  ∃ h0 : 0 < n, ∀ C : Finset (Fin n), ⟨0, h0⟩ ∈ C → IsGenClosed S C → ⟨n - 1, by omega⟩ ∈ C

/-- `GenReachable n` is monotone under inclusion of triple sets. -/
theorem genReachable_mono (n : ℕ) : Monotone (GenReachable n) := by
  intro S T hST ⟨h0, hS⟩
  exact ⟨h0, fun C h0C hTC => hS C h0C fun u v w hm => hTC u v w (hST hm)⟩

/-- For `2 ≤ n`, the empty triple set is not `GenReachable n`. -/
theorem not_genReachable_empty {n : ℕ} (hn : 2 ≤ n) : ¬ GenReachable n ∅ := by
  rintro ⟨h0, hreach⟩
  have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ ({⟨0, h0⟩} : Finset (Fin n)) :=
    hreach {⟨0, h0⟩} (Finset.mem_singleton_self _)
      (fun _ _ _ hm => absurd hm (Finset.notMem_empty _))
  simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
  omega

private theorem vid_injective {V : Type*} [Fintype V] {t n : ℕ}
    (vid : V → Fin t → Fin n)
    (hval : ∀ w a, (vid w a).val = 1 + (Fintype.equivFin V w).val * t + a.val)
    {w₁ w₂ : V} {a₁ a₂ : Fin t} (h : vid w₁ a₁ = vid w₂ a₂) : w₁ = w₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h
  rw [hval, hval] at hv
  set i₁ := (Fintype.equivFin V w₁).val
  set i₂ := (Fintype.equivFin V w₂).val
  have ha₁ : a₁.val < t := a₁.isLt
  have ha₂ : a₂.val < t := a₂.isLt
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * t ≤ i₂ * t := Nat.mul_le_mul_right t hlt
      nlinarith
    · have : (i₂ + 1) * t ≤ i₁ * t := Nat.mul_le_mul_right t hgt
      nlinarith
  have hw : w₁ = w₂ := (Fintype.equivFin V).injective (Fin.ext hi)
  have ha : a₁ = a₂ := Fin.ext (by nlinarith)
  exact ⟨hw, ha⟩

/-- Vertex encoding of `(PyramidVertex h) × Fin t` into `{1, ..., n - 2} ⊆ Fin n`, reserving `0`
for the `GEN_n` source and `n - 1` for the target. -/
private noncomputable def genPyramidVid {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (w : PyramidVertex h) (a : Fin t) : Fin n :=
  ⟨1 + (Fintype.equivFin (PyramidVertex h) w).val * t + a.val, by
    have hi : (Fintype.equivFin (PyramidVertex h) w).val + 1 ≤ Fintype.card (PyramidVertex h) :=
      (Fintype.equivFin (PyramidVertex h) w).isLt
    have ha : a.val < t := a.isLt
    have hprod : (Fintype.equivFin (PyramidVertex h) w).val * t + t ≤
        Fintype.card (PyramidVertex h) * t := by
      simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t hi
    omega⟩

private theorem genPyramidVid_ne_src {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (w : PyramidVertex h) (a : Fin t) :
    genPyramidVid hn_mt w a ≠ ⟨0, by omega⟩ := by
  intro heq
  have := congrArg Fin.val heq
  dsimp only [genPyramidVid] at this
  omega

private theorem genPyramidVid_ne_tgt {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (w : PyramidVertex h) (a : Fin t) :
    genPyramidVid hn_mt w a ≠ ⟨n - 1, by omega⟩ := by
  intro heq
  have := congrArg Fin.val heq
  dsimp only [genPyramidVid] at this
  have hi : (Fintype.equivFin (PyramidVertex h) w).val + 1 ≤ Fintype.card (PyramidVertex h) :=
    (Fintype.equivFin (PyramidVertex h) w).isLt
  have ha : a.val < t := a.isLt
  have hprod : (Fintype.equivFin (PyramidVertex h) w).val * t + t ≤
      Fintype.card (PyramidVertex h) * t := by
    simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t hi
  omega

private theorem genPyramidVid_inj {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    {w₁ w₂ : PyramidVertex h} {a₁ a₂ : Fin t}
    (heq : genPyramidVid hn_mt w₁ a₁ = genPyramidVid hn_mt w₂ a₂) : w₁ = w₂ ∧ a₁ = a₂ :=
  vid_injective (genPyramidVid hn_mt) (fun _ _ => rfl) heq

open scoped Classical in
/-- Positive `GEN_n` instance `alice x` in the Pitassi–Robere reduction from equality-lifted
pebbling on the height-`h` pyramid. -/
private noncomputable def genPyramidAlice {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (x : PyramidVertex h → Fin t) :
    Finset (Fin n × Fin n × Fin n) :=
  let srcV : Fin n := ⟨0, by omega⟩
  let tgtV : Fin n := ⟨n - 1, by omega⟩
  let vid := genPyramidVid hn_mt
  Finset.univ.filter fun e =>
    (∃ s : PyramidVertex h, s.level = 0 ∧ e = (srcV, srcV, vid s (x s))) ∨
    (∃ (w : PyramidVertex h) (hw : 1 ≤ w.level),
      e = (vid (leftParent w hw) (x (leftParent w hw)),
           vid (rightParent w hw) (x (rightParent w hw)),
           vid w (x w))) ∨
    e = (vid (PyramidVertex.top h) (x (PyramidVertex.top h)),
         vid (PyramidVertex.top h) (x (PyramidVertex.top h)),
         tgtV)

open scoped Classical in
/-- Negative `GEN_n` instance `bob y` in the Pitassi–Robere reduction from equality-lifted
pebbling on the height-`h` pyramid. -/
private noncomputable def genPyramidBob {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (y : PyramidVertex h → Fin t) :
    Finset (Fin n × Fin n × Fin n) :=
  let srcV : Fin n := ⟨0, by omega⟩
  let tgtV : Fin n := ⟨n - 1, by omega⟩
  let vid := genPyramidVid hn_mt
  Finset.univ.filter fun e =>
    (∃ s : PyramidVertex h, s.level = 0 ∧ e = (srcV, srcV, vid s (y s))) ∨
    (∃ (w : PyramidVertex h) (hw : 1 ≤ w.level) (a b c : Fin t),
      ¬ (a = y (leftParent w hw) ∧ b = y (rightParent w hw) ∧ c ≠ y w) ∧
      e = (vid (leftParent w hw) a, vid (rightParent w hw) b, vid w c)) ∨
    (∃ c : Fin t, c ≠ y (PyramidVertex.top h) ∧
      e = (vid (PyramidVertex.top h) c, vid (PyramidVertex.top h) c, tgtV))

private theorem genReachable_genPyramidAlice {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (x : PyramidVertex h → Fin t) :
    GenReachable n (genPyramidAlice hn_mt x) := by
  classical
  refine ⟨by omega, fun C h0C hclosed => ?_⟩
  have hlevel : ∀ k : ℕ, ∀ w : PyramidVertex h, w.level = k → genPyramidVid hn_mt w (x w) ∈ C := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hmem : (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt w (x w)) ∈
          genPyramidAlice hn_mt x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨w, hw, rfl⟩⟩
      exact hclosed _ _ _ hmem h0C h0C
    | succ k ih =>
      intro w hw
      have hw1 : 1 ≤ w.level := by omega
      have hl : genPyramidVid hn_mt (leftParent w hw1) (x (leftParent w hw1)) ∈ C :=
        ih (leftParent w hw1) (by dsimp only [leftParent]; omega)
      have hr : genPyramidVid hn_mt (rightParent w hw1) (x (rightParent w hw1)) ∈ C :=
        ih (rightParent w hw1) (by dsimp only [rightParent]; omega)
      have hmem :
          (genPyramidVid hn_mt (leftParent w hw1) (x (leftParent w hw1)),
            genPyramidVid hn_mt (rightParent w hw1) (x (rightParent w hw1)),
            genPyramidVid hn_mt w (x w)) ∈ genPyramidAlice hn_mt x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨w, hw1, rfl⟩)⟩
      exact hclosed _ _ _ hmem hl hr
  have htopC : genPyramidVid hn_mt (PyramidVertex.top h) (x (PyramidVertex.top h)) ∈ C :=
    hlevel h (PyramidVertex.top h) rfl
  have hsink :
      (genPyramidVid hn_mt (PyramidVertex.top h) (x (PyramidVertex.top h)),
        genPyramidVid hn_mt (PyramidVertex.top h) (x (PyramidVertex.top h)),
        ⟨n - 1, by omega⟩) ∈ genPyramidAlice hn_mt x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr rfl)⟩
  exact hclosed _ _ ⟨n - 1, by omega⟩ hsink htopC htopC

private theorem not_genReachable_genPyramidBob {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (y : PyramidVertex h → Fin t) :
    ¬ GenReachable n (genPyramidBob hn_mt y) := by
  classical
  rintro ⟨_, hreach⟩
  let srcV : Fin n := ⟨0, by omega⟩
  let tgtV : Fin n := ⟨n - 1, by omega⟩
  let C : Finset (Fin n) :=
    insert srcV (Finset.univ.image fun w : PyramidVertex h => genPyramidVid hn_mt w (y w))
  have hmem_vid {w : PyramidVertex h} {a : Fin t} (hm : genPyramidVid hn_mt w a ∈ C) :
      a = y w := by
    rcases Finset.mem_insert.mp hm with hsrc | himg
    · exact absurd hsrc (genPyramidVid_ne_src hn_mt _ _)
    · rcases Finset.mem_image.mp himg with ⟨u', _, hu'⟩
      obtain ⟨rfl, hya⟩ := genPyramidVid_inj hn_mt hu'.symm
      exact hya
  have hclosed : IsGenClosed (genPyramidBob hn_mt y) C := by
    intro p q r hmem hp hq
    rcases (Finset.mem_filter.mp hmem).2 with
      ⟨s, _, heq⟩ | ⟨w, hw, a, b, c, hcond, heq⟩ | ⟨c, hne, heq⟩
    · rcases Prod.mk.inj heq with ⟨_, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨_, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
    · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      have ha : a = y (leftParent w hw) := hmem_vid hp
      have hb : b = y (rightParent w hw) := hmem_vid hq
      have hc : c = y w := by_contra fun hne => hcond ⟨ha, hb, hne⟩
      subst hc
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
    · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨_, rfl⟩
      exact absurd (hmem_vid hp) hne
  have htgtC : tgtV ∈ C := hreach C (Finset.mem_insert_self _ _) hclosed
  rcases Finset.mem_insert.mp htgtC with heq | himg
  · have := congrArg Fin.val heq
    dsimp only [srcV, tgtV] at this
    omega
  · rcases Finset.mem_image.mp himg with ⟨w, _, hw⟩
    exact genPyramidVid_ne_tgt hn_mt w (y w) hw

open scoped Classical in
/-- Source-triple witness-slice rank ceiling for the reversible-pebbling dual on `Π_h`. -/
private theorem rank_posWitnessSlice_genPyramid_source_le {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (s : PyramidVertex h) (hs : s.level = 0) (c : Fin t) :
    let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t) (mobiusWeight L))
      (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c)).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  classical
  intro L
  let ψ := mobiusWeight L
  let w_src : Finset (PyramidVertex h) → K := fun z => if s ∉ z then ψ z else 0
  have hsrc_or (f : PyramidVertex h → Fin t) {Q : Prop} (hQ : ¬ Q) :
      ((∃ s' : PyramidVertex h, s'.level = 0 ∧
        ((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n), genPyramidVid hn_mt s c) =
          (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s' (f s'))) ∨ Q) ↔ f s = c := by
    constructor
    · rintro (⟨s', _, heq⟩ | hq)
      · obtain ⟨rfl, hfc⟩ := genPyramidVid_inj hn_mt (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        exact hfc
      · exact absurd hq hQ
    · intro hfc
      exact Or.inl ⟨s, hs, by rw [hfc]⟩
  have hmask :
      ∀ x y : PyramidVertex h → Fin t,
        posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt) (eqLiftMatrix (t := t) ψ)
            (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c) x y =
          if x s = c then eqLiftMatrix (t := t) w_src x y else 0 := by
    intro x y
    have ha_iff : (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c) ∈
        genPyramidAlice hn_mt x ↔ x s = c := by
      simp only [genPyramidAlice, Finset.mem_filter, Finset.mem_univ, true_and]
      refine hsrc_or x ?_
      rintro (⟨_, _, heq⟩ | heq)
      · exact genPyramidVid_ne_src hn_mt _ _ (Prod.mk.inj heq).1.symm
      · exact genPyramidVid_ne_src hn_mt _ _ (Prod.mk.inj heq).1.symm
    have hb_iff : (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c) ∈
        genPyramidBob hn_mt y ↔ y s = c := by
      simp only [genPyramidBob, Finset.mem_filter, Finset.mem_univ, true_and]
      refine hsrc_or y ?_
      rintro (⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, heq⟩)
      · exact genPyramidVid_ne_src hn_mt _ _ (Prod.mk.inj heq).1.symm
      · exact genPyramidVid_ne_src hn_mt _ _ (Prod.mk.inj heq).1.symm
    simp only [posWitnessSlice, witnessMatrix, Matrix.of_apply, decide_eq_true_eq,
      decide_eq_false_iff_not, ha_iff, hb_iff, eqLiftMatrix, w_src, eqSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hxc : x s = c
    · subst hxc
      by_cases hxy : x s = y s
      · simp [hxy]
      · have hyx : y s ≠ x s := fun h => hxy h.symm
        simp [hxy, hyx]
    · simp [hxc]
  have hvan : ∀ T : Finset (PyramidVertex h), T.card ≤ h - 2 →
      ∑ z ∈ Finset.univ.filter (T ⊆ ·), w_src z = 0 := by
    intro T hT
    rw [show (∑ z ∈ Finset.univ.filter (T ⊆ ·), w_src z) = L T - L (insert s T) from
      sum_mobiusWeight_not_mem L s T]
    have hcard : (insert s T).card ≤ h + 1 := (Finset.card_insert_le s T).trans (by omega)
    simp only [L, revReachable_source_iff hs hcard, sub_self]
  calc (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt) (eqLiftMatrix (t := t) ψ)
          (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c)).rank
      ≤ (eqLiftMatrix (t := t) w_src).rank := rank_rowMask_le (fun x => x s = c) _ _ hmask
    _ ≤ _ := by
        simpa only [show h - 2 + 1 = h - 1 by omega] using rank_eqLiftMatrix_le ht_ne hvan

open scoped Classical in
/-- Internal-triple witness-slice rank ceiling for the reversible-pebbling dual on `Π_h`. -/
private theorem rank_posWitnessSlice_genPyramid_internal_le {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (w : PyramidVertex h) (hw : 1 ≤ w.level) (a b c : Fin t) :
    let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t) (mobiusWeight L))
      (genPyramidVid hn_mt (leftParent w hw) a, genPyramidVid hn_mt (rightParent w hw) b,
        genPyramidVid hn_mt w c)).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  classical
  intro L
  let ψ := mobiusWeight L
  let u := leftParent w hw
  let v := rightParent w hw
  let w_int : Finset (PyramidVertex h) → K := fun z => if u ∈ z ∧ v ∈ z ∧ w ∉ z then ψ z else 0
  have hmask :
      ∀ x y : PyramidVertex h → Fin t,
        posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt) (eqLiftMatrix (t := t) ψ)
            (genPyramidVid hn_mt u a, genPyramidVid hn_mt v b, genPyramidVid hn_mt w c) x y =
          if x u = a ∧ x v = b ∧ x w = c then eqLiftMatrix (t := t) w_int x y else 0 := by
    intro x y
    have ha_iff :
        (genPyramidVid hn_mt u a, genPyramidVid hn_mt v b, genPyramidVid hn_mt w c) ∈
          genPyramidAlice hn_mt x ↔ x u = a ∧ x v = b ∧ x w = c := by
      simp only [genPyramidAlice, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, _, heq⟩ | ⟨w', hw', heq⟩ | heq)
        · exact absurd (Prod.mk.inj heq).1 (genPyramidVid_ne_src hn_mt _ _)
        · rcases Prod.mk.inj heq with ⟨hl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨hr, hm⟩
          obtain ⟨rfl, hcw⟩ := genPyramidVid_inj hn_mt hm.symm
          exact ⟨(genPyramidVid_inj hn_mt hl.symm).2, (genPyramidVid_inj hn_mt hr.symm).2, hcw⟩
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2 (genPyramidVid_ne_tgt hn_mt _ _)
      · rintro ⟨hau, hbv, hcw⟩
        exact Or.inr (Or.inl ⟨w, hw, by simp only [u, v, hau, hbv, hcw]⟩)
    have hb_iff :
        (genPyramidVid hn_mt u a, genPyramidVid hn_mt v b, genPyramidVid hn_mt w c) ∈
          genPyramidBob hn_mt y ↔ ¬ (a = y u ∧ b = y v ∧ c ≠ y w) := by
      simp only [genPyramidBob, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, _, heq⟩ | ⟨w', hw', a', b', c', hcond, heq⟩ | ⟨_, _, heq⟩)
        · exact absurd (Prod.mk.inj heq).1 (genPyramidVid_ne_src hn_mt _ _)
        · rcases Prod.mk.inj heq with ⟨hl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨hr, hm⟩
          obtain ⟨rfl, rfl⟩ := genPyramidVid_inj hn_mt hm.symm
          obtain ⟨_, rfl⟩ := genPyramidVid_inj hn_mt hl.symm
          obtain ⟨_, rfl⟩ := genPyramidVid_inj hn_mt hr.symm
          exact hcond
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2 (genPyramidVid_ne_tgt hn_mt _ _)
      · intro hcond
        exact Or.inr (Or.inl ⟨w, hw, a, b, c, hcond, rfl⟩)
    simp only [posWitnessSlice, witnessMatrix, Matrix.of_apply, decide_eq_true_eq,
      decide_eq_false_iff_not, ha_iff, hb_iff, not_not, eqLiftMatrix, w_int, eqSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x u = a ∧ x v = b ∧ x w = c
    · rcases hx with ⟨rfl, rfl, rfl⟩
      simp only [and_self, true_and, ↓reduceIte]
      by_cases hcond : x u = y u ∧ x v = y v ∧ x w ≠ y w <;> simp [hcond]
    · simp [hx]
  have hvan : ∀ T : Finset (PyramidVertex h), T.card ≤ h - 2 →
      ∑ z ∈ Finset.univ.filter (T ⊆ ·), w_int z = 0 := by
    intro T hT
    have hrew :
        (∑ z ∈ Finset.univ.filter (T ⊆ ·), w_int z) =
          ∑ z ∈ Finset.univ.filter (insert u (insert v T) ⊆ ·),
            if w ∉ z then ψ z else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [w_int, Finset.insert_subset_iff]
      by_cases hTz : T ⊆ z <;> by_cases huz : u ∈ z <;> by_cases hvz : v ∈ z <;>
        by_cases hwz : w ∈ z <;> simp [hTz, huz, hvz, hwz]
    rw [hrew, sum_mobiusWeight_not_mem L w (insert u (insert v T))]
    have hcard : (insert w (insert u (insert v T))).card ≤ h + 1 := by finset_card
    simp only [L, u, v, revReachable_internal_iff hw hcard, sub_self]
  calc (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt) (eqLiftMatrix (t := t) ψ)
          (genPyramidVid hn_mt u a, genPyramidVid hn_mt v b, genPyramidVid hn_mt w c)).rank
      ≤ (eqLiftMatrix (t := t) w_int).rank :=
        rank_rowMask_le (fun x => x u = a ∧ x v = b ∧ x w = c) _ _ hmask
    _ ≤ _ := by
        simpa only [show h - 2 + 1 = h - 1 by omega] using rank_eqLiftMatrix_le ht_ne hvan

open scoped Classical in
/-- Sink-triple witness-slice rank ceiling for the reversible-pebbling dual on `Π_h`. -/
private theorem rank_posWitnessSlice_genPyramid_sink_le {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (c : Fin t) :
    let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t) (mobiusWeight L))
      (genPyramidVid hn_mt (PyramidVertex.top h) c, genPyramidVid hn_mt (PyramidVertex.top h) c,
        ⟨n - 1, by omega⟩)).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  classical
  intro L
  let ψ := mobiusWeight L
  let w_top : Finset (PyramidVertex h) → K := fun z => if PyramidVertex.top h ∈ z then ψ z else 0
  have hmask :
      ∀ x y : PyramidVertex h → Fin t,
        posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt) (eqLiftMatrix (t := t) ψ)
            (genPyramidVid hn_mt (PyramidVertex.top h) c,
              genPyramidVid hn_mt (PyramidVertex.top h) c, ⟨n - 1, by omega⟩) x y =
          if x (PyramidVertex.top h) = c then eqLiftMatrix (t := t) w_top x y else 0 := by
    intro x y
    have ha_iff :
        (genPyramidVid hn_mt (PyramidVertex.top h) c,
          genPyramidVid hn_mt (PyramidVertex.top h) c, ⟨n - 1, by omega⟩) ∈
          genPyramidAlice hn_mt x ↔ x (PyramidVertex.top h) = c := by
      simp only [genPyramidAlice, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, _, heq⟩ | ⟨_, _, heq⟩ | heq)
        · exact absurd (Prod.mk.inj heq).1 (genPyramidVid_ne_src hn_mt _ _)
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2.symm (genPyramidVid_ne_tgt hn_mt _ _)
        · exact (genPyramidVid_inj hn_mt (Prod.mk.inj heq).1.symm).2
      · intro hxc
        exact Or.inr (Or.inr (by rw [hxc]))
    have hb_iff :
        (genPyramidVid hn_mt (PyramidVertex.top h) c,
          genPyramidVid hn_mt (PyramidVertex.top h) c, ⟨n - 1, by omega⟩) ∈
          genPyramidBob hn_mt y ↔ c ≠ y (PyramidVertex.top h) := by
      simp only [genPyramidBob, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨c', hne, heq⟩)
        · exact absurd (Prod.mk.inj heq).1 (genPyramidVid_ne_src hn_mt _ _)
        · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2.symm (genPyramidVid_ne_tgt hn_mt _ _)
        · obtain ⟨_, rfl⟩ := genPyramidVid_inj hn_mt (Prod.mk.inj heq).1.symm
          exact hne
      · intro hne
        exact Or.inr (Or.inr ⟨c, hne, rfl⟩)
    simp only [posWitnessSlice, witnessMatrix, Matrix.of_apply, decide_eq_true_eq,
      decide_eq_false_iff_not, ha_iff, hb_iff, not_not, eqLiftMatrix, w_top, eqSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxc : x (PyramidVertex.top h) = c
    · subst hxc
      by_cases hxy : x (PyramidVertex.top h) = y (PyramidVertex.top h) <;> simp [hxy]
    · simp [hxc]
  have hvan : ∀ T : Finset (PyramidVertex h), T.card ≤ h - 2 →
      ∑ z ∈ Finset.univ.filter (T ⊆ ·), w_top z = 0 := by
    intro T _
    have hrew :
        (∑ z ∈ Finset.univ.filter (T ⊆ ·), w_top z) =
          ∑ z ∈ Finset.univ.filter (insert (PyramidVertex.top h) T ⊆ ·), ψ z := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [w_top, Finset.insert_subset_iff]
      by_cases hTz : T ⊆ z <;> by_cases htz : PyramidVertex.top h ∈ z <;> simp [hTz, htz]
    rw [hrew, sum_mobiusWeight_superset L (insert (PyramidVertex.top h) T)]
    have hnot := not_revReachable_of_top_mem (by omega : 1 ≤ h)
      (Finset.mem_insert_self (PyramidVertex.top h) T)
    simp [L, hnot]
  calc (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt) (eqLiftMatrix (t := t) ψ)
          (genPyramidVid hn_mt (PyramidVertex.top h) c,
            genPyramidVid hn_mt (PyramidVertex.top h) c, ⟨n - 1, by omega⟩)).rank
      ≤ (eqLiftMatrix (t := t) w_top).rank :=
        rank_rowMask_le (fun x => x (PyramidVertex.top h) = c) _ _ hmask
    _ ≤ _ := by
        simpa only [show h - 2 + 1 = h - 1 by omega] using rank_eqLiftMatrix_le ht_ne hvan

/-- **Discrete all-field exponential lower bound for `GEN_n`**: for every height `h ≥ 2`,
`m = (h + 1) * (h + 2) / 2`, `n ≥ m * (4 * m + 2) + 2`, every field `K`, and every monotone span
program `P` over `K` separating `GenReachable n`, `3 * 4 ^ (h - 1) ≤ 4 * P.size`. -/
theorem three_mul_four_pow_le_four_mul_size_of_separates_gen {K : Type u} [Field K] {h n : ℕ}
    (hh : 2 ≤ h)
    (hn : ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ n)
    (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n))
    (hacc : ∀ S : Finset (Fin n × Fin n × Fin n), GenReachable n S → P.Accepts S)
    (hrej : ∀ S : Finset (Fin n × Fin n × Fin n), ¬ GenReachable n S → ¬ P.Accepts S) :
    3 * 4 ^ (h - 1) ≤ 4 * P.size := by
  classical
  have hm_card : Fintype.card (PyramidVertex h) = (h + 1) * (h + 2) / 2 := PyramidVertex.card h
  set m := Fintype.card (PyramidVertex h)
  have hm_ge : 6 ≤ m := by
    rw [hm_card]
    have : 12 ≤ (h + 1) * (h + 2) := by nlinarith
    omega
  obtain ⟨t, ht_cases, ht_ne⟩ := exists_gadget_size_ne_zero K m
  have h4m_le : 4 * m ≤ t - 1 := by rcases ht_cases with rfl | rfl <;> omega
  have ht_le : t ≤ 4 * m + 2 := by rcases ht_cases with rfl | rfl <;> omega
  have hn_mt : m * t + 2 ≤ n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left m ht_le) 2).trans (by rw [hm_card]; exact hn)
  let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
  let ψ : Finset (PyramidVertex h) → K := mobiusWeight L
  have hsum_ψ : ∑ z : Finset (PyramidVertex h), ψ z ≠ 0 := by
    have huniv : Finset.univ.filter ((∅ : Finset (PyramidVertex h)) ⊆ ·) = Finset.univ := by
      ext z; simp
    rw [← huniv, sum_mobiusWeight_superset L ∅]
    simp only [L, revReachable_empty h, ↓reduceIte]
    exact one_ne_zero
  set B : ℕ := ∑ k ∈ Finset.Icc (h - 1) m, m.choose k * (t - 1) ^ (m - k)
  have hslice_le (e : Fin n × Fin n × Fin n) :
      (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
        (eqLiftMatrix (t := t) ψ) e).rank ≤ B := by
    by_cases h1 : ∃ s : PyramidVertex h, ∃ c : Fin t,
        s.level = 0 ∧ e = (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c)
    · rcases h1 with ⟨s, c, hs, rfl⟩
      exact rank_posWitnessSlice_genPyramid_source_le hh ht_ne hn_mt s hs c
    · by_cases h2 : ∃ (w : PyramidVertex h) (hw : 1 ≤ w.level) (a b c : Fin t),
          e = (genPyramidVid hn_mt (leftParent w hw) a,
            genPyramidVid hn_mt (rightParent w hw) b, genPyramidVid hn_mt w c)
      · rcases h2 with ⟨w, hw, a, b, c, rfl⟩
        exact rank_posWitnessSlice_genPyramid_internal_le hh ht_ne hn_mt w hw a b c
      · by_cases h3 : ∃ c : Fin t, e = (genPyramidVid hn_mt (PyramidVertex.top h) c,
            genPyramidVid hn_mt (PyramidVertex.top h) c, ⟨n - 1, by omega⟩)
        · rcases h3 with ⟨c, rfl⟩
          exact rank_posWitnessSlice_genPyramid_sink_le hh ht_ne hn_mt c
        · have hzero : posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
              (eqLiftMatrix (t := t) ψ) e = 0 := by
            ext x y
            have hnot : e ∉ genPyramidAlice hn_mt x := by
              intro hmem
              rcases (Finset.mem_filter.mp hmem).2 with ⟨s, hs, heq⟩ | ⟨w, hw, heq⟩ | heq
              · exact h1 ⟨s, x s, hs, heq⟩
              · exact h2 ⟨w, hw, x (leftParent w hw), x (rightParent w hw), x w, heq⟩
              · exact h3 ⟨x (PyramidVertex.top h), heq⟩
            simp [posWitnessSlice, witnessMatrix, hnot]
          rw [hzero, Matrix.rank_zero]
          exact Nat.zero_le B
  have hmain : (t - 1) ^ m ≤ P.size * B := by
    calc (t - 1) ^ m
        ≤ (eqLiftMatrix (t := t) ψ).rank := rank_eqLiftMatrix_ge ht_ne hsum_ψ
      _ ≤ ∑ e : Fin n × Fin n × Fin n, P.rowDim e *
            (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
              (eqLiftMatrix (t := t) ψ) e).rank :=
          P.rank_le_sum_rowDim_mul_rank_posWitnessSlice _ _
            (fun x => hacc _ (genReachable_genPyramidAlice hn_mt x))
            (fun y => hrej _ (not_genReachable_genPyramidBob hn_mt y))
            (eqLiftMatrix (t := t) ψ)
      _ ≤ ∑ e : Fin n × Fin n × Fin n, P.rowDim e * B :=
          Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (hslice_le e)
      _ = P.size * B := by rw [← Finset.sum_mul, size]
  have hhm : h - 1 ≤ m := by
    rw [hm_card]
    have : 2 * h ≤ (h + 1) * (h + 2) := by nlinarith
    omega
  have htail : 3 * 4 ^ (h - 1) * B ≤ 4 * (t - 1) ^ m := geometric_tail_bound h4m_le hhm
  have hprod : 3 * 4 ^ (h - 1) * (t - 1) ^ m ≤ 4 * P.size * (t - 1) ^ m := by
    calc 3 * 4 ^ (h - 1) * (t - 1) ^ m
        ≤ 3 * 4 ^ (h - 1) * (P.size * B) := Nat.mul_le_mul_left _ hmain
      _ = P.size * (3 * 4 ^ (h - 1) * B) := by ring
      _ ≤ P.size * (4 * (t - 1) ^ m) := Nat.mul_le_mul_left _ htail
      _ = 4 * P.size * (t - 1) ^ m := by ring
  exact Nat.le_of_mul_le_mul_right hprod (Nat.pow_pos (by omega))

/-- Power-of-two corollary of `three_mul_four_pow_le_four_mul_size_of_separates_gen`:
`2 ^ (2 * h - 3) ≤ P.size` over every field `K`. -/
theorem two_pow_two_mul_sub_three_le_size_gen {K : Type u} [Field K] {h n : ℕ}
    (hh : 2 ≤ h)
    (hn : ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ n)
    (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n))
    (hacc : ∀ S : Finset (Fin n × Fin n × Fin n), GenReachable n S → P.Accepts S)
    (hrej : ∀ S : Finset (Fin n × Fin n × Fin n), ¬ GenReachable n S → ¬ P.Accepts S) :
    2 ^ (2 * h - 3) ≤ P.size := by
  have hbound := three_mul_four_pow_le_four_mul_size_of_separates_gen hh hn P hacc hrej
  have h2pow : 4 * 2 ^ (2 * h - 3) ≤ 3 * 4 ^ (h - 1) := by
    have h4eq : 4 ^ (h - 1) = 2 ^ (2 * (h - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h4mul : 4 * 2 ^ (2 * h - 3) = 2 * 2 ^ (2 * (h - 1)) := by
      calc 4 * 2 ^ (2 * h - 3) = 2 ^ 2 * 2 ^ (2 * h - 3) := by norm_num
        _ = 2 ^ (2 + (2 * h - 3)) := (pow_add 2 2 (2 * h - 3)).symm
        _ = 2 ^ (1 + 2 * (h - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (2 * (h - 1)) := by rw [pow_add, pow_one]
    rw [h4eq, h4mul]
    omega
  exact Nat.le_of_mul_le_mul_left (h2pow.trans hbound) (by norm_num)

private theorem pyramid_gadget_size_le_pow_four (h : ℕ) :
    ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ (h + 2) ^ 4 := by
  set m := (h + 1) * (h + 2) / 2
  have h2m : 2 * m = (h + 1) * (h + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (h + 1)).two_dvd
  have hrew : m * (4 * m + 2) + 2 = (2 * m) ^ 2 + 2 * m + 2 := by ring
  rw [hrew, h2m]
  nlinarith [sq_nonneg (h + 1), sq_nonneg (h + 2)]

/-- **Explicit all-field exponential monotone span program lower bound for `GEN_n`**:
for every `n ≥ 6561` (`= 9 ^ 4`), every field `K`, and every monotone span program `P` over `K`
computing `GenReachable n`, `(2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)`. -/
theorem two_pow_half_rpow_quarter_le_size_gen {K : Type u} [Field K] {n : ℕ} (hn : 6561 ≤ n)
    (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n))
    (hP : ∀ S : Finset (Fin n × Fin n × Fin n), P.Accepts S ↔ GenReachable n S) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ) := by
  set y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hy4 : y ^ (4 : ℕ) = (n : ℝ) := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have h9_le_y : (9 : ℝ) ≤ y := by
    have h94 : (9 : ℝ) ^ (4 : ℕ) ≤ y ^ (4 : ℕ) := by
      rw [hy4]
      exact_mod_cast hn
    exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 9) hy_nonneg (by norm_num)).mp h94
  have h9_le_floor : 9 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast h9_le_y)
  set h : ℕ := Nat.floor y - 2
  have hh2 : 2 ≤ h := by omega
  have hh_add : h + 2 = Nat.floor y := by omega
  have hpow_le_n : (h + 2) ^ 4 ≤ n := by
    have hle : ((h + 2 : ℕ) : ℝ) ≤ y := by
      rw [hh_add]
      exact Nat.floor_le hy_nonneg
    have hpow : ((h + 2 : ℕ) : ℝ) ^ (4 : ℕ) ≤ y ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 4
    rw [hy4] at hpow
    exact_mod_cast hpow
  have hn_gadget :
      ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ n :=
    (pyramid_gadget_size_le_pow_four h).trans hpow_le_n
  have hnat : 2 ^ (2 * h - 3) ≤ P.size :=
    two_pow_two_mul_sub_three_le_size_gen hh2 hn_gadget P
      (fun S hS => (hP S).mpr hS) (fun S hS hA => hS ((hP S).mp hA))
  have hexp : (1 / 2 : ℝ) * y ≤ ((2 * h - 3 : ℕ) : ℝ) := by
    have hlt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
    have hfl : (Nat.floor y : ℝ) = (h : ℝ) + 2 := by exact_mod_cast hh_add.symm
    have hsub : ((2 * h - 3 : ℕ) : ℝ) = 2 * (h : ℝ) - 3 := by
      have h3 : 3 ≤ 2 * h := by omega
      rw [Nat.cast_sub h3, Nat.cast_mul]
      norm_num
    linarith
  calc (2 : ℝ) ^ ((1 / 2 : ℝ) * y)
      ≤ (2 : ℝ) ^ (((2 * h - 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (2 * h - 3) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
    _ ≤ (P.size : ℝ) := by exact_mod_cast hnat

/-- Reindexed form of `two_pow_half_rpow_quarter_le_size_gen` for any party type `Party` equipped
with an equivalence `e : Party ≃ Fin n × Fin n × Fin n`. -/
theorem two_pow_half_rpow_quarter_le_size_gen_equiv {K : Type u} [Field K]
    {Party : Type*} [Fintype Party] {n : ℕ} (hn : 6561 ≤ n)
    (e : Party ≃ Fin n × Fin n × Fin n)
    (P : MonotoneSpanProgram K Party)
    (hP : ∀ s : Finset Party, P.Accepts s ↔ GenReachable n (s.map e.toEmbedding)) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ) := by
  have hQ : ∀ S : Finset (Fin n × Fin n × Fin n), (P.reindex e).Accepts S ↔ GenReachable n S := by
    intro S
    rw [P.accepts_reindex e S, hP (S.map e.symm.toEmbedding)]
    have hmap : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
      ext x
      simp
    rw [hmap]
  simpa only [P.size_reindex e] using two_pow_half_rpow_quarter_le_size_gen hn (P.reindex e) hQ

/-- Existential form of the unconditional all-field exponential monotone span program lower bound
for `GEN_n` (with explicit constants `δ = 1 / 4`, `C = 1 / 2`, `n₀ = 6561`). -/
theorem exists_exp_monotoneSpanProgram_lowerBound_gen :
    ∃ (δ C : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ (n : ℕ), n₀ ≤ n →
        ∀ (K : Type u) [Field K] (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n)),
          (∀ S : Finset (Fin n × Fin n × Fin n), P.Accepts S ↔ GenReachable n S) →
          (2 : ℝ) ^ (C * (n : ℝ) ^ δ) ≤ (P.size : ℝ) :=
  ⟨1 / 4, 1 / 2, 6561, by norm_num, by norm_num,
    fun _ hn _ _ P hP => two_pow_half_rpow_quarter_le_size_gen hn P hP⟩

end GenLowerBound

end Cslib.Circuits.MonotoneSpanProgram
