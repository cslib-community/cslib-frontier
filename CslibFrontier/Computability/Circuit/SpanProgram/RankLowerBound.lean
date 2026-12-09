/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.STConnectivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Monotone Span Program Rank Lower Bounds, Connectivity Separation, and Submodular Rank Ceiling

This module develops linear-algebraic lower-bound tools, formula compilation, an undirected
connectivity separation, and a submodular matrix-rank upper bound for monotone span programs
(`Cslib.Circuits.MonotoneSpanProgram`, [BonehShoup2023]; [Jukna2012]):

1. **Rank-partition characterization and Hadamard-rank criterion** (after Gál [Gal2001];
   [Jukna2012]):
   - A monotone span program `P` of size `P.size = ∑ i, P.rowDim i` induces a decomposition
     `∑ i, R i = J` of the all-ones matrix on accepted × rejected inputs with
     `supp (R i) ⊆ {(u, v) | i ∈ x u ∧ i ∉ y v}` and `(R i).rank ≤ P.rowDim i`
     (`exists_gal_partition`).
   - Conversely, any such partition for a predicate `f` with `¬ f ∅` compiles into a
     `MonotoneSpanProgram` computing `f` of size at most `∑ i, (R i).rank` over every field `F`
     (`exists_monotoneSpanProgram_of_gal_partition`).
   - Taking Hadamard products (`Matrix.rank_hadamard_le`) with an arbitrary matrix `A` yields the
     lower-bound criterion `A.rank ≤ ∑ i, P.rowDim i * (posWitnessSlice x y A i).rank`
     (`rank_le_sum_rowDim_mul_rank_posWitnessSlice`,
     `rank_le_size_mul_sup_rank_posWitnessSlice`).
2. **Monotone formula simulation (`mFormula ≤ mSP`)** (after Karchmer–Wigderson
   [KarchmerWigderson1993]; [Jukna2012]): using the `singleton`, `or`, and `and`
   combinators from `CslibFrontier.Computability.Circuit.SpanProgram.Composition`, every monotone
   formula `φ` with `φ(0^n) = false` compiles over every field `F` to a monotone span program of
   size at most `φ.leafSize` (`exists_monotoneSpanProgram_of_formula`).
3. **Undirected `s`–`t` connectivity (`stConnectivity`) upper bound and super-polynomial separation
   from monotone formulas**:
   - Over every field `F` and distinct vertices `s ≠ t` of `Fin n`, undirected `s`–`t`
     connectivity `Cslib.BitString.Graph.stConnectivity s t` admits an incidence monotone span
     program of size `edgeCount n = n.choose 2` (`exists_monotoneSpanProgram_stConnectivity`).
   - Combined with `Cslib.Circuits.Monotone.two_pow_le_leafSize_of_computes_stConnectivity`
     ([KarchmerWigderson1990]), this separates polynomial-size monotone span programs from
     super-polynomial `N ^ (Ω(log N))` monotone formula leaf size on
     `BitString.Graph.stConnectivity` (`exists_stConnectivity_msp_and_formula_lower_bound`).
4. **Submodular complexity measure ceiling and non-monotone `4 N` witness-rank upper bound** (after
   Razborov [Razborov1990], [Razborov1992Submodular]; [Jukna2012]):
   - Every `ℕ`-valued submodular measure `μ : (Finset Party → Bool) → ℕ` vanishing on constants
     satisfies `μ f ≤ 2 * ∑ i, (μ (lit⁺ i) + μ (lit⁻ i))` (`submodular_le_two_mul_sum_literals`,
     an `ℕ`-valued variant without literal normalization), proved via averaging over uniform
     Boolean functions on subsets `S ⊆ Party` and XOR-bijection on the symmetrized measure
     `g ↦ μ g + μ (fun s => !g s)`.
   - For any matrix `A : Matrix U V F`, the witness-matrix rank `g ↦ (witnessMatrix x y A g).rank`
     is submodular (`rank_witnessMatrix_submodular`, via row/column-space submodularity and the
     Frobenius corner rank inequality), vanishing on constants and agreeing with `A.rank` on any
     separator of disjoint `x, y`.
   - Combining the two yields
     `A.rank ≤ 2 * ∑ i, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank)`
     (`rank_le_two_mul_sum_pos_add_neg_witnessSlice`) and
     `A.rank ≤ 4 * Fintype.card Party * max_{i, b} rank`
     (`rank_le_four_mul_card_mul_sup_witnessSlice`). These theorems prove the upper bound on the
     two-sided rank ratio; the matching lower-bound role for non-monotone span programs and
     De Morgan formulas is outside the scope of this module.

## Scope

This module formalizes the rank-partition characterization and Hadamard-rank criterion, monotone
formula simulation, undirected `stConnectivity` monotone span program and separation from
`two_pow_le_leafSize_of_computes_stConnectivity`, an `ℕ`-valued submodular complexity measure
ceiling, and the `4 N` upper bound on the two-sided witness-matrix rank ratio directly on
`Cslib.Circuits.MonotoneSpanProgram`, `Cslib.Circuits.Formula`, and
`Cslib.BitString.Graph.stConnectivity`. Exponential lower bounds for explicit monotone span
program families and the non-monotone formula/span-program lower-bound half of the two-sided rank
ratio are outside the scope of this module.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.size`: total row count `∑ i, P.rowDim i` of a monotone span
  program.
* `Cslib.Circuits.MonotoneSpanProgram.witnessMatrix`: witness matrix for a Boolean predicate `g`,
  retaining `(u, v)` with `g (x u) = true ∧ g (y v) = false`.
* `Cslib.Circuits.MonotoneSpanProgram.posWitnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.negWitnessSlice`: positive (`i ∈ x u ∧ i ∉ y v`) and
  negative (`i ∉ x u ∧ i ∈ y v`) witness slices, defined as `witnessMatrix` at positive and
  negative literal predicates.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.exists_gal_partition`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_gal_partition`: two-way
  rank-partition characterization of monotone span programs (after Gál [Gal2001]).
* `Cslib.Circuits.MonotoneSpanProgram.rank_le_sum_rowDim_mul_rank_posWitnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_size_mul_sup_rank_posWitnessSlice`: Hadamard-rank
  lower-bound criterion (after Gál [Gal2001]).
* `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_formula`: every monotone
  formula rejecting the all-false input compiles to a monotone span program of size at most its
  leaf size (after Karchmer–Wigderson [KarchmerWigderson1993]).
* `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_stConnectivity`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_stConnectivity_msp_and_formula_lower_bound`:
  `edgeCount n`-row monotone span program for `BitString.Graph.stConnectivity s t` over every
  field, paired with `two_pow_le_leafSize_of_computes_stConnectivity` ([KarchmerWigderson1990]).
* `Cslib.Circuits.MonotoneSpanProgram.submodular_le_two_mul_sum_literals`: `ℕ`-valued submodular
  complexity measure ceiling (after Razborov [Razborov1992Submodular]).
* `Cslib.Circuits.MonotoneSpanProgram.rank_witnessMatrix_submodular`: submodularity of the
  witness-matrix rank measure (after Razborov [Razborov1990]).
* `Cslib.Circuits.MonotoneSpanProgram.rank_le_two_mul_sum_pos_add_neg_witnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_four_mul_card_mul_sup_witnessSlice`: `4 N` upper
  bound on the two-sided witness-matrix rank ratio (after Razborov [Razborov1990],
  [Razborov1992Submodular]).

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6.
* [Gal2001] Anna Gál, *A Characterization of Span Program Size and Improved Lower Bounds for
  Monotone Span Programs*, Computational Complexity 10(4), 2001.
* [Jukna2012] Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*.
* [KarchmerWigderson1990] Mauricio Karchmer and Avi Wigderson, *Monotone circuits for connectivity
  require super-logarithmic depth*, SIAM J. Discrete Math. 3(2), 1990.
* [KarchmerWigderson1993] Mauricio Karchmer and Avi Wigderson, *On Span Programs*, Structures 1993.
* [Razborov1990] Alexander A. Razborov, *Applications of Matrix Methods to the Theory of Lower
  Bounds in Computational Complexity*, Combinatorica 10(1), 1990.
* [Razborov1992Submodular] Alexander A. Razborov, *On Submodular Complexity Measures*, LMS Lecture
  Note Series 169, 1992.
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

/-! ### Size, witness matrices, and slices -/

/-- The size of a monotone span program `P` over a finite party set: the total number of matrix
rows `∑ i, P.rowDim i` ([Gal2001]; [Jukna2012]). -/
@[expose] def size {F Party : Type*} [Fintype Party] (P : MonotoneSpanProgram F Party) : ℕ :=
  ∑ i : Party, P.rowDim i

/-- The witness matrix of a Boolean predicate `g : Finset Party → Bool` on `A : Matrix U V F`:
retains `(u, v)` when `g (x u) = true` and `g (y v) = false`, and zeros all other entries. -/
@[expose] def witnessMatrix {F Party U V : Type*} [Zero F]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F)
    (g : Finset Party → Bool) : Matrix U V F :=
  Matrix.of fun u v => if g (x u) = true ∧ g (y v) = false then A u v else 0

/-- The `i`-th monotone (positive) witness slice of `A : Matrix U V F`: `witnessMatrix` at the
positive literal `s ↦ decide (i ∈ s)` (retaining entries with `i ∈ x u` and `i ∉ y v`). -/
@[expose] def posWitnessSlice {F Party U V : Type*} [Zero F] [DecidableEq Party]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F) (i : Party) :
    Matrix U V F :=
  witnessMatrix x y A fun s => decide (i ∈ s)

/-- The `i`-th negative witness slice of `A : Matrix U V F`: `witnessMatrix` at the negative
literal `s ↦ !decide (i ∈ s)` (retaining entries with `i ∉ x u` and `i ∈ y v`). -/
@[expose] def negWitnessSlice {F Party U V : Type*} [Zero F] [DecidableEq Party]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F) (i : Party) :
    Matrix U V F :=
  witnessMatrix x y A fun s => !decide (i ∈ s)

/-! ### Section 1: Rank-partition characterization and Hadamard-rank criterion -/

section GalRank

variable {F Party U V : Type*} [Field F]

/-- **Rank-partition theorem (forward direction)** (after Gál [Gal2001]; [Jukna2012]):
any monotone span program `P` induces a decomposition `∑ i, R i = J` of the all-ones matrix on
accepted × rejected coalitions with `supp (R i) ⊆ {(u, v) | i ∈ x u ∧ i ∉ y v}` and
`(R i).rank ≤ P.rowDim i`. -/
theorem exists_gal_partition [Fintype Party] [Finite V]
    (P : MonotoneSpanProgram F Party)
    (x : U → Finset Party) (y : V → Finset Party)
    (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v)) :
    ∃ R : Party → Matrix U V F,
      (∀ i u v, R i u v ≠ 0 → i ∈ x u ∧ i ∉ y v) ∧
      (∀ i, (R i).rank ≤ P.rowDim i) ∧
      (∑ i : Party, R i = Matrix.of fun _ _ => (1 : F)) := by
  classical
  cases nonempty_fintype V
  choose w hw using fun u => (P.accepts_iff_exists_vecMul (x u)).mp (hx u)
  choose kv hkv0 hkv_null using fun v => P.exists_nullVector_of_not_accepts (hy v)
  let W : (i : Party) → Matrix U (Fin (P.rowDim i)) F := fun i =>
    Matrix.of fun u r => if hi : i ∈ x u then w u ⟨i, hi⟩ r else 0
  let Z : (i : Party) → Matrix (Fin (P.rowDim i)) V F := fun i =>
    Matrix.of fun r v => Matrix.mulVec (P.matrix i) (kv v) r
  refine ⟨fun i => W i * Z i, ?_, ?_, ?_⟩
  · intro i u v hne
    by_contra hnot
    apply hne
    simp only [Matrix.mul_apply, Matrix.of_apply, W, Z]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hiu : i ∈ x u
    · have hiv : i ∈ y v := by tauto
      rw [hkv_null v i hiv, Pi.zero_apply, mul_zero]
    · simp [hiu]
  · intro i
    calc (W i * Z i).rank ≤ (Z i).rank := Matrix.rank_mul_le_right (W i) (Z i)
      _ ≤ Fintype.card (Fin (P.rowDim i)) := (Z i).rank_le_card_height
      _ = P.rowDim i := Fintype.card_fin _
  · ext u v
    rw [Matrix.sum_apply, Matrix.of_apply]
    have hdot : dotProduct P.target (kv v) = 1 := by
      rw [target, single_one_dotProduct, hkv0 v]
    rw [← hdot, ← hw u, sum_dotProduct]
    have h1 :
        (∑ i : Party, (W i * Z i) u v) =
          ∑ i ∈ (x u).attach, (W i.val * Z i.val) u v := by
      rw [← Finset.sum_subset (Finset.subset_univ (x u))]
      · exact (Finset.sum_attach (x u) (fun i => (W i * Z i) u v)).symm
      · intro i _ hi
        simp only [Matrix.mul_apply, Matrix.of_apply, W, Z, hi, ↓reduceDIte, zero_mul,
          Finset.sum_const_zero]
    rw [h1]
    have h2 :
        (∑ i ∈ (x u).attach, (W i.val * Z i.val) u v) =
          ∑ i : ↥(x u), (W i.val * Z i.val) u v := rfl
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, W, Z, i.property, ↓reduceDIte]
    rw [← Matrix.dotProduct_mulVec]
    rfl

/-- Enumerate a finite type `α` containing `a₀` as `Fin (d + 1)` with `e 0 = a₀`. -/
private theorem exists_equiv_fin_succ_zero {α : Type*} [Finite α] (a₀ : α) :
    ∃ (d : ℕ) (e : Fin (d + 1) ≃ α), e 0 = a₀ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  let d : ℕ := Fintype.card α - 1
  have hcard : Fintype.card α = d + 1 := (Nat.sub_add_cancel hpos).symm
  let e₀ : α ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  exact ⟨d, (Equiv.swap 0 (e₀ a₀)).trans e₀.symm, by simp⟩

/-- **Rank-partition theorem (converse direction)** (after Gál [Gal2001]; [Jukna2012]):
given a decidable predicate `f` on `Finset Party` with `¬ f ∅` and a rank partition `∑ i, R i = J`
supported on `i ∈ u ∧ i ∉ v`, there exists a `MonotoneSpanProgram` over `F` computing `f` of size
at most `∑ i, (R i).rank`. -/
theorem exists_monotoneSpanProgram_of_gal_partition [Fintype Party]
    (f : Finset Party → Prop) (h0 : ¬ f ∅)
    (R : Party → Matrix {s : Finset Party // f s} {t : Finset Party // ¬ f t} F)
    (hsupp : ∀ i u v, R i u v ≠ 0 → i ∈ u.val ∧ i ∉ v.val)
    (hsum : ∑ i : Party, R i = Matrix.of fun _ _ => (1 : F)) :
    ∃ P : MonotoneSpanProgram F Party,
      P.size ≤ ∑ i : Party, (R i).rank ∧ ∀ s : Finset Party, P.Accepts s ↔ f s := by
  classical
  let U := {s : Finset Party // f s}
  let V := {t : Finset Party // ¬ f t}
  let v₀ : V := ⟨∅, h0⟩
  obtain ⟨tailDim, e, he0⟩ := exists_equiv_fin_succ_zero v₀
  let Rsub (i : Party) : Matrix {u : U // i ∈ u.val} {v : V // i ∉ v.val} F :=
    Matrix.of fun u v => R i u.val v.val
  have hrank_le (i : Party) : (Rsub i).rank ≤ (R i).rank := by
    let P_u : Matrix {u : U // i ∈ u.val} U F := Matrix.of fun u u' => if u.val = u' then 1 else 0
    let Q_v : Matrix V {v : V // i ∉ v.val} F := Matrix.of fun v' v => if v' = v.val then 1 else 0
    have hfac : Rsub i = P_u * R i * Q_v := by
      ext u v
      simp [Rsub, P_u, Q_v, Matrix.mul_apply]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  choose W Z hWZ using fun i => (Rsub i).exists_eq_mul_rank
  let Mraw (i : Party) (r : Fin (Rsub i).rank) (v : V) : F :=
    if hv : i ∉ v.val then Z i r ⟨v, hv⟩ else 0
  let P : MonotoneSpanProgram F Party :=
    { tailDim := tailDim
      rowDim := fun i => (Rsub i).rank
      matrix := fun i => Matrix.of fun r j =>
        if j = 0 then Mraw i r v₀ else Mraw i r (e j) - Mraw i r v₀ }
  refine ⟨P, Finset.sum_le_sum fun i _ => hrank_le i, fun s => ⟨?_, ?_⟩⟩
  · intro hacc
    by_contra hns
    let v : V := ⟨s, hns⟩
    let jv : Fin (tailDim + 1) := e.symm v
    let nv : Fin (tailDim + 1) → F :=
      if jv = 0 then Pi.single 0 1 else Pi.single 0 1 + Pi.single jv 1
    have hnv0 : nv 0 = 1 := by
      by_cases hj : jv = 0
      · simp [nv, hj]
      · simp only [nv, hj, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hj),
          add_zero, ↓reduceIte]
    have hnull : ∀ i ∈ s, Matrix.mulVec (P.matrix i) nv = 0 := by
      intro i hi
      ext r
      have hraw_zero : Mraw i r v = 0 := by simp [Mraw, v, hi]
      by_cases hj : jv = 0
      · have hv_eq : v = v₀ := by
          have : e jv = e 0 := congrArg e hj
          simpa [jv, he0] using this
        simp only [Matrix.mulVec, dotProduct, nv, hj, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, P, Matrix.of_apply, Pi.zero_apply]
        simpa [hv_eq] using hraw_zero
      · have hejv : e jv = v := e.apply_symm_apply v
        simp only [Matrix.mulVec, dotProduct, nv, hj, ↓reduceIte, Pi.add_apply, mul_add,
          Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, P, Matrix.of_apply, Pi.zero_apply]
        rw [hejv, add_sub_cancel, hraw_zero]
    exact P.not_accepts_of_exists_nullVector nv hnv0 hnull hacc
  · intro hs
    rw [P.accepts_iff_exists_vecMul]
    let u : U := ⟨s, hs⟩
    refine ⟨fun i r => W i.val ⟨u, i.property⟩ r, ?_⟩
    have hraw_sum (v : V) :
        ∑ i : s, ∑ r : Fin (Rsub i.val).rank, W i.val ⟨u, i.property⟩ r * Mraw i.val r v = 1 := by
      have hterm (i : ↥s) :
          (∑ r : Fin (Rsub i.val).rank, W i.val ⟨u,
              i.property⟩ r * Mraw i.val r v) = R i.val u v := by
        by_cases hv : i.val ∉ v.val
        · have hmul := congrArg (fun M : Matrix _ _ F => M ⟨u, i.property⟩ ⟨v, hv⟩) (hWZ i.val)
          simpa [Rsub, Mraw, hv, Matrix.mul_apply] using hmul.symm
        · have hzero : R i.val u v = 0 := by
            by_contra hne
            exact hv (hsupp i.val u v hne).2
          simp [Mraw, hv, hzero]
      have h1 : (∑ i : s, ∑ r : Fin (Rsub i.val).rank, W i.val ⟨u, i.property⟩ r * Mraw i.val r v) =
          ∑ i ∈ s, R i u v := by
        calc (∑ i : s, ∑ r : Fin (Rsub i.val).rank, W i.val ⟨u, i.property⟩ r * Mraw i.val r v)
            = ∑ i : s, R i.val u v := Finset.sum_congr rfl fun i _ => hterm i
          _ = ∑ i ∈ s, R i u v := Finset.sum_coe_sort s fun i => R i u v
      rw [h1]
      have h2 : ∑ i ∈ s, R i u v = ∑ i : Party, R i u v := by
        refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
        by_contra hne
        exact hi (hsupp i u v hne).1
      rw [h2, ← Matrix.sum_apply, hsum, Matrix.of_apply]
    ext j
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, P, Matrix.of_apply, target,
      Pi.single_apply]
    by_cases hj : j = 0
    · subst hj
      simpa using hraw_sum v₀
    · simp only [hj, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
      rw [hraw_sum (e j), hraw_sum v₀, sub_self]

/-- **Hadamard-rank lower-bound criterion (weighted form)** (after Gál [Gal2001]; [Jukna2012],
Chapter 8): for every monotone span program `P` accepting every `x u` and rejecting every `y v`,
and every matrix `A : Matrix U V F`,
`A.rank ≤ ∑ i, P.rowDim i * (posWitnessSlice x y A i).rank`. -/
theorem rank_le_sum_rowDim_mul_rank_posWitnessSlice [Fintype Party] [DecidableEq Party] [Finite V]
    (P : MonotoneSpanProgram F Party)
    (x : U → Finset Party) (y : V → Finset Party)
    (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (A : Matrix U V F) :
    A.rank ≤ ∑ i : Party, P.rowDim i * (posWitnessSlice x y A i).rank := by
  cases nonempty_fintype V
  obtain ⟨R, hsupp, hrank, hsum⟩ := P.exists_gal_partition x y hx hy
  have hdecomp : A = ∑ i : Party, Matrix.of fun u v => posWitnessSlice x y A i u v * R i u v := by
    ext u v
    rw [Matrix.sum_apply]
    have hterm :
        (∑ i : Party, (Matrix.of fun u' v' => posWitnessSlice x y A i u' v' * R i u' v') u v) =
          ∑ i : Party, A u v * R i u v := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [posWitnessSlice, witnessMatrix, Matrix.of_apply]
      by_cases hcond : i ∈ x u ∧ i ∉ y v
      · simp [hcond]
      · have hR0 : R i u v = 0 := by
          by_contra hne
          exact hcond (hsupp i u v hne)
        simp [hcond, hR0]
    rw [hterm, ← Finset.mul_sum, ← Matrix.sum_apply, hsum, Matrix.of_apply, mul_one]
  conv_lhs => rw [hdecomp]
  calc (∑ i : Party, Matrix.of fun u v => posWitnessSlice x y A i u v * R i u v).rank
      ≤ ∑ i : Party, (Matrix.of fun u v => posWitnessSlice x y A i u v * R i u v).rank :=
        Matrix.rank_finset_sum_le Finset.univ _
    _ ≤ ∑ i : Party, (posWitnessSlice x y A i).rank * (R i).rank :=
        Finset.sum_le_sum fun i _ => Matrix.rank_hadamard_le (posWitnessSlice x y A i) (R i)
    _ ≤ ∑ i : Party, P.rowDim i * (posWitnessSlice x y A i).rank :=
        Finset.sum_le_sum fun i _ =>
          (Nat.mul_le_mul_left _ (hrank i)).trans_eq (Nat.mul_comm _ _)

/-- **Hadamard-rank lower-bound criterion (max form)** (after Gál [Gal2001]; [Jukna2012],
Chapter 8): `A.rank ≤ P.size * max_i (posWitnessSlice x y A i).rank`. -/
theorem rank_le_size_mul_sup_rank_posWitnessSlice [Fintype Party] [DecidableEq Party] [Finite V]
    (P : MonotoneSpanProgram F Party)
    (x : U → Finset Party) (y : V → Finset Party)
    (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (A : Matrix U V F) :
    A.rank ≤ P.size * Finset.univ.sup (fun i : Party => (posWitnessSlice x y A i).rank) := by
  calc A.rank ≤ ∑ i : Party, P.rowDim i * (posWitnessSlice x y A i).rank :=
        P.rank_le_sum_rowDim_mul_rank_posWitnessSlice x y hx hy A
    _ ≤ ∑ i : Party, P.rowDim i *
          Finset.univ.sup (fun j : Party => (posWitnessSlice x y A j).rank) :=
        Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_left _ (Finset.le_sup (f := fun j => (posWitnessSlice x y A j).rank)
            (Finset.mem_univ i))
    _ = P.size * Finset.univ.sup (fun i : Party => (posWitnessSlice x y A i).rank) := by
        rw [← Finset.sum_mul, size]

end GalRank

/-! ### Section 2: Monotone formula simulation (`mFormula ≤ mSP`) -/

section FormulaSim

variable {F Party : Type*} [Field F]

/-- The size of `P.or Q` is the sum of the sizes of `P` and `Q`. -/
@[simp]
theorem size_or [Fintype Party] (P Q : MonotoneSpanProgram F Party) :
    (P.or Q).size = P.size + Q.size := by
  simp [size, Finset.sum_add_distrib]

/-- The size of `P.and Q` is the sum of the sizes of `P` and `Q`. -/
@[simp]
theorem size_and [Fintype Party] (P Q : MonotoneSpanProgram F Party) :
    (P.and Q).size = P.size + Q.size := by
  simp [size, Finset.sum_add_distrib]

private theorem eval_eq_true_of_eval_false_eq_true {n : ℕ}
    (φ : Formula Monotone.signature n)
    (h0 : φ.eval Monotone.interpretation (fun _ => false) = true) (x : BitString n) :
    φ.eval Monotone.interpretation x = true :=
  Bool.eq_true_of_true_le (h0 ▸ Monotone.monotone_eval φ fun _ => Bool.false_le _)

/-- **Monotone formula simulation (`mFormula ≤ mSP`)** (after Karchmer–Wigderson
[KarchmerWigderson1993]; [Jukna2012]): over every field `F`, any monotone formula `φ`
rejecting the all-false input compiles to a `MonotoneSpanProgram` of size at most `φ.leafSize`. -/
theorem exists_monotoneSpanProgram_of_formula (F : Type*) [Field F] {n : ℕ}
    (φ : Formula Monotone.signature n)
    (h0 : φ.eval Monotone.interpretation (fun _ => false) = false) :
    ∃ P : MonotoneSpanProgram F (Fin n),
      P.size ≤ φ.leafSize ∧
      ∀ x : BitString n,
        P.Accepts (Finset.univ.filter fun i => x i = true) ↔
          φ.eval Monotone.interpretation x = true := by
  induction φ with
  | input i =>
    refine ⟨singleton F i, by simp [size, singleton], fun x => ?_⟩
    simp [singleton_accepts_iff]
  | gate op args ih =>
    cases op with
    | const b =>
      cases b with
      | true => simp [Monotone.interpretation] at h0
      | false =>
        let P : MonotoneSpanProgram F (Fin n) :=
          { tailDim := 0
            rowDim := fun _ => 0
            matrix := fun _ => Matrix.of fun r _ => Fin.elim0 r }
        refine ⟨P, by simp [size, P], fun x => ?_⟩
        simp only [Formula.eval_gate, Monotone.interpretation_const, Bool.false_eq_true, iff_false]
        exact P.not_accepts_of_exists_nullVector (fun _ => 1) rfl fun _ _ => by
          ext r; exact Fin.elim0 r
    | or =>
      simp only [Formula.eval_gate, Monotone.interpretation_or, Bool.or_eq_false_iff] at h0
      obtain ⟨P₁, hsz₁, hacc₁⟩ := ih 0 h0.1
      obtain ⟨P₂, hsz₂, hacc₂⟩ := ih 1 h0.2
      refine ⟨P₁.or P₂, ?_, fun x => ?_⟩
      · rw [size_or, Formula.leafSize_gate, Fin.sum_univ_two]
        exact Nat.add_le_add hsz₁ hsz₂
      · simp [or_accepts_iff, hacc₁, hacc₂, Monotone.interpretation_or]
    | and =>
      simp only [Formula.eval_gate, Monotone.interpretation_and, Bool.and_eq_false_iff] at h0
      by_cases h0_0 : (args 0).eval Monotone.interpretation (fun _ => false) = true
      · have h0_1 : (args 1).eval Monotone.interpretation (fun _ => false) = false :=
          h0.resolve_left (by simp [h0_0])
        obtain ⟨P₂, hsz₂, hacc₂⟩ := ih 1 h0_1
        refine ⟨P₂, ?_, fun x => ?_⟩
        · rw [Formula.leafSize_gate, Fin.sum_univ_two]
          omega
        · rw [hacc₂]
          simp [eval_eq_true_of_eval_false_eq_true (args 0) h0_0 x]
      · have hf0 : (args 0).eval Monotone.interpretation (fun _ => false) = false :=
          Bool.eq_false_iff.mpr h0_0
        by_cases h0_1 : (args 1).eval Monotone.interpretation (fun _ => false) = true
        · obtain ⟨P₁, hsz₁, hacc₁⟩ := ih 0 hf0
          refine ⟨P₁, ?_, fun x => ?_⟩
          · rw [Formula.leafSize_gate, Fin.sum_univ_two]
            omega
          · rw [hacc₁]
            simp [eval_eq_true_of_eval_false_eq_true (args 1) h0_1 x]
        · have hf1 : (args 1).eval Monotone.interpretation (fun _ => false) = false :=
            Bool.eq_false_iff.mpr h0_1
          obtain ⟨P₁, hsz₁, hacc₁⟩ := ih 0 hf0
          obtain ⟨P₂, hsz₂, hacc₂⟩ := ih 1 hf1
          refine ⟨P₁.and P₂, ?_, fun x => ?_⟩
          · rw [size_and, Formula.leafSize_gate, Fin.sum_univ_two]
            exact Nat.add_le_add hsz₁ hsz₂
          · simp [and_accepts_iff, hacc₁, hacc₂, Monotone.interpretation_and]

end FormulaSim

/-! ### Section 3: Undirected `s`–`t` connectivity (`stConnectivity`) span program and separation -/

section STConnectivity

private def EdgeReachable {V E : Type*} (endpoints : E → V × V) (s : Finset E)
    (src tgt : V) : Prop :=
  Relation.ReflTransGen
    (fun a b => ∃ e ∈ s, endpoints e = (a, b) ∨ endpoints e = (b, a)) src tgt

private theorem exists_stcon_msp (F : Type*) [Field F] {V E : Type*} [Finite V] [Fintype E]
    (src tgt : V) (hne : src ≠ tgt) (endpoints : E → V × V) :
    ∃ P : MonotoneSpanProgram F E,
      P.size = Fintype.card E ∧
      ∀ s : Finset E, P.Accepts s ↔ EdgeReachable endpoints s src tgt := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let W := {v : V // v ≠ tgt}
  let w₀ : W := ⟨src, hne⟩
  obtain ⟨tailDim, e, he0⟩ := exists_equiv_fin_succ_zero w₀
  let chi (v : V) : Fin (tailDim + 1) → F :=
    if hv : v = tgt then 0 else Pi.single (e.symm ⟨v, hv⟩) 1
  have hchi_src : chi src = Pi.single 0 1 := by
    have hsymm : e.symm w₀ = 0 := by rw [← he0, Equiv.symm_apply_apply]
    simp [chi, hne, w₀, hsymm]
  have hchi_tgt : chi tgt = 0 := by simp [chi]
  let P : MonotoneSpanProgram F E :=
    { tailDim := tailDim
      rowDim := fun _ => 1
      matrix := fun ed => Matrix.of fun _ j => (chi (endpoints ed).1 - chi (endpoints ed).2) j }
  refine ⟨P, by simp [size, P], fun s => ⟨?_, ?_⟩⟩
  · intro hacc
    by_contra hnot
    let nv : Fin (tailDim + 1) → F := fun j =>
      if EdgeReachable endpoints s src (e j).val then 1 else 0
    have hnv0 : nv 0 = 1 := by
      simp [nv, he0, w₀, EdgeReachable, Relation.ReflTransGen.refl]
    have hnull : ∀ ed ∈ s, Matrix.mulVec (P.matrix ed) nv = 0 := by
      intro ed hed
      ext r
      have hdot_chi (v : V) :
          dotProduct (chi v) nv = if EdgeReachable endpoints s src v then 1 else 0 := by
        by_cases hv : v = tgt
        · subst hv
          simp [chi, hnot]
        · simp [chi, hv, nv]
      have hreach_iff :
          EdgeReachable endpoints s src (endpoints ed).1 ↔
            EdgeReachable endpoints s src (endpoints ed).2 := by
        constructor
        · intro h1
          exact Relation.ReflTransGen.tail h1 ⟨ed, hed, Or.inl rfl⟩
        · intro h2
          exact Relation.ReflTransGen.tail h2 ⟨ed, hed, Or.inr rfl⟩
      simp only [Matrix.mulVec, P, Matrix.of_apply, Pi.zero_apply]
      have heq : dotProduct (fun j => (chi (endpoints ed).1 - chi (endpoints ed).2) j) nv =
          dotProduct (chi (endpoints ed).1) nv - dotProduct (chi (endpoints ed).2) nv := by
        simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [heq, hdot_chi, hdot_chi, hreach_iff, sub_self]
    exact P.not_accepts_of_exists_nullVector nv hnv0 hnull hacc
  · intro hreach
    rw [P.accepts_iff_exists_vecMul]
    suffices ∀ v : V, EdgeReachable endpoints s src v →
        ∃ w : (ed : ↥s) → Fin (P.rowDim ed.val) → F,
          ∑ ed : ↥s, Matrix.vecMul (w ed) (P.matrix ed.val) = chi src - chi v by
      obtain ⟨w, hw⟩ := this tgt hreach
      rw [hchi_src, hchi_tgt, sub_zero] at hw
      exact ⟨w, hw⟩
    intro v hv
    induction hv with
    | refl =>
      refine ⟨fun _ => 0, ?_⟩
      simp [Matrix.zero_vecMul, sub_self]
    | @tail b c _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨ed, hed, hdir⟩ := hstep
      let sgn : F := if endpoints ed = (b, c) then 1 else -1
      have hsgn : sgn • (chi (endpoints ed).1 - chi (endpoints ed).2) = chi b - chi c := by
        rcases hdir with hdir | hdir
        · simp [sgn, hdir]
        · by_cases hbc : b = c
          · subst hbc; simp [hdir, sub_self]
          · simp [sgn, hdir, hbc, Ne.symm hbc]
      refine ⟨fun m r => w m r + if m.val = ed then sgn else 0, ?_⟩
      have hadd :
          (∑ m : ↥s, Matrix.vecMul (fun r =>
              w m r + if m.val = ed then sgn else 0) (P.matrix m.val)) =
            (∑ m : ↥s, Matrix.vecMul (w m) (P.matrix m.val)) +
              ∑ m : ↥s, Matrix.vecMul (fun _ => if m.val = ed then sgn else 0) (P.matrix m.val) :=
                  by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact Matrix.add_vecMul _ _ _
      rw [hadd, hw]
      have hsingle :
          (∑ m : ↥s, Matrix.vecMul (fun _ => if m.val = ed then sgn else 0) (P.matrix m.val)) =
            sgn • (chi (endpoints ed).1 - chi (endpoints ed).2) := by
        rw [Finset.sum_eq_single ⟨ed, hed⟩]
        · ext j
          simp [Matrix.vecMul, dotProduct, P]
        · intro m _ hm
          have hne_m : m.val ≠ ed := fun h => hm (Subtype.ext h)
          ext j
          simp [Matrix.vecMul, dotProduct, hne_m]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      rw [hsingle, hsgn]
      abel

/-- **Incidence monotone span program for undirected `s`–`t` connectivity**
([KarchmerWigderson1993]; [Jukna2012]): over every field `F` and distinct vertices
`s ≠ t` of `Fin n`, `Cslib.BitString.Graph.stConnectivity s t` admits a `MonotoneSpanProgram` of
size `BitString.Graph.edgeCount n` (`= n.choose 2`). -/
theorem exists_monotoneSpanProgram_stConnectivity (F : Type*) [Field F] {n : ℕ}
    {s t : Fin n} (hst : s ≠ t) :
    ∃ P : MonotoneSpanProgram F (Fin (BitString.Graph.edgeCount n)),
      P.size = BitString.Graph.edgeCount n ∧
      ∀ x : BitString (BitString.Graph.edgeCount n),
        P.Accepts (Finset.univ.filter fun i => x i = true) ↔
          BitString.Graph.stConnectivity s t x = true := by
  let endpoints : Fin (BitString.Graph.edgeCount n) → Fin n × Fin n :=
    fun i => ((BitString.Graph.edgeEquiv n).symm i).val.out
  obtain ⟨P, hsz, hacc⟩ := exists_stcon_msp F s t hst endpoints
  refine ⟨P, by simpa using hsz, fun x => ?_⟩
  rw [hacc, BitString.Graph.stConnectivity_eq_true]
  let S : Finset (Fin (BitString.Graph.edgeCount n)) := Finset.univ.filter fun i => x i = true
  have hstep_iff (a b : Fin n) :
      (∃ e ∈ S, endpoints e = (a, b) ∨ endpoints e = (b, a)) ↔
        (BitString.Graph.graph x).Adj a b := by
    constructor
    · rintro ⟨e, he, hdir⟩
      have hxe : x e = true := (Finset.mem_filter.mp he).2
      have hmem_es : ((BitString.Graph.edgeEquiv n).symm e).val ∈ (BitString.Graph.graph
          x).edgeSet :=
        (BitString.Graph.mem_edgeSet_graph x _).mpr (by simpa using hxe)
      have hout : s((endpoints e).1,
          (endpoints e).2) = ((BitString.Graph.edgeEquiv n).symm e).val :=
        Quot.out_eq _
      rcases hdir with hdir | hdir
      · rw [hdir] at hout
        rwa [← SimpleGraph.mem_edgeSet, hout]
      · rw [hdir, Sym2.eq_swap] at hout
        rwa [← SimpleGraph.mem_edgeSet, hout]
    · intro hab
      have hne_ab : a ≠ b := hab.ne
      let ed : BitString.Graph.Edge n := BitString.Graph.edge hne_ab
      let i : Fin (BitString.Graph.edgeCount n) := BitString.Graph.edgeEquiv n ed
      have hxi : x i = true := (BitString.Graph.graph_adj hne_ab).mp hab
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
      have hout : s((endpoints i).1, (endpoints i).2) = s(a, b) := by
        dsimp only [endpoints, i, ed, BitString.Graph.edge]
        rw [Equiv.symm_apply_apply]
        exact Quot.out_eq s(a, b)
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, hi_mem, Or.inl (Prod.ext h1 h2)⟩
      · exact ⟨i, hi_mem, Or.inr (Prod.ext h1 h2)⟩
  have hreach_iff (u v : Fin n) :
      EdgeReachable endpoints S u v ↔ (BitString.Graph.graph x).Reachable u v := by
    constructor
    · intro hreach
      induction hreach with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail b c _ hstep ih =>
        exact ih.trans (SimpleGraph.Adj.reachable ((hstep_iff b c).mp hstep))
    · intro hreach
      obtain ⟨w⟩ := hreach
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons a b c hab _ ih =>
        exact Relation.ReflTransGen.head ((hstep_iff a b).mpr hab) ih
  exact hreach_iff s t

/-- **Super-polynomial separation between monotone span programs and monotone formulas on
`stConnectivity`**: over every field `F`, there exist `c > 0` and `N₀` such that for all
`N ≥ N₀` and all distinct vertices `s ≠ t` of `Fin N`, `BitString.Graph.stConnectivity s t` is
computed by a `MonotoneSpanProgram` of size `edgeCount N` (`= N.choose 2`), whereas every monotone
formula computing `BitString.Graph.stConnectivity s t` has at least `N ^ (c * Real.log N)` leaves
([KarchmerWigderson1990], [KarchmerWigderson1993]). -/
theorem exists_stConnectivity_msp_and_formula_lower_bound (F : Type*) [Field F] :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {s t : Fin N}, s ≠ t →
      (∃ P : MonotoneSpanProgram F (Fin (BitString.Graph.edgeCount N)),
        P.size = BitString.Graph.edgeCount N ∧
        ∀ x : BitString (BitString.Graph.edgeCount N),
          P.Accepts (Finset.univ.filter fun i => x i = true) ↔
            BitString.Graph.stConnectivity s t x = true) ∧
      ∀ φ : Formula Monotone.signature (BitString.Graph.edgeCount N),
        φ.Computes Monotone.interpretation (BitString.Graph.stConnectivity s t) →
        (N : ℝ) ^ (c * Real.log (N : ℝ)) ≤ (φ.leafSize : ℝ) := by
  refine ⟨1 / 4096, by norm_num, 2 ^ 102, fun N hN s t hst =>
    ⟨exists_monotoneSpanProgram_stConnectivity F hst, fun φ hφ => ?_⟩⟩
  have hleaf : 2 ^ (Nat.log 2 N ^ 2 / 2 ^ 9 - 9) ≤ φ.leafSize :=
    Monotone.two_pow_le_leafSize_of_computes_stConnectivity hst hφ
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.two_pow_pos 102) hN)
  have hk_ge : 102 ≤ Nat.log 2 N := by
    have h := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow one_lt_two] at h
  set k : ℕ := Nat.log 2 N
  have hN_lt : (N : ℝ) < (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (Nat.one_le_two_pow) hN))
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
      Real.log_le_log hNpos hN_lt.le
    rw [Real.log_pow] at h1
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : k + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    calc Real.log (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := h1
      _ ≤ (2 * (k : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hk1 hlog2_pos.le
  have hsq_nat : k ^ 2 ≤ 1024 * (k ^ 2 / 2 ^ 9 - 9) := by
    have hk2 : 10404 ≤ k ^ 2 := by nlinarith
    omega
  have hsq_real : (k : ℝ) ^ 2 ≤ 1024 * ((k ^ 2 / 2 ^ 9 - 9 : ℕ) : ℝ) := by
    exact_mod_cast hsq_nat
  have hexp_le : Real.log (N : ℝ) * ((1 / 4096 : ℝ) * Real.log (N : ℝ)) ≤
      ((k ^ 2 / 2 ^ 9 - 9 : ℕ) : ℝ) * Real.log 2 := by
    have hsq_log : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * Real.log 2 := by
      calc (Real.log (N : ℝ)) ^ 2 ≤ (2 * (k : ℝ) * Real.log 2) ^ 2 :=
            pow_le_pow_left₀ hlogN_nonneg hlogN_le 2
        _ = 4 * (k : ℝ) ^ 2 * (Real.log 2 * Real.log 2) := by ring
        _ ≤ 4 * (k : ℝ) ^ 2 * (1 * Real.log 2) := by
            gcongr
        _ = 4 * (k : ℝ) ^ 2 * Real.log 2 := by ring
    calc Real.log (N : ℝ) * ((1 / 4096 : ℝ) * Real.log (N : ℝ))
        = (1 / 4096 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ (1 / 4096 : ℝ) * (4 * (k : ℝ) ^ 2 * Real.log 2) := by gcongr
      _ = ((k : ℝ) ^ 2 / 1024) * Real.log 2 := by ring
      _ ≤ ((k ^ 2 / 2 ^ 9 - 9 : ℕ) : ℝ) * Real.log 2 := by
          gcongr
          linarith
  calc (N : ℝ) ^ ((1 / 4096 : ℝ) * Real.log (N : ℝ))
      = Real.exp (Real.log (N : ℝ) * ((1 / 4096 : ℝ) * Real.log (N : ℝ))) :=
        Real.rpow_def_of_pos hNpos _
    _ ≤ Real.exp (((k ^ 2 / 2 ^ 9 - 9 : ℕ) : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (k ^ 2 / 2 ^ 9 - 9) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ (φ.leafSize : ℝ) := by exact_mod_cast hleaf

end STConnectivity

/-! ### Section 4: Submodular complexity measure ceiling and `4 N` witness-rank upper bound -/

section RazborovBarrier

section SubmodularRank

private def maskMat {F U V : Type*} [Zero F] (A : Matrix U V F) (R : U → Prop) (C : V → Prop)
    [DecidablePred R] [DecidablePred C] : Matrix U V F :=
  Matrix.of fun u v => if R u ∧ C v then A u v else 0

private theorem maskMat_transpose {F U V : Type*} [Zero F] (A : Matrix U V F)
    (R : U → Prop) (C : V → Prop) [DecidablePred R] [DecidablePred C] :
    (maskMat A R C)ᵀ = maskMat Aᵀ C R := by
  ext v u
  simp [maskMat, and_comm]

variable {F U V : Type*} [Field F] [Finite V]

omit [Finite V] in
private theorem rank_maskMat_eq_finrank_span_cols (A : Matrix U V F)
    (R : U → Prop) (C : V → Prop) [DecidablePred R] [DecidablePred C] :
    (maskMat A R C).rank =
      Module.finrank F (Submodule.span F ((fun v => (maskMat A R C).col v) '' {v | C v})) := by
  rw [← Matrix.finrank_span_range_col]
  have hsub : Submodule.span F (Set.range (maskMat A R C).col) =
      Submodule.span F ((fun v => (maskMat A R C).col v) '' {v | C v}) := by
    refine le_antisymm ?_ (Submodule.span_mono (Set.image_subset_range _ _))
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    by_cases hv : C v
    · exact Submodule.subset_span ⟨v, hv, rfl⟩
    · have h0 : (maskMat A R C).col v = 0 := by
        ext u; simp [maskMat, Matrix.col, hv]
      rw [h0]
      exact Submodule.zero_mem _
  rw [hsub]

private theorem rank_maskMat_col_submod (A : Matrix U V F)
    (R : U → Prop) (C₁ C₂ : V → Prop)
    [DecidablePred R] [DecidablePred C₁] [DecidablePred C₂] :
    (maskMat A R fun v => C₁ v ∨ C₂ v).rank + (maskMat A R fun v => C₁ v ∧ C₂ v).rank ≤
      (maskMat A R C₁).rank + (maskMat A R C₂).rank := by
  classical
  let colR (v : V) : U → F := fun u => if R u then A u v else 0
  have hcol_eq (C : V → Prop) [DecidablePred C] (v : V) (hv : C v) :
      (maskMat A R C).col v = colR v := by
    ext u
    simp [maskMat, Matrix.col, colR, hv]
  have hspan (C : V → Prop) [DecidablePred C] :
      (maskMat A R C).rank = Module.finrank F (Submodule.span F (colR '' {v | C v})) := by
    rw [rank_maskMat_eq_finrank_span_cols]
    have himg : ((fun v => (maskMat A R C).col v) '' {v | C v}) = colR '' {v | C v} := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hcol_eq C v hv).symm⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hcol_eq C v hv⟩
    rw [himg]
  rw [hspan (fun v => C₁ v ∨ C₂ v), hspan (fun v => C₁ v ∧ C₂ v), hspan C₁, hspan C₂]
  let S₁ := Submodule.span F (colR '' {v | C₁ v})
  let S₂ := Submodule.span F (colR '' {v | C₂ v})
  have : Module.Finite F ↥S₁ := Module.Finite.span_of_finite F ((Set.toFinite _).image colR)
  have : Module.Finite F ↥S₂ := Module.Finite.span_of_finite F ((Set.toFinite _).image colR)
  have hsup : Submodule.span F (colR '' {v | C₁ v ∨ C₂ v}) = S₁ ⊔ S₂ := by
    rw [← Submodule.span_union, ← Set.image_union]
    rfl
  have hinf : Submodule.span F (colR '' {v | C₁ v ∧ C₂ v}) ≤ S₁ ⊓ S₂ := by
    rw [le_inf_iff]
    exact ⟨Submodule.span_mono (Set.image_mono fun _ h => h.1),
      Submodule.span_mono (Set.image_mono fun _ h => h.2)⟩
  rw [hsup]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have hle := Submodule.finrank_mono hinf
  change Module.finrank F ↥(S₁ ⊔ S₂) + Module.finrank F ↥(Submodule.span F _) ≤
    Module.finrank F ↥S₁ + Module.finrank F ↥S₂
  omega

private theorem rank_maskMat_row_submod [Finite U] (A : Matrix U V F)
    (R₁ R₂ : U → Prop) (C : V → Prop)
    [DecidablePred R₁] [DecidablePred R₂] [DecidablePred C] :
    (maskMat A (fun u => R₁ u ∨ R₂ u) C).rank + (maskMat A (fun u => R₁ u ∧ R₂ u) C).rank ≤
      (maskMat A R₁ C).rank + (maskMat A R₂ C).rank := by
  have : Fintype U := Fintype.ofFinite U
  rw [← Matrix.rank_transpose (maskMat A (fun u => R₁ u ∨ R₂ u) C),
    ← Matrix.rank_transpose (maskMat A (fun u => R₁ u ∧ R₂ u) C),
    ← Matrix.rank_transpose (maskMat A R₁ C),
    ← Matrix.rank_transpose (maskMat A R₂ C),
    maskMat_transpose, maskMat_transpose, maskMat_transpose, maskMat_transpose]
  exact rank_maskMat_col_submod Aᵀ C R₁ R₂

omit [Finite V] in
private theorem ker_maskMat_le_of_row_imp [Fintype V] (A : Matrix U V F)
    {R R' : U → Prop} {C : V → Prop}
    [DecidablePred R] [DecidablePred R'] [DecidablePred C]
    (hR : ∀ u, R' u → R u) :
    LinearMap.ker (maskMat A R C).mulVecLin ≤ LinearMap.ker (maskMat A R' C).mulVecLin := by
  intro w hw
  rw [LinearMap.mem_ker] at hw ⊢
  ext u
  by_cases hu : R' u
  · have hu' := congrArg (fun f => f u) hw
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, maskMat, hu, hR u hu] using hu'
  · simp [Matrix.mulVec, dotProduct, maskMat, hu]

private theorem finrank_map_add_finrank_inf_ker {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module F W₁] [FiniteDimensional F W₁]
    [AddCommGroup W₂] [Module F W₂]
    (f : W₁ →ₗ[F] W₂) (S : Submodule F W₁) :
    Module.finrank F (S.map f) + Module.finrank F (S ⊓ LinearMap.ker f : Submodule F W₁) =
      Module.finrank F S := by
  have hdom := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have hrange : LinearMap.range (f.domRestrict S) = S.map f := by
    ext y; simp [Submodule.mem_map]
  have hker : Module.finrank F (LinearMap.ker (f.domRestrict S)) =
      Module.finrank F (S ⊓ LinearMap.ker f : Submodule F W₁) :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rwa [hrange, hker] at hdom

/-- Frobenius corner rank inequality for masked submatrices:
if `R' ⊆ R` and `C' ⊆ C`, then `rk(R, C') + rk(R', C) ≤ rk(R, C) + rk(R', C')`. -/
private theorem rank_maskMat_frobenius (A : Matrix U V F)
    {R R' : U → Prop} {C C' : V → Prop}
    [DecidablePred R] [DecidablePred R'] [DecidablePred C] [DecidablePred C']
    (hR : ∀ u, R' u → R u) (hC : ∀ v, C' v → C v) :
    (maskMat A R C').rank + (maskMat A R' C).rank ≤
      (maskMat A R C).rank + (maskMat A R' C').rank := by
  have : Fintype V := Fintype.ofFinite V
  let L := (maskMat A R C).mulVecLin
  let L' := (maskMat A R' C).mulVecLin
  let M := (maskMat A R C').mulVecLin
  let M' := (maskMat A R' C').mulVecLin
  let V₀ : Submodule F (V → F) := LinearMap.ker L'
  let SC' : Submodule F (V → F) :=
    { carrier := {w | ∀ v, ¬ C' v → w v = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb v hv => by simp [ha v hv, hb v hv]
      smul_mem' := fun c _ ha v hv => by simp [ha v hv] }
  let V₁ : Submodule F (V → F) := SC' ⊓ LinearMap.ker M'
  have hcol_eq_on_SC' (R₀ : U → Prop) [DecidablePred R₀] (w : V → F) (hw : w ∈ SC') :
      (maskMat A R₀ C).mulVecLin w = (maskMat A R₀ C').mulVecLin w := by
    ext u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, maskMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : C' v
    · simp [hv, hC v hv]
    · simp [hv, hw v hv]
  have hV₁_le_V₀ : V₁ ≤ V₀ := by
    intro w ⟨hwS, hwM'⟩
    rw [LinearMap.mem_ker, hcol_eq_on_SC' R' w hwS]
    exact hwM'
  have hkerL_le_V₀ : LinearMap.ker L ≤ V₀ := ker_maskMat_le_of_row_imp A hR
  have hdom₀ := finrank_map_add_finrank_inf_ker L V₀
  rw [inf_eq_right.mpr hkerL_le_V₀] at hdom₀
  have hrnL := LinearMap.finrank_range_add_finrank_ker L
  have hrnL' := LinearMap.finrank_range_add_finrank_ker L'
  have hdom₁ := finrank_map_add_finrank_inf_ker L V₁
  have hinf₁ : V₁ ⊓ LinearMap.ker L = SC' ⊓ LinearMap.ker M := by
    ext w
    simp only [Submodule.mem_inf, V₁, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hwS, _⟩, hwL⟩
      exact ⟨hwS, by rw [← hcol_eq_on_SC' R w hwS]; exact hwL⟩
    · rintro ⟨hwS, hwM⟩
      have hwM' : w ∈ LinearMap.ker M' := ker_maskMat_le_of_row_imp A hR hwM
      exact ⟨⟨hwS, hwM'⟩, by rw [hcol_eq_on_SC' R w hwS]; exact hwM⟩
  rw [hinf₁] at hdom₁
  have hrange_SC' (R₀ : U → Prop) [DecidablePred R₀] :
      SC'.map (maskMat A R₀ C').mulVecLin = LinearMap.range (maskMat A R₀ C').mulVecLin := by
    ext y
    constructor
    · rintro ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨fun v => if C' v then w v else 0, fun v hv => by simp [hv], ?_⟩
      ext u
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, maskMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : C' v <;> simp [hv]
  have hrnM := finrank_map_add_finrank_inf_ker M SC'
  have hrnM' := finrank_map_add_finrank_inf_ker M' SC'
  rw [hrange_SC' R] at hrnM
  rw [hrange_SC' R'] at hrnM'
  have hmap_le : Module.finrank F (V₁.map L) ≤ Module.finrank F (V₀.map L) :=
    Submodule.finrank_mono (Submodule.map_mono hV₁_le_V₀)
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  dsimp only [L, L', M, M', V₀, V₁] at hdom₀ hdom₁ hrnL hrnL' hrnM hrnM' hmap_le
  omega

/-- **Submodularity of the witness-matrix rank measure** (after Razborov [Razborov1990];
[Jukna2012]): for any matrix `A : Matrix U V F` over a field `F`, the map
`g ↦ (witnessMatrix x y A g).rank` satisfies
`rk(A_{g ∨ h}) + rk(A_{g ∧ h}) ≤ rk(A_g) + rk(A_h)`. -/
theorem rank_witnessMatrix_submodular {Party : Type*} [Finite U]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F)
    (g h : Finset Party → Bool) :
    (witnessMatrix x y A fun s => g s || h s).rank +
        (witnessMatrix x y A fun s => g s && h s).rank ≤
      (witnessMatrix x y A g).rank + (witnessMatrix x y A h).rank := by
  let R₁ (u : U) : Prop := g (x u) = true
  let R₂ (u : U) : Prop := h (x u) = true
  let C₁ (v : V) : Prop := g (y v) = false
  let C₂ (v : V) : Prop := h (y v) = false
  have hw_g : witnessMatrix x y A g = maskMat A R₁ C₁ := rfl
  have hw_h : witnessMatrix x y A h = maskMat A R₂ C₂ := rfl
  have hw_or : witnessMatrix x y A (fun s => g s || h s) =
      maskMat A (fun u => R₁ u ∨ R₂ u) (fun v => C₁ v ∧ C₂ v) := by
    ext u v
    simp only [witnessMatrix, maskMat, Matrix.of_apply, R₁, R₂, C₁, C₂, Bool.or_eq_true,
      Bool.or_eq_false_iff]
  have hw_and : witnessMatrix x y A (fun s => g s && h s) =
      maskMat A (fun u => R₁ u ∧ R₂ u) (fun v => C₁ v ∨ C₂ v) := by
    ext u v
    simp only [witnessMatrix, maskMat, Matrix.of_apply, R₁, R₂, C₁, C₂, Bool.and_eq_true,
      Bool.and_eq_false_iff]
  rw [hw_g, hw_h, hw_or, hw_and]
  have h1 := rank_maskMat_row_submod A R₁ R₂ (fun v => C₁ v ∧ C₂ v)
  have h2 := rank_maskMat_col_submod A (fun u => R₁ u ∧ R₂ u) C₁ C₂
  have h3 := rank_maskMat_frobenius A (R := R₁) (R' := fun u => R₁ u ∧ R₂ u)
    (C := C₁) (C' := fun v => C₁ v ∧ C₂ v) (fun _ h => h.1) (fun _ h => h.1)
  have h4 := rank_maskMat_frobenius A (R := R₂) (R' := fun u => R₁ u ∧ R₂ u)
    (C := C₂) (C' := fun v => C₁ v ∧ C₂ v) (fun _ h => h.2) (fun _ h => h.2)
  omega

end SubmodularRank

section SubmodularBarrier

variable {Party : Type*} [DecidableEq Party]

private theorem submod_step_pair (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h)
    (g₀ g₁ : Finset Party → Bool) (i : Party) :
    let litPos : Finset Party → Bool := fun s => decide (i ∈ s)
    let litNeg : Finset Party → Bool := fun s => !decide (i ∈ s)
    let f : Finset Party → Bool := fun s => if i ∈ s then g₁ s else g₀ s
    let f' : Finset Party → Bool := fun s => if i ∈ s then g₀ s else g₁ s
    μ f + μ f' ≤ μ g₀ + μ g₁ + μ litPos + μ litNeg := by
  intro litPos litNeg f f'
  have hf_and : (fun s => (g₀ s || litPos s) && (g₁ s || litNeg s)) = f := by
    ext s; by_cases hi : i ∈ s <;> simp [litPos, litNeg, f, hi]
  have hf_or : (fun s => (g₀ s || litPos s) || (g₁ s || litNeg s)) = fun _ => true := by
    ext s; by_cases hi : i ∈ s <;> simp [litPos, litNeg, hi]
  have hf_le : μ f ≤ μ (fun s => g₀ s || litPos s) + μ (fun s => g₁ s || litNeg s) := by
    have h := hsub (fun s => g₀ s || litPos s) (fun s => g₁ s || litNeg s)
    rw [hf_or, hf_and, h1, zero_add] at h
    exact h
  have hf'_or : (fun s => (g₀ s && litPos s) || (g₁ s && litNeg s)) = f' := by
    ext s; by_cases hi : i ∈ s <;> simp [litPos, litNeg, f', hi]
  have hf'_and : (fun s => (g₀ s && litPos s) && (g₁ s && litNeg s)) = fun _ => false := by
    ext s; by_cases hi : i ∈ s <;> simp [litPos, litNeg, hi]
  have hf'_le : μ f' ≤ μ (fun s => g₀ s && litPos s) + μ (fun s => g₁ s && litNeg s) := by
    have h := hsub (fun s => g₀ s && litPos s) (fun s => g₁ s && litNeg s)
    rw [hf'_or, hf'_and, h0, add_zero] at h
    exact h
  have hsub₀ := hsub g₀ litPos
  have hsub₁ := hsub g₁ litNeg
  omega

/-- Shannon-expansion equivalence splitting a Boolean function on `insert i S` into its `i = false`
and `i = true` cofactors on `S`. -/
private def insertBoolFunEquiv {i : Party} {S : Finset Party} (hi : i ∉ S) :
    ((↥(insert i S) → Bool) → Bool) ≃ ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool) where
  toFun h :=
    (fun x => h fun j => if hji : j.val = i then false else x ⟨j.val, by
      rcases Finset.mem_insert.mp j.property with hjeq | hjS
      · exact absurd hjeq hji
      · exact hjS⟩,
     fun x => h fun j => if hji : j.val = i then true else x ⟨j.val, by
      rcases Finset.mem_insert.mp j.property with hjeq | hjS
      · exact absurd hjeq hji
      · exact hjS⟩)
  invFun p x :=
    if x ⟨i, Finset.mem_insert_self i S⟩ then
      p.2 fun j => x ⟨j.val, Finset.mem_insert_of_mem j.property⟩
    else
      p.1 fun j => x ⟨j.val, Finset.mem_insert_of_mem j.property⟩
  left_inv h := by
    ext x
    by_cases hxi : x ⟨i, Finset.mem_insert_self i S⟩ = true
    · simp only [hxi, ↓reduceIte]
      congr 1
      ext ⟨j, hj⟩
      by_cases hji : j = i
      · simp [hji, hxi]
      · simp [hji]
    · have hxf : x ⟨i, Finset.mem_insert_self i S⟩ = false := Bool.eq_false_iff.mpr hxi
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      congr 1
      ext ⟨j, hj⟩
      by_cases hji : j = i
      · simp [hji, hxf]
      · simp [hji]
  right_inv := fun ⟨h₀, h₁⟩ => by
    ext x
    · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      congr 1
      ext ⟨j, hj⟩
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [hne]
    · simp only [↓reduceDIte, ↓reduceIte]
      congr 1
      ext ⟨j, hj⟩
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [hne]

private theorem two_mul_sum_submodular_le (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h)
    (S : Finset Party) :
    2 * ∑ h : (↥S → Bool) → Bool, μ (fun a => h fun j => decide (j.val ∈ a)) ≤
      Fintype.card ((↥S → Bool) → Bool) *
        ∑ i ∈ S, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
  induction S using Finset.induction_on with
  | empty =>
    have hzero : ∑ h : (↥(∅ : Finset Party) → Bool) → Bool,
        μ (fun a => h fun j => decide (j.val ∈ a)) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      let z0 : ↥(∅ : Finset Party) → Bool :=
        fun j => False.elim (Finset.notMem_empty j.val j.property)
      have hconst : (fun a : Finset Party => h fun j : ↥(∅ : Finset Party) => decide (j.val ∈ a)) =
          fun _ => h z0 := by
        ext a
        exact congrArg h (funext fun ⟨j, hj⟩ => absurd hj (Finset.notMem_empty j))
      rw [hconst]
      cases h z0
      · exact h0
      · exact h1
    rw [hzero]
    simp
  | @insert i S hi ih =>
    let liftT (T : Finset Party) (h : (↥T → Bool) → Bool) (a : Finset Party) : Bool :=
      h fun j => decide (j.val ∈ a)
    let eqv := insertBoolFunEquiv hi
    have hcard_eq : Fintype.card ((↥(insert i S) → Bool) → Bool) =
        Fintype.card ((↥S → Bool) → Bool) * Fintype.card ((↥S → Bool) → Bool) := by
      rw [Fintype.card_congr eqv, Fintype.card_prod]
    let litSum := μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))
    have hpair_sum :
        2 * ∑ h : (↥(insert i S) → Bool) → Bool, μ (liftT (insert i S) h) =
          ∑ p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool),
            (μ (liftT (insert i S) (eqv.symm p)) +
              μ (liftT (insert i S) (eqv.symm (p.2, p.1)))) := by
      rw [two_mul, Finset.sum_add_distrib]
      have h1 :
          ∑ h : (↥(insert i S) → Bool) → Bool, μ (liftT (insert i S) h) =
            ∑ p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool),
              μ (liftT (insert i S) (eqv.symm p)) :=
        Fintype.sum_equiv eqv _ _ fun h => by rw [eqv.symm_apply_apply h]
      have h2 :
          ∑ p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool),
            μ (liftT (insert i S) (eqv.symm p)) =
            ∑ p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool),
              μ (liftT (insert i S) (eqv.symm (p.2, p.1))) :=
        Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
      rw [h1, ← h2]
    have hpoint (p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool)) :
        μ (liftT (insert i S) (eqv.symm p)) + μ (liftT (insert i S) (eqv.symm (p.2, p.1))) ≤
          μ (liftT S p.1) + μ (liftT S p.2) + litSum := by
      have hstep := submod_step_pair μ h0 h1 hsub (liftT S p.1) (liftT S p.2) i
      have hleft : liftT (insert i S) (eqv.symm p) =
          fun s => if i ∈ s then liftT S p.2 s else liftT S p.1 s := by
        ext s
        by_cases hmem : i ∈ s <;> simp [liftT, eqv, insertBoolFunEquiv, hmem]
      have hright : liftT (insert i S) (eqv.symm (p.2, p.1)) =
          fun s => if i ∈ s then liftT S p.1 s else liftT S p.2 s := by
        ext s
        by_cases hmem : i ∈ s <;> simp [liftT, eqv, insertBoolFunEquiv, hmem]
      rw [hleft, hright]
      simpa [litSum, add_assoc] using hstep
    have hsum_le :
        2 * ∑ h : (↥(insert i S) → Bool) → Bool, μ (liftT (insert i S) h) ≤
          Fintype.card ((↥S → Bool) → Bool) * (2 * ∑ h : (↥S → Bool) → Bool, μ (liftT S h)) +
            Fintype.card ((↥S → Bool) → Bool) * Fintype.card ((↥S → Bool) → Bool) * litSum := by
      have hle := hpair_sum.le.trans (Finset.sum_le_sum fun p _ => hpoint p)
      refine hle.trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        smul_eq_mul, Fintype.sum_prod_type]
      rw [← Finset.mul_sum]
      ring
    rw [hcard_eq, Finset.sum_insert hi]
    calc 2 * ∑ h : (↥(insert i S) → Bool) → Bool, μ (liftT (insert i S) h)
        ≤ Fintype.card ((↥S → Bool) → Bool) * (2 * ∑ h : (↥S → Bool) → Bool, μ (liftT S h)) +
            Fintype.card ((↥S → Bool) → Bool) * Fintype.card ((↥S → Bool) → Bool) * litSum :=
          hsum_le
      _ ≤ Fintype.card ((↥S → Bool) → Bool) *
            (Fintype.card ((↥S → Bool) → Bool) *
              ∑ j ∈ S, (μ (fun s => decide (j ∈ s)) + μ (fun s => !decide (j ∈ s)))) +
            Fintype.card ((↥S → Bool) → Bool) * Fintype.card ((↥S → Bool) → Bool) * litSum :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = Fintype.card ((↥S → Bool) → Bool) * Fintype.card ((↥S → Bool) → Bool) *
            (litSum + ∑ j ∈ S, (μ (fun s => decide (j ∈ s)) + μ (fun s => !decide (j ∈ s)))) := by
          ring

omit [DecidableEq Party] in
/-- Symmetrizing a submodular measure `ν g = μ g + μ (!g)` preserves submodularity and makes `ν`
subadditive under XOR. -/
private theorem symm_submodular_xor_le (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h) :
    let ν := fun g : Finset Party → Bool => μ g + μ (fun s => !g s)
    (∀ g h, ν (fun s => g s || h s) + ν (fun s => g s && h s) ≤ ν g + ν h) ∧
      (∀ g h, ν (fun s => xor (g s) (h s)) ≤ ν g + ν h) := by
  intro ν
  have hν1 : ν (fun _ => true) = 0 := by simp [ν, h0, h1]
  have hν_neg (g : Finset Party → Bool) : ν (fun s => !g s) = ν g := by
    simp only [ν, Bool.not_not, add_comm]
  have hν_sub (g h : Finset Party → Bool) :
      ν (fun s => g s || h s) + ν (fun s => g s && h s) ≤ ν g + ν h := by
    have hpos := hsub g h
    have hneg := hsub (fun s => !g s) (fun s => !h s)
    have hor : (fun s => !(g s || h s)) = fun s => !g s && !h s := funext fun s => Bool.not_or _ _
    have hand : (fun s => !(g s && h s)) = fun s => !g s || !h s := funext fun s => Bool.not_and _ _
    simp only [ν, hor, hand]
    omega
  refine ⟨hν_sub, fun g h => ?_⟩
  have hor : (fun s => (g s || h s) || (!g s || !h s)) = fun _ => true :=
    funext fun s => by cases g s <;> cases h s <;> decide
  have hand : (fun s => (g s || h s) && (!g s || !h s)) = fun s => xor (g s) (h s) :=
    funext fun s => by cases g s <;> cases h s <;> decide
  have hstep := hν_sub (fun s => g s || h s) (fun s => !g s || !h s)
  rw [hor, hand, hν1, zero_add] at hstep
  have hdm : (fun s => !g s || !h s) = fun s => !(g s && h s) :=
    funext fun s => (Bool.not_and (g s) (h s)).symm
  rw [hdm, hν_neg] at hstep
  exact hstep.trans (hν_sub g h)

/-- **Submodular complexity measure ceiling** (after Razborov [Razborov1992Submodular];
[Jukna2012]): an `ℕ`-valued variant without literal normalization showing that every
submodular measure `μ : (Finset Party → Bool) → ℕ` vanishing on constants satisfies
`μ f ≤ 2 * ∑ i, (μ (lit⁺ i) + μ (lit⁻ i))` for every Boolean function `f`. -/
theorem submodular_le_two_mul_sum_literals [Fintype Party] (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h)
    (f : Finset Party → Bool) :
    μ f ≤ 2 * ∑ i : Party,
      (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
  let ν (g : Finset Party → Bool) : ℕ := μ g + μ (fun s => !g s)
  have hν0 : ν (fun _ => false) = 0 := by simp [ν, h0, h1]
  have hν1 : ν (fun _ => true) = 0 := by simp [ν, h0, h1]
  obtain ⟨hν_sub, hν_xor⟩ := symm_submodular_xor_le μ h0 h1 hsub
  let Uset : Finset Party := Finset.univ
  let toUniv : (Finset Party → Bool) ≃ ((↥Uset → Bool) → Bool) :=
    { toFun := fun g x => g (Finset.univ.filter fun i => x ⟨i, Finset.mem_univ i⟩ = true)
      invFun := fun h a => h fun j => decide (j.val ∈ a)
      left_inv := fun g => funext fun a => congrArg g (by ext i; simp)
      right_inv := fun h => funext fun x => congrArg h (by ext ⟨i, _⟩; simp) }
  have havg := two_mul_sum_submodular_le ν hν0 hν1 hν_sub Uset
  have hsum_eq :
      ∑ h : (↥Uset → Bool) → Bool, ν (fun a => h fun j => decide (j.val ∈ a)) =
        ∑ g : Finset Party → Bool, ν g :=
    Fintype.sum_equiv toUniv.symm _ _ fun _ => rfl
  have hcard_eq :
      Fintype.card ((↥Uset → Bool) → Bool) = Fintype.card (Finset Party → Bool) :=
    Fintype.card_congr toUniv.symm
  rw [hsum_eq, hcard_eq] at havg
  have hlit_eq :
      (∑ i ∈ Uset, (ν (fun s => decide (i ∈ s)) + ν (fun s => !decide (i ∈ s)))) =
        2 * ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ν, Bool.not_not]
    ring
  rw [hlit_eq] at havg
  have hsum_ν : ∑ g : Finset Party → Bool, ν g ≤
      Fintype.card (Finset Party → Bool) *
        ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
    have h2 : 2 * ∑ g : Finset Party → Bool, ν g ≤
        2 * (Fintype.card (Finset Party → Bool) *
          ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s)))) := by
      simpa [mul_left_comm, mul_comm] using havg
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  have hf_sum :
      Fintype.card (Finset Party → Bool) * ν f ≤ 2 * ∑ g : Finset Party → Bool, ν g := by
    have hpoint (g : Finset Party → Bool) : ν f ≤ ν (fun s => xor (f s) (g s)) + ν g := by
      have hff : (fun s => xor (xor (f s) (g s)) (g s)) = f :=
        funext fun s => by cases f s <;> cases g s <;> decide
      simpa [hff] using hν_xor (fun s => xor (f s) (g s)) g
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun g _ => hpoint g
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib] at hsum
    have hxor_inv (g : Finset Party → Bool) :
        (fun s => xor (f s) (xor (f s) (g s))) = g :=
      funext fun s => by cases f s <;> cases g s <;> decide
    have hbij :
        (∑ g : Finset Party → Bool, ν (fun s => xor (f s) (g s))) =
          ∑ g : Finset Party → Bool, ν g :=
      Fintype.sum_equiv
        ({ toFun := fun g s => xor (f s) (g s)
           invFun := fun g s => xor (f s) (g s)
           left_inv := fun g => hxor_inv g
           right_inv := fun g => hxor_inv g } : (Finset Party → Bool) ≃ (Finset Party → Bool))
        _ _ fun _ => rfl
    rw [hbij, ← two_mul] at hsum
    exact hsum
  have hcard_pos : 0 < Fintype.card (Finset Party → Bool) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hνf : ν f ≤
      2 * ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
    refine Nat.le_of_mul_le_mul_left ?_ hcard_pos
    calc Fintype.card (Finset Party → Bool) * ν f
        ≤ 2 * ∑ g : Finset Party → Bool, ν g := hf_sum
      _ ≤ 2 * (Fintype.card (Finset Party → Bool) *
            ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s)))) :=
          Nat.mul_le_mul_left 2 hsum_ν
      _ = Fintype.card (Finset Party → Bool) *
            (2 * ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s)))) := by
          ring
  exact (Nat.le_add_right (μ f) _).trans hνf

/-- **Two-sided witness-matrix rank ceiling (sum form)** (after Razborov [Razborov1990],
[Razborov1992Submodular]; [Jukna2012]): for any disjoint families
`x : U → Finset Party` and `y : V → Finset Party` (`∀ u v, x u ≠ y v`), any field `F`, and any
matrix `A : Matrix U V F`,
`A.rank ≤ 2 * ∑ i, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank)`.

This proves the upper bound on the two-sided rank ratio; the matching lower-bound role for
non-monotone formulas and span programs is outside the scope of this module. -/
theorem rank_le_two_mul_sum_pos_add_neg_witnessSlice {F U V : Type*}
    [Field F] [Fintype Party] [Finite U] [Finite V]
    (x : U → Finset Party) (y : V → Finset Party)
    (hdisj : ∀ u v, x u ≠ y v) (A : Matrix U V F) :
    A.rank ≤ 2 * ∑ i : Party,
      ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank) := by
  classical
  let μ (g : Finset Party → Bool) : ℕ := (witnessMatrix x y A g).rank
  have h0 : μ (fun _ => false) = 0 := by
    have hz : witnessMatrix x y A (fun _ => false) = 0 := by ext u v; simp [witnessMatrix]
    simp [μ, hz]
  have h1 : μ (fun _ => true) = 0 := by
    have hz : witnessMatrix x y A (fun _ => true) = 0 := by ext u v; simp [witnessMatrix]
    simp [μ, hz]
  let f (s : Finset Party) : Bool := decide (∃ u : U, x u = s)
  have hwf : witnessMatrix x y A f = A := by
    ext u v
    have hfu : f (x u) = true := by simp [f]
    have hfv : f (y v) = false := by
      simp only [f, decide_eq_false_iff_not, not_exists]
      intro u'
      exact hdisj u' v
    simp [witnessMatrix, hfu, hfv]
  have hbound := submodular_le_two_mul_sum_literals μ h0 h1
    (rank_witnessMatrix_submodular x y A) f
  simpa [μ, hwf, posWitnessSlice, negWitnessSlice] using hbound

/-- **Two-sided witness-matrix rank ceiling (max form)** (after Razborov [Razborov1990],
[Razborov1992Submodular]; [Jukna2012]):
`A.rank ≤ 4 * Fintype.card Party * max_{i, b} rank`.

This proves the upper bound on the two-sided rank ratio; the matching lower-bound role for
non-monotone formulas and span programs is outside the scope of this module. -/
theorem rank_le_four_mul_card_mul_sup_witnessSlice {F U V : Type*}
    [Field F] [Fintype Party] [Finite U] [Finite V]
    (x : U → Finset Party) (y : V → Finset Party)
    (hdisj : ∀ u v, x u ≠ y v) (A : Matrix U V F) :
    A.rank ≤ 4 * Fintype.card Party *
      Finset.univ.sup (fun i : Party =>
        max (posWitnessSlice x y A i).rank (negWitnessSlice x y A i).rank) := by
  let M := Finset.univ.sup (fun i : Party =>
    max (posWitnessSlice x y A i).rank (negWitnessSlice x y A i).rank)
  have hsum :
      (∑ i : Party, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank)) ≤
        Fintype.card Party * (2 * M) := by
    calc (∑ i : Party, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank))
        ≤ ∑ _i : Party, (2 * M) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : max (posWitnessSlice x y A i).rank (negWitnessSlice x y A i).rank ≤ M :=
            Finset.le_sup (f := fun j =>
              max (posWitnessSlice x y A j).rank (negWitnessSlice x y A j).rank) (Finset.mem_univ i)
          have hp := (le_max_left _ _).trans hi
          have hn := (le_max_right _ _).trans hi
          omega
      _ = Fintype.card Party * (2 * M) := by simp
  calc A.rank
      ≤ 2 * ∑ i : Party, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank) :=
        rank_le_two_mul_sum_pos_add_neg_witnessSlice x y hdisj A
    _ ≤ 2 * (Fintype.card Party * (2 * M)) := Nat.mul_le_mul_left 2 hsum
    _ = 4 * Fintype.card Party * M := by ring

end SubmodularBarrier

end RazborovBarrier

end Cslib.Circuits.MonotoneSpanProgram
