/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
import CslibFrontier.Foundations.Combinatorics.Partition.RestrictedCount
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Unlabelled Combinatorial Classes and Ordinary Generating Functions

This module formalizes the symbolic method for unlabelled combinatorial classes and their
ordinary generating functions (OGFs) from Flajolet and Sedgewick, *Analytic Combinatorics*
[FlajoletSedgewick2009, Chapter I (locator not verified)].

An unlabelled combinatorial class (`CombClass`) is a size-graded family of finite types
`carrier : ℕ → Type`, with counting sequence `count n = Fintype.card (carrier n)` and formal
ordinary generating function `ogf R = ∑_{n ≥ 0} (count n : R) X^n : R⟦X⟧`.

We formalize the admissible constructions of Chapter I — neutral (`epsilon`), atomic (`atom`),
disjoint union (`sum`), Cartesian product (`prod`), finite powers (`pow`), sequences (`seq`,
`seqPos`), pointing (`point`), multisets (`mset`), powersets (`pset`), and substitution (`subst`) —
together with their OGF transfer theorems, and apply them to classical combinatorial families:
binary words, integer compositions, binary (Catalan) trees, integer partitions, and partitions
into distinct parts.

## Main definitions

* `Cslib.Combinatorics.Analytic.CombClass`: an unlabelled size-graded finite combinatorial class.
* `Cslib.Combinatorics.Analytic.CombClass.count`: the counting sequence `a_n = |A_n|`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf`: the ordinary generating function `A(X) ∈ R⟦X⟧`.
* `Cslib.Combinatorics.Analytic.CombClass.Equiv`: size-preserving bijection between classes.
* `Cslib.Combinatorics.Analytic.CombClass.sum`: disjoint union `A + B`.
* `Cslib.Combinatorics.Analytic.CombClass.prod`: Cartesian product `A × B`.
* `Cslib.Combinatorics.Analytic.CombClass.seq`: sequence construction `SEQ(A)` for `A.count 0 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.point`: pointing `Θ A`.
* `Cslib.Combinatorics.Analytic.CombClass.mset`: multiset construction `MSET(A)` for
  `A.count 0 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.pset`: powerset construction `PSET(A)`.
* `Cslib.Combinatorics.Analytic.CombClass.subst`: substitution `A ∘ B` for `B.count 0 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.binaryWords`: binary strings `SEQ(Z + Z)`.
* `Cslib.Combinatorics.Analytic.CombClass.compositions`: integer compositions `SEQ(SEQ₊(Z))`.
* `Cslib.Combinatorics.Analytic.CombClass.binaryTrees`: plane binary trees graded by internal nodes.
* `Cslib.Combinatorics.Analytic.CombClass.intPartitions`: integer partitions `MSET(SEQ₊(Z))`.
* `Cslib.Combinatorics.Analytic.CombClass.distinctPartitions`: distinct partitions `PSET(SEQ₊(Z))`.

## Main results

* `Cslib.Combinatorics.Analytic.CombClass.ogf_sum`: OGF transfer for disjoint union.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_prod`: OGF transfer for Cartesian product.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_seq_mul`: `(1 - A(X)) * SEQ(A)(X) = 1`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_seq_inv`: `SEQ(A)(X) = (1 - A(X))⁻¹` over a field.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_point`: `Θ A(X) = X * A'(X)`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_subst`: `(A ∘ B)(X) = A(B(X))`.
* `Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_mset`: Euler product for `MSET(A)`.
* `Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_pset`: Euler product for `PSET(A)`.
* `Cslib.Combinatorics.Analytic.CombClass.count_binaryWords`: `binaryWords.count n = 2 ^ n`.
* `Cslib.Combinatorics.Analytic.CombClass.count_compositions_succ`:
  `compositions.count (n + 1) = 2 ^ n`.
* `Cslib.Combinatorics.Analytic.CombClass.binaryTreesEquiv`: symbolic isomorphism
  `T ≃ ε + Z × T × T`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_binaryTrees_quadratic`:
  `X * T(X) ^ 2 - T(X) + 1 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.count_binaryTrees`: `binaryTrees.count n = catalan n`.
* `Cslib.Combinatorics.Analytic.CombClass.count_intPartitions`:
  `intPartitions.count n = Fintype.card (Nat.Partition n)`.
* `Cslib.Combinatorics.Analytic.CombClass.count_distinctPartitions`:
  `distinctPartitions.count n = (Nat.Partition.distincts n).card`.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*][FlajoletSedgewick2009], Chapter I
  (locator not verified).
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Cslib.Combinatorics.Analytic

/-- An unlabelled combinatorial class [FlajoletSedgewick2009, Chapter I (locator not verified)]:
a family of finite types indexed by nonnegative integer size `n : ℕ`. -/
structure CombClass where
  /-- Objects of size `n`. -/
  carrier : ℕ → Type
  /-- Finiteness of objects of each size `n`. -/
  instFintype : ∀ n, Fintype (carrier n)

namespace CombClass

instance (C : CombClass) (n : ℕ) : Fintype (C.carrier n) := C.instFintype n

/-- The counting sequence `a_n = |A_n|` of an unlabelled combinatorial class. -/
@[expose] def count (C : CombClass) (n : ℕ) : ℕ :=
  Fintype.card (C.carrier n)

/-- The ordinary generating function (OGF) `∑_{n ≥ 0} a_n X^n` of a combinatorial class over a
semiring `R` [FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[expose] noncomputable def ogf (C : CombClass) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n => (C.count n : R)

/-- The `n`-th coefficient of `C.ogf R` is `(C.count n : R)`. -/
@[simp, scoped grind =]
theorem coeff_ogf (C : CombClass) (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (C.ogf R) = (C.count n : R) :=
  coeff_mk n _

/-- The constant coefficient of `C.ogf R` is `(C.count 0 : R)`. -/
@[simp, scoped grind =]
theorem constantCoeff_ogf (C : CombClass) (R : Type*) [Semiring R] :
    constantCoeff (C.ogf R) = (C.count 0 : R) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ogf]

/-- Mapping coefficients along a ring homomorphism preserves the OGF. -/
theorem ogf_map (C : CombClass) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    map f (C.ogf R) = C.ogf S := by
  ext n
  simp only [coeff_map, coeff_ogf, map_natCast]

/-- Over a characteristic-zero semiring, two classes have the same OGF iff they have the same
counting sequence. -/
theorem ogf_eq_iff_count_eq {A B : CombClass} (R : Type*) [Semiring R] [CharZero R] :
    A.ogf R = B.ogf R ↔ ∀ n, A.count n = B.count n := by
  simp only [PowerSeries.ext_iff, coeff_ogf, Nat.cast_inj]

/-- Size-preserving bijection (combinatorial isomorphism) between two combinatorial classes
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
structure Equiv (A B : CombClass) where
  /-- Size-wise bijection between objects of size `n`. -/
  equiv : ∀ n, A.carrier n ≃ B.carrier n

/-- Reflexivity of combinatorial isomorphism. -/
def Equiv.refl (A : CombClass) : A.Equiv A := ⟨fun n => _root_.Equiv.refl (A.carrier n)⟩

/-- Symmetry of combinatorial isomorphism. -/
def Equiv.symm {A B : CombClass} (e : A.Equiv B) : B.Equiv A := ⟨fun n => (e.equiv n).symm⟩

/-- Transitivity of combinatorial isomorphism. -/
def Equiv.trans {A B C : CombClass} (e₁ : A.Equiv B) (e₂ : B.Equiv C) : A.Equiv C :=
  ⟨fun n => (e₁.equiv n).trans (e₂.equiv n)⟩

/-- Combinatorially isomorphic classes have the same counting sequence. -/
theorem Equiv.count_eq {A B : CombClass} (e : A.Equiv B) (n : ℕ) : A.count n = B.count n :=
  Fintype.card_congr (e.equiv n)

/-- Combinatorially isomorphic classes have the same ordinary generating function. -/
theorem Equiv.ogf_eq {A B : CombClass} (e : A.Equiv B) (R : Type*) [Semiring R] :
    A.ogf R = B.ogf R := by
  ext n
  simp only [coeff_ogf, e.count_eq]

/-! ### Empty, neutral, and atomic classes -/

/-- The empty combinatorial class `∅` with no objects of any size. -/
def empty : CombClass := ⟨fun _ => Empty, fun _ => inferInstance⟩

/-- The empty class has count `0` at every size. -/
@[simp, scoped grind =]
theorem count_empty (n : ℕ) : empty.count n = 0 := Fintype.card_empty

/-- The OGF of the empty class is `0`. -/
@[simp, scoped grind =]
theorem ogf_empty (R : Type*) [Semiring R] : empty.ogf R = 0 := by
  ext n
  simp only [coeff_ogf, count_empty, Nat.cast_zero, map_zero]

/-- The neutral combinatorial class `ℰ` with a single object of size `0`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def epsilon : CombClass where
  carrier | 0 => Unit | _ + 1 => Empty
  instFintype | 0 => inferInstance | _ + 1 => inferInstance

/-- The neutral class has count `1` at size `0` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem count_epsilon (n : ℕ) : epsilon.count n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => dsimp only [count, epsilon]; exact Fintype.card_unique
  | succ _ => dsimp only [count, epsilon]; exact Fintype.card_empty

/-- The OGF of the neutral class is `1`. -/
@[simp, scoped grind =]
theorem ogf_epsilon (R : Type*) [Semiring R] : epsilon.ogf R = 1 := by
  ext n
  simp only [coeff_ogf, count_epsilon, coeff_one]
  split_ifs <;> simp

/-- The atomic combinatorial class `𝒵` with a single object of size `1`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def atom : CombClass where
  carrier | 0 => Empty | 1 => Unit | _ + 2 => Empty
  instFintype | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance

/-- The atomic class has count `1` at size `1` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem count_atom (n : ℕ) : atom.count n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | _
  · dsimp only [count, atom]; exact Fintype.card_empty
  · dsimp only [count, atom]; exact Fintype.card_unique
  · dsimp only [count, atom]; exact Fintype.card_empty

/-- The OGF of the atomic class is `X`. -/
@[simp, scoped grind =]
theorem ogf_atom (R : Type*) [Semiring R] : atom.ogf R = X := by
  ext n
  simp only [coeff_ogf, count_atom, coeff_X]
  split_ifs <;> simp

/-! ### Disjoint union, Cartesian product, and finite powers -/

/-- Disjoint union `A + B` of two combinatorial classes
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def sum (A B : CombClass) : CombClass :=
  ⟨fun n => A.carrier n ⊕ B.carrier n, fun _ => inferInstance⟩

/-- Counting sequence of a disjoint union. -/
@[simp, scoped grind =]
theorem count_sum (A B : CombClass) (n : ℕ) : (A.sum B).count n = A.count n + B.count n :=
  Fintype.card_sum

/-- OGF transfer theorem for disjoint union: `(A + B)(X) = A(X) + B(X)`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem ogf_sum (A B : CombClass) (R : Type*) [Semiring R] :
    (A.sum B).ogf R = A.ogf R + B.ogf R := by
  ext n
  simp only [coeff_ogf, count_sum, Nat.cast_add, map_add]

/-- Cartesian product `A × B` of two combinatorial classes, with additive size
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def prod (A B : CombClass) : CombClass :=
  ⟨fun n => Σ k : Fin (n + 1), A.carrier k.val × B.carrier (n - k.val), fun _ => inferInstance⟩

/-- Counting sequence of a Cartesian product (Cauchy convolution). -/
theorem count_prod (A B : CombClass) (n : ℕ) :
    (A.prod B).count n = ∑ p ∈ antidiagonal n, A.count p.1 * B.count p.2 := by
  rw [count, prod, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  change ∑ k : Fin (n + 1), A.count k.val * B.count (n - k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => A.count k * B.count (n - k)),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- OGF transfer theorem for Cartesian product: `(A × B)(X) = A(X) * B(X)`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem ogf_prod (A B : CombClass) (R : Type*) [Semiring R] :
    (A.prod B).ogf R = A.ogf R * B.ogf R := by
  ext n
  simp only [coeff_ogf, count_prod, coeff_mul, Nat.cast_sum, Nat.cast_mul]

/-- The `k`-fold Cartesian power `A^k` of a combinatorial class. -/
def pow (A : CombClass) : ℕ → CombClass
  | 0 => epsilon
  | k + 1 => A.prod (A.pow k)

/-- The `0`-th Cartesian power is the neutral class. -/
@[simp, scoped grind =]
theorem count_pow_zero (A : CombClass) (n : ℕ) :
    (A.pow 0).count n = if n = 0 then 1 else 0 := count_epsilon n

/-- OGF transfer theorem for Cartesian powers: `(A^k)(X) = A(X)^k`. -/
@[simp, scoped grind =]
theorem ogf_pow (A : CombClass) (k : ℕ) (R : Type*) [Semiring R] :
    (A.pow k).ogf R = A.ogf R ^ k := by
  induction k with
  | zero => simp only [pow, ogf_epsilon, pow_zero]
  | succ k ih => simp only [pow, ogf_prod, ih, pow_succ']

/-- If `A` has no size-`0` objects, then `A^k` has no objects of size `< k`. -/
theorem count_pow_eq_zero_of_lt {A : CombClass} (h0 : A.count 0 = 0) {k n : ℕ} (h : n < k) :
    (A.pow k).count n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow, count_prod]
    refine sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, h0, zero_mul]
    · rw [ih (by omega), mul_zero]

/-! ### Sequence construction -/

private theorem size_pos_of_count_zero {A : CombClass} (h0 : A.count 0 = 0)
    {m : ℕ} (a : A.carrier m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ((Fintype.card_eq_zero_iff.mp h0).false a).elim
  · exact hm

private theorem length_le_sum_sizes {A : CombClass} (h0 : A.count 0 = 0)
    (l : List (Σ m, A.carrier m)) : l.length ≤ (l.map Sigma.fst).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x.1 := size_pos_of_count_zero h0 x.2
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private noncomputable def powToList (A : CombClass) :
    ∀ {k n : ℕ}, (A.pow k).carrier n →
      { l : List (Σ m, A.carrier m) // l.length = k ∧ (l.map Sigma.fst).sum = n }
  | 0, 0, _ => ⟨[], rfl, rfl⟩
  | 0, _ + 1, x => Empty.elim x
  | k + 1, n, ⟨i, a, rest⟩ =>
    let r := powToList A rest
    ⟨⟨i.val, a⟩ :: r.val, by simp [r.property.1], by
      simp only [List.map_cons, List.sum_cons, r.property.2]
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)⟩

private noncomputable def listToPow (A : CombClass) :
    ∀ (l : List (Σ m, A.carrier m)) {n : ℕ}, (l.map Sigma.fst).sum = n →
      (A.pow l.length).carrier n
  | [], 0, _ => ()
  | [], _ + 1, h => absurd h (by simp)
  | ⟨m, a⟩ :: xs, n, h =>
    have hm : m ≤ n := by simp only [List.map_cons, List.sum_cons] at h; omega
    have hxs : (xs.map Sigma.fst).sum = n - m := by
      simp only [List.map_cons, List.sum_cons] at h
      omega
    ⟨⟨m, Nat.lt_succ_of_le hm⟩, a, listToPow A xs hxs⟩

private theorem powToList_listToPow (A : CombClass) :
    ∀ (l : List (Σ m, A.carrier m)) {n : ℕ} (h : (l.map Sigma.fst).sum = n),
      (powToList A (listToPow A l h)).val = l
  | [], 0, _ => rfl
  | [], _ + 1, h => absurd h (by simp)
  | ⟨m, a⟩ :: xs, _, h => by
    dsimp only [listToPow, powToList]
    exact congrArg (⟨m, a⟩ :: ·) (powToList_listToPow A xs _)

private theorem listToPow_powToList (A : CombClass) :
    ∀ {k n : ℕ} (x : (A.pow k).carrier n),
      (⟨k, x⟩ : Σ k, (A.pow k).carrier n) =
        ⟨(powToList A x).val.length, listToPow A (powToList A x).val (powToList A x).property.2⟩
  | 0, 0, () => rfl
  | 0, _ + 1, x => Empty.elim x
  | k + 1, n, ⟨i, a, rest⟩ => by
    have ih := listToPow_powToList A rest
    rcases hr : powToList A rest with ⟨xs, hlen, hsum⟩
    rw [hr] at ih
    subst hlen
    have hrest : rest = listToPow A xs hsum := eq_of_heq (Sigma.mk.inj ih).2
    subst hrest
    have hpt := powToList_listToPow A xs hsum
    have hcongr : ∀ (l₁ l₂ : List (Σ m, A.carrier m))
        (h₁ : (l₁.map Sigma.fst).sum = n - i.val) (h₂ : (l₂.map Sigma.fst).sum = n - i.val),
        l₁ = l₂ →
        (⟨l₁.length + 1, ⟨i, a, listToPow A l₁ h₁⟩⟩ : Σ k, (A.pow k).carrier n) =
          ⟨l₂.length + 1, ⟨i, a, listToPow A l₂ h₂⟩⟩ := by
      rintro _ _ _ _ rfl
      rfl
    exact hcongr xs _ hsum (powToList A (listToPow A xs hsum)).property.2 hpt.symm

private noncomputable def seqEquivPow (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (Σ k : Fin (n + 1), (A.pow k.val).carrier n) ≃
      { l : List (Σ m, A.carrier m) // (l.map Sigma.fst).sum = n } where
  toFun := fun ⟨_, x⟩ => ⟨(powToList A x).val, (powToList A x).property.2⟩
  invFun := fun ⟨l, hl⟩ =>
    ⟨⟨l.length, Nat.lt_succ_of_le (hl ▸ length_le_sum_sizes h0 l)⟩, listToPow A l hl⟩
  left_inv := fun ⟨⟨_, _⟩, x⟩ =>
    Sigma.ext (Fin.ext (powToList A x).property.1) (Sigma.mk.inj (listToPow_powToList A x)).2.symm
  right_inv := fun ⟨l, hl⟩ => Subtype.ext (powToList_listToPow A l hl)

/-- The sequence combinatorial class `SEQ(A)` of finite lists of objects in `A` with additive size,
requiring `A.count 0 = 0` so that every size fiber is finite
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def seq (A : CombClass) (h0 : A.count 0 = 0) : CombClass where
  carrier n := { l : List (Σ m, A.carrier m) // (l.map Sigma.fst).sum = n }
  instFintype n := Fintype.ofEquiv _ (seqEquivPow A h0 n)

/-- Counting sequence of `SEQ(A)` as a finite sum over sequence lengths `k ≤ n`. -/
theorem count_seq (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.seq h0).count n = ∑ k ∈ range (n + 1), (A.pow k).count n := by
  have hc := (@Fintype.card_congr _ _ _ ((A.seq h0).instFintype n) (seqEquivPow A h0 n)).symm
  rw [count, hc, Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun k => (A.pow k).count n) (n + 1)

/-- There is a unique empty sequence of size `0`. -/
@[simp, scoped grind =]
theorem count_seq_zero (A : CombClass) (h0 : A.count 0 = 0) : (A.seq h0).count 0 = 1 := by
  simp [count_seq]

/-- Recurrence for the counting sequence of `SEQ(A)` at positive sizes:
`s_{n+1} = ∑_{i+j = n+1} a_i s_j`. -/
theorem count_seq_succ (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.seq h0).count (n + 1) =
      ∑ p ∈ antidiagonal (n + 1), A.count p.1 * (A.seq h0).count p.2 := by
  rw [count_seq, sum_range_succ', count_pow_zero, ite_eq_right (Nat.succ_ne_zero n), add_zero]
  simp_rw [pow, count_prod]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum]
  have hsum : p.1 + p.2 = n + 1 := mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · simp [h1, h0]
  · congr 1
    rw [count_seq]
    refine (sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm
    exact count_pow_eq_zero_of_lt h0 (by simpa [mem_range] using hk)

/-- Semiring OGF equation for sequences: `SEQ(A)(X) = 1 + A(X) * SEQ(A)(X)`. -/
theorem ogf_seq_eq (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Semiring R] :
    (A.seq h0).ogf R = 1 + A.ogf R * (A.seq h0).ogf R := by
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    simp only [coeff_ogf, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      zero_add, coeff_mul, count_seq_succ, Nat.cast_sum, Nat.cast_mul]

/-- OGF transfer theorem for sequences over a ring: `(1 - A(X)) * SEQ(A)(X) = 1`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem ogf_seq_mul (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Ring R] :
    (1 - A.ogf R) * (A.seq h0).ogf R = 1 := by
  rw [sub_mul, one_mul]
  exact sub_eq_of_eq_add (ogf_seq_eq A h0 R)

/-- OGF transfer theorem for sequences over a field: `SEQ(A)(X) = (1 - A(X))⁻¹`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem ogf_seq_inv (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K] :
    (A.seq h0).ogf K = (1 - A.ogf K)⁻¹ := by
  have hc : constantCoeff (1 - A.ogf K) ≠ 0 := by simp [h0]
  refine (eq_inv_iff_mul_eq_one hc).mpr ?_
  rw [mul_comm]
  exact ogf_seq_mul A h0 K

/-- Non-empty sequences `SEQ₊(A) = A × SEQ(A)` for a class with `A.count 0 = 0`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def seqPos (A : CombClass) (h0 : A.count 0 = 0) : CombClass :=
  A.prod (A.seq h0)

/-- Non-empty sequences have no objects of size `0`. -/
@[simp, scoped grind =]
theorem count_seqPos_zero (A : CombClass) (h0 : A.count 0 = 0) : (A.seqPos h0).count 0 = 0 := by
  simp [seqPos, count_prod, h0]

/-- OGF of non-empty sequences: `SEQ₊(A)(X) = A(X) * SEQ(A)(X)`. -/
@[simp, scoped grind =]
theorem ogf_seqPos (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Semiring R] :
    (A.seqPos h0).ogf R = A.ogf R * (A.seq h0).ogf R :=
  ogf_prod A (A.seq h0) R

/-- Ring OGF relation for non-empty sequences: `(1 - A(X)) * SEQ₊(A)(X) = A(X)`. -/
theorem ogf_seqPos_mul (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [CommRing R] :
    (1 - A.ogf R) * (A.seqPos h0).ogf R = A.ogf R := by
  rw [ogf_seqPos, mul_left_comm, ogf_seq_mul, mul_one]

/-! ### Pointing -/

/-- The pointing construction `Θ A`, distinguishing one of the `n` atoms of a size-`n` object
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def point (A : CombClass) : CombClass :=
  ⟨fun n => Fin n × A.carrier n, fun _ => inferInstance⟩

/-- Pointing multiplies the `n`-th count by `n`. -/
@[simp, scoped grind =]
theorem count_point (A : CombClass) (n : ℕ) : A.point.count n = n * A.count n := by
  rw [count, point]
  exact (Fintype.card_prod _ _).trans (by simp [count])

/-- OGF transfer theorem for pointing: `(Θ A)(X) = X * A'(X)`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem ogf_point (A : CombClass) (R : Type*) [CommSemiring R] :
    A.point.ogf R = X * derivative (A.ogf R) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_ogf, count_point, coeff_succ_X_mul, coeff_derivative,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]

/-! ### Substitution -/

private def substEquivFin (A B : CombClass) (h0 : B.count 0 = 0) (n : ℕ) :
    (Σ k : Fin (n + 1), A.carrier k.val × (B.pow k.val).carrier n) ≃
      (Σ k : ℕ, A.carrier k × (B.pow k).carrier n) where
  toFun := fun ⟨k, a, bs⟩ => ⟨k.val, a, bs⟩
  invFun := fun ⟨k, a, bs⟩ =>
    have hk : k ≤ n := by
      by_contra hlt
      exact (Fintype.card_eq_zero_iff.mp (count_pow_eq_zero_of_lt h0 (Nat.lt_of_not_ge hlt))).false
        bs
    ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, bs⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Combinatorial substitution `A ∘ B`, replacing each of the `k` atoms of an `A`-object by a
`B`-object when `B.count 0 = 0` [FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def subst (A B : CombClass) (h0 : B.count 0 = 0) : CombClass where
  carrier n := Σ k : ℕ, A.carrier k × (B.pow k).carrier n
  instFintype n := Fintype.ofEquiv _ (substEquivFin A B h0 n)

/-- Counting sequence of combinatorial substitution. -/
theorem count_subst (A B : CombClass) (h0 : B.count 0 = 0) (n : ℕ) :
    (A.subst B h0).count n = ∑ k ∈ range (n + 1), A.count k * (B.pow k).count n := by
  have hc :=
    (@Fintype.card_congr _ _ _ ((A.subst B h0).instFintype n) (substEquivFin A B h0 n)).symm
  rw [count, hc, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  exact Fin.sum_univ_eq_sum_range (fun k => A.count k * (B.pow k).count n) (n + 1)

/-- OGF transfer theorem for substitution: `(A ∘ B)(X) = A(B(X))`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem ogf_subst (A B : CombClass) (h0 : B.count 0 = 0) (R : Type*) [CommRing R] :
    (A.subst B h0).ogf R = (A.ogf R).subst (B.ogf R) := by
  have hb : HasSubst (B.ogf R) := HasSubst.of_constantCoeff_zero' (by simp [h0])
  ext n
  rw [coeff_ogf, count_subst, coeff_subst' hb, Nat.cast_sum,
    finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [← ogf_pow, coeff_ogf, coeff_ogf, smul_eq_mul, Nat.cast_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [coe_range, Set.mem_Iio]
    by_contra hge
    apply hk
    rw [← ogf_pow, coeff_ogf, coeff_ogf, count_pow_eq_zero_of_lt h0 (by omega),
      Nat.cast_zero, smul_zero]

/-! ### Multiset and powerset constructions (Euler products) -/

private abbrev ShiftIdx (A : CombClass) (s : Finset ℕ) := Σ i : s, A.carrier (i.val + 1)

private def shiftEmb (A : CombClass) (s : Finset ℕ) :
    ShiftIdx A s ↪ (Σ k : ℕ, A.carrier k) where
  toFun := fun ⟨i, a⟩ => ⟨i.val + 1, a⟩
  inj' := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
    have hij : i = j := by have := congrArg Sigma.fst h; dsimp at this; omega
    subst hij
    cases h
    rfl

private theorem support_subset_shiftEmb {A : CombClass} (h0 : A.count 0 = 0) {n : ℕ}
    {s : Finset ℕ} (hs : range n ⊆ s) {f : (Σ k, A.carrier k) →₀ ℕ}
    (hf : f.sum (fun x c => c * x.1) = n) :
    f.support ⊆ univ.map (shiftEmb A s) := by
  intro y hy
  have hpos : 0 < f y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
  have hy1 : 0 < y.1 := size_pos_of_count_zero h0 y.2
  have hle : y.1 ≤ n := by
    have h1 := single_le_sum (f := fun x => f x * x.1) (fun _ _ => Nat.zero_le _) hy
    rw [Finsupp.sum] at hf
    nlinarith
  obtain ⟨k, a⟩ := y
  rcases k with _ | k
  · dsimp only at hy1
    omega
  · exact mem_map.mpr ⟨⟨⟨k, hs (mem_range.mpr (by dsimp at hle; omega))⟩, a⟩, mem_univ _, rfl⟩

private abbrev msetFilter (A : CombClass) (s : Finset ℕ) (n : ℕ) [DecidableEq (ShiftIdx A s)] :=
  (univ.finsuppAntidiag n).filter fun l : ShiftIdx A s →₀ ℕ => ∀ x, (x.1.val + 1) ∣ l x

private theorem msetToAntidiag_mem {A : CombClass} (h0 : A.count 0 = 0) {n : ℕ} {s : Finset ℕ}
    (hs : range n ⊆ s) [DecidableEq (ShiftIdx A s)]
    {f : (Σ k, A.carrier k) →₀ ℕ} (hf : f.sum (fun x c => c * x.1) = n) :
    (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
      f (shiftEmb A s x) * (x.1.val + 1)) ∈ msetFilter A s n := by
  rw [mem_filter, mem_finsuppAntidiag]
  refine ⟨⟨?_, subset_univ _⟩, fun x => by simp [dvd_mul_left]⟩
  have hsub := support_subset_shiftEmb h0 hs hf
  rw [← hf, Finsupp.sum]
  calc ∑ x : ShiftIdx A s, f (shiftEmb A s x) * (x.1.val + 1)
      = ∑ y ∈ univ.map (shiftEmb A s), f y * y.1 := by rw [sum_map]; rfl
    _ = ∑ y ∈ f.support, f y * y.1 :=
        (sum_subset hsub fun y _ hy => by simp [Finsupp.notMem_support_iff.mp hy]).symm

private theorem antidiagToMset_sum {A : CombClass} {n : ℕ} {s : Finset ℕ}
    [DecidableEq (ShiftIdx A s)] {l : ShiftIdx A s →₀ ℕ} (hl : l ∈ msetFilter A s n) :
    ((Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
        l x / (x.1.val + 1)).mapDomain (shiftEmb A s)).sum (fun x c => c * x.1) = n := by
  rw [mem_filter, mem_finsuppAntidiag] at hl
  rw [Finsupp.sum_mapDomain_index_inj (shiftEmb A s).injective,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  have hterm : ∀ x : ShiftIdx A s,
      (Finsupp.equivFunOnFinite.symm fun x => l x / (x.1.val + 1)) x * (shiftEmb A s x).1 =
        l x := fun x => by
    change l x / (x.1.val + 1) * (x.1.val + 1) = l x
    exact Nat.div_mul_cancel (hl.2 x)
  simpa only [hterm] using hl.1.1

private theorem msetEquivAntidiag_left_inv {A : CombClass} (h0 : A.count 0 = 0) {n : ℕ}
    {s : Finset ℕ} (hs : range n ⊆ s) {f : (Σ k, A.carrier k) →₀ ℕ}
    (hf : f.sum (fun x c => c * x.1) = n) :
    (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
      (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
        f (shiftEmb A s x) * (x.1.val + 1)) x / (x.1.val + 1)).mapDomain (shiftEmb A s) = f := by
  ext y
  by_cases hy : ∃ x, shiftEmb A s x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective (shiftEmb A s).injective]
    simp [Nat.mul_div_cancel _ (Nat.succ_pos _)]
  · have hnot : y ∉ f.support := fun h => by
      obtain ⟨x, _, rfl⟩ := mem_map.mp (support_subset_shiftEmb h0 hs hf h)
      exact hy ⟨x, rfl⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hy, Finsupp.notMem_support_iff.mp hnot]

private theorem msetEquivAntidiag_right_inv {A : CombClass} {n : ℕ} {s : Finset ℕ}
    [DecidableEq (ShiftIdx A s)] {l : ShiftIdx A s →₀ ℕ} (hl : l ∈ msetFilter A s n) :
    (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
      ((Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
        l x / (x.1.val + 1)).mapDomain (shiftEmb A s)) (shiftEmb A s x) * (x.1.val + 1)) = l := by
  rw [mem_filter] at hl
  ext x
  simp [Finsupp.mapDomain_apply_of_injective (shiftEmb A s).injective,
    Nat.div_mul_cancel (hl.2 x)]

private noncomputable def msetEquivAntidiag (A : CombClass) (h0 : A.count 0 = 0) {n : ℕ}
    {s : Finset ℕ} (hs : range n ⊆ s) [DecidableEq (ShiftIdx A s)] :
    { f : (Σ k, A.carrier k) →₀ ℕ // f.sum (fun x c => c * x.1) = n } ≃ msetFilter A s n where
  toFun := fun ⟨f, hf⟩ =>
    ⟨Finsupp.equivFunOnFinite.symm fun x => f (shiftEmb A s x) * (x.1.val + 1),
      msetToAntidiag_mem h0 hs hf⟩
  invFun := fun ⟨l, hl⟩ =>
    ⟨(Finsupp.equivFunOnFinite.symm fun x => l x / (x.1.val + 1)).mapDomain (shiftEmb A s),
      antidiagToMset_sum hl⟩
  left_inv := fun ⟨_, hf⟩ => Subtype.ext (msetEquivAntidiag_left_inv h0 hs hf)
  right_inv := fun ⟨_, hl⟩ => Subtype.ext (msetEquivAntidiag_right_inv hl)

/-- The multiset combinatorial class `MSET(A)` of finite multisets of objects in `A` with additive
size, requiring `A.count 0 = 0` so that every size fiber is finite
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def mset (A : CombClass) (h0 : A.count 0 = 0) : CombClass where
  carrier n := { f : (Σ k, A.carrier k) →₀ ℕ // f.sum (fun x c => c * x.1) = n }
  instFintype n := by
    classical
    exact Fintype.ofEquiv _ (msetEquivAntidiag A h0 (s := range n) Subset.rfl).symm

private theorem coeff_prod_mset_of_subset (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K]
    {n : ℕ} {s : Finset ℕ} (hs : range n ⊆ s) :
    coeff n (∏ i ∈ s, ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ A.count (i + 1)) =
      ((A.mset h0).count n : K) := by
  classical
  have hprod :
      ∏ i ∈ s, ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ A.count (i + 1) =
        ∏ x : ShiftIdx A s, (1 - (X : K⟦X⟧) ^ (x.1.val + 1))⁻¹ := by
    rw [Fintype.prod_sigma]
    simp only [prod_const, card_univ, count]
    exact (prod_coe_sort s fun i =>
      ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ Fintype.card (A.carrier (i + 1))).symm
  rw [hprod, coeff_prod]
  simp_rw [coeff_inv_one_sub_X_pow (Nat.succ_pos _), prod_boole]
  let p : (ShiftIdx A s →₀ ℕ) → Prop := fun l => ∀ x, (x.1.val + 1) ∣ l x
  refine (Eq.trans ?_ (sum_boole (R := K) p (univ.finsuppAntidiag n))).trans ?_
  · exact sum_congr rfl fun l _ => by simp [p]
  · have he := (@Fintype.card_congr _ _ ((A.mset h0).instFintype n) _
      (msetEquivAntidiag A h0 hs)).symm
    rw [← Fintype.card_coe, he]
    rfl

private theorem Icc_one_eq_range_map (N : ℕ) :
    Icc 1 N = (range N).map (addRightEmbedding 1) := by
  ext k
  simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨i, hi, hk⟩ => by omega⟩

/-- Finite Euler product truncation for `MSET(A)` over a field `K`: for every `n ≤ N`,
`[X^n] ∏_{k = 1}^N (1 - X^k)⁻¹ ^ a_k = (A.mset h0).count n`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem coeff_prod_mset_inv_eq (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K]
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ k ∈ Icc 1 N, ((1 - (X : K⟦X⟧) ^ k)⁻¹) ^ A.count k) = ((A.mset h0).count n : K) := by
  rw [Icc_one_eq_range_map, prod_map]
  exact coeff_prod_mset_of_subset A h0 K (range_mono hn)

/-- Infinite Euler product OGF transfer theorem for `MSET(A)` in the formal power series topology:
`∏_{k ≥ 1} (1 - X^k)⁻¹ ^ a_k = MSET(A)(X)`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem hasProd_ogf_mset (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K]
    [TopologicalSpace K] :
    HasProd (fun i : ℕ => ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ A.count (i + 1))
      ((A.mset h0).ogf K) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := range n) fun s hs => ?_
  rw [coeff_ogf]
  exact coeff_prod_mset_of_subset A h0 K hs

private abbrev GradeIdx (A : CombClass) (s : Finset ℕ) := Σ i : s, A.carrier i.val

private def gradeEmb (A : CombClass) (s : Finset ℕ) :
    GradeIdx A s ↪ (Σ k : ℕ, A.carrier k) where
  toFun := fun ⟨i, a⟩ => ⟨i.val, a⟩
  inj' := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
    have hij : i = j := congrArg Sigma.fst h
    subst hij
    cases h
    rfl

private theorem subset_gradeEmb {A : CombClass} {n : ℕ} {s : Finset ℕ}
    (hs : range (n + 1) ⊆ s) {t : Finset (Σ k, A.carrier k)} (ht : t.sum Sigma.fst = n) :
    t ⊆ univ.map (gradeEmb A s) := by
  intro y hy
  have hle : y.1 ≤ n := ht ▸ single_le_sum (fun _ _ => Nat.zero_le _) hy
  obtain ⟨k, a⟩ := y
  exact mem_map.mpr ⟨⟨⟨k, hs (mem_range.mpr (Nat.lt_succ_of_le hle))⟩, a⟩, mem_univ _, rfl⟩

private theorem filter_map_gradeEmb {A : CombClass} {n : ℕ} {s : Finset ℕ}
    (hs : range (n + 1) ⊆ s) [DecidableEq (Σ k, A.carrier k)]
    {t : Finset (Σ k, A.carrier k)} (ht : t.sum Sigma.fst = n) :
    (univ.filter fun x => gradeEmb A s x ∈ t).map (gradeEmb A s) = t := by
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx, fun hy => ?_⟩
  obtain ⟨x, _, hxy⟩ := mem_map.mp (subset_gradeEmb hs ht hy)
  exact ⟨x, hxy.symm ▸ hy, hxy⟩

private noncomputable def psetEquivFinset (A : CombClass) {n : ℕ} {s : Finset ℕ}
    (hs : range (n + 1) ⊆ s) [DecidableEq (Σ k, A.carrier k)] :
    { t : Finset (Σ k, A.carrier k) // t.sum Sigma.fst = n } ≃
      { u : Finset (GradeIdx A s) // u.sum (fun x => x.1.val) = n } where
  toFun := fun ⟨t, ht⟩ =>
    ⟨univ.filter fun x => gradeEmb A s x ∈ t, by
      have hsum := congrArg (fun r => r.sum Sigma.fst) (filter_map_gradeEmb hs ht) |>.trans ht
      rw [sum_map] at hsum
      exact hsum⟩
  invFun := fun ⟨u, hu⟩ => ⟨u.map (gradeEmb A s), by rw [sum_map]; exact hu⟩
  left_inv := fun ⟨_, ht⟩ => Subtype.ext (filter_map_gradeEmb hs ht)
  right_inv := fun ⟨_, _⟩ => Subtype.ext (by ext x; simp)

/-- The powerset combinatorial class `PSET(A)` of finite subsets of objects in `A` with additive
size [FlajoletSedgewick2009, Chapter I (locator not verified)]. Unlike `seq` and `mset`, every size
fiber is finite without assuming `A.count 0 = 0` (size-`0` objects multiply counts by
`2 ^ A.count 0`). -/
noncomputable def pset (A : CombClass) : CombClass where
  carrier n := { t : Finset (Σ k, A.carrier k) // t.sum Sigma.fst = n }
  instFintype n := by
    classical
    exact Fintype.ofEquiv _ (psetEquivFinset A (s := range (n + 1)) Subset.rfl).symm

private theorem coeff_prod_pset_of_subset (A : CombClass) (R : Type*) [CommSemiring R] {n : ℕ}
    {s : Finset ℕ} (hs : range (n + 1) ⊆ s) :
    coeff n (∏ k ∈ s, (1 + (X : R⟦X⟧) ^ k) ^ A.count k) = (A.pset.count n : R) := by
  classical
  have hprod :
      ∏ k ∈ s, (1 + (X : R⟦X⟧) ^ k) ^ A.count k =
        ∏ x : GradeIdx A s, (1 + (X : R⟦X⟧) ^ x.1.val) := by
    rw [Fintype.prod_sigma]
    simp only [prod_const, card_univ, count]
    exact (prod_coe_sort s fun k =>
      (1 + (X : R⟦X⟧) ^ k) ^ Fintype.card (A.carrier k)).symm
  rw [hprod, prod_one_add, map_sum]
  simp_rw [prod_pow_eq_pow_sum, coeff_X_pow, powerset_univ, sum_boole]
  have hcard :
      (filter (fun u : Finset (GradeIdx A s) => n = u.sum fun x => x.1.val) univ).card =
        A.pset.count n := by
    have he := (@Fintype.card_congr _ _ (A.pset.instFintype n) _ (psetEquivFinset A hs)).symm
    rw [count, ← he, Fintype.card_subtype]
    congr 1
    ext u
    simp [eq_comm]
  exact congrArg Nat.cast hcard

/-- Finite Euler product truncation for `PSET(A)` over any commutative semiring `R`: for every
`n ≤ N`, `[X^n] ∏_{k = 0}^N (1 + X^k) ^ a_k = A.pset.count n`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem coeff_prod_pset_eq (A : CombClass) (R : Type*) [CommSemiring R] {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ k ∈ range (N + 1), (1 + (X : R⟦X⟧) ^ k) ^ A.count k) = (A.pset.count n : R) :=
  coeff_prod_pset_of_subset A R (range_mono (Nat.succ_le_succ hn))

/-- Finite Euler product truncation for `PSET(A)` when `A.count 0 = 0`: for every `n ≤ N`,
`[X^n] ∏_{k = 1}^N (1 + X^k) ^ a_k = A.pset.count n`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem coeff_prod_pset_Icc_eq (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [CommSemiring R]
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ k ∈ Icc 1 N, (1 + (X : R⟦X⟧) ^ k) ^ A.count k) = (A.pset.count n : R) := by
  have hsplit :
      ∏ k ∈ range (N + 1), (1 + (X : R⟦X⟧) ^ k) ^ A.count k =
        ∏ k ∈ Icc 1 N, (1 + (X : R⟦X⟧) ^ k) ^ A.count k := by
    rw [prod_range_succ', h0, pow_zero, mul_one, Icc_one_eq_range_map, prod_map]
    rfl
  rw [← hsplit]
  exact coeff_prod_pset_eq A R hn

/-- Infinite Euler product OGF transfer theorem for `PSET(A)` in the formal power series topology:
`∏_{k ≥ 0} (1 + X^k) ^ a_k = PSET(A)(X)`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem hasProd_ogf_pset (A : CombClass) (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun k : ℕ => (1 + (X : R⟦X⟧) ^ k) ^ A.count k) (A.pset.ogf R) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := range (n + 1)) fun s hs => ?_
  rw [coeff_ogf]
  exact coeff_prod_pset_of_subset A R hs

/-- Infinite Euler product for `PSET(A)` indexed over positive sizes when `A.count 0 = 0`:
`∏_{k ≥ 1} (1 + X^k) ^ a_k = PSET(A)(X)`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem hasProd_ogf_pset_of_count_zero (A : CombClass) (h0 : A.count 0 = 0) (R : Type*)
    [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ => (1 + (X : R⟦X⟧) ^ (i + 1)) ^ A.count (i + 1)) (A.pset.ogf R) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := range n) fun s hs => ?_
  have hsub : range (n + 1) ⊆ insert 0 (s.map (addRightEmbedding 1)) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact mem_insert_self 0 _
    · refine mem_insert_of_mem (mem_map.mpr ⟨k - 1, hs ?_, by
        simp only [addRightEmbedding_apply]; omega⟩)
      exact mem_range.mpr (by have := mem_range.mp hk; omega)
  have hzero : (0 : ℕ) ∉ s.map (addRightEmbedding 1) := by simp
  have heq := coeff_prod_pset_of_subset A R hsub
  rw [prod_insert hzero, h0, pow_zero, one_mul, prod_map] at heq
  simpa [coeff_ogf] using heq

/-! ### Classical combinatorial instances -/

private theorem sum_antidiagonal_ite_one (n c : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ antidiagonal (n + 1), (if p.1 = 1 then c else 0) * f p.2 = c * f n := by
  have hterm : ∀ p ∈ antidiagonal (n + 1),
      (if p.1 = 1 then c else 0) * f p.2 = if p = (1, n) then c * f n else 0 := by
    intro p hp
    have hsum : p.1 + p.2 = n + 1 := mem_antidiagonal.mp hp
    by_cases h1 : p.1 = 1
    · have hp' : p = (1, n) := Prod.ext h1 (by omega)
      simp [hp']
    · have hp' : p ≠ (1, n) := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hp']
  rw [sum_congr rfl hterm, sum_ite_eq', ite_eq_left (mem_antidiagonal.mpr (by omega))]

/-- Binary strings `𝒲 = SEQ(𝒵 + 𝒵)` [FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def binaryWords : CombClass := (atom.sum atom).seq (by simp)

/-- OGF equation for binary words: `(1 - 2 • X) * W(X) = 1`. -/
theorem ogf_binaryWords_mul (R : Type*) [Ring R] :
    (1 - (2 : ℕ) • X) * binaryWords.ogf R = 1 := by
  have h : (atom.sum atom).ogf R = (2 : ℕ) • X := by rw [ogf_sum, ogf_atom, two_nsmul]
  simpa only [binaryWords, h] using ogf_seq_mul (atom.sum atom) (by simp) R

/-- There are `2 ^ n` binary words of length `n`. -/
@[simp, scoped grind =]
theorem count_binaryWords (n : ℕ) : binaryWords.count n = 2 ^ n := by
  induction n with
  | zero => simp [binaryWords]
  | succ n ih =>
    conv_lhs => rw [binaryWords]
    rw [count_seq_succ]
    have htwo : ∀ k, (atom.sum atom).count k = if k = 1 then 2 else 0 := fun k => by
      simp only [count_sum, count_atom]; split_ifs <;> rfl
    simp_rw [htwo]
    rw [sum_antidiagonal_ite_one]
    exact (congrArg (2 * ·) ih).trans (pow_succ' 2 n).symm

/-- Positive integers `ℐ = SEQ₊(𝒵)` [FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def posInt : CombClass := atom.seqPos (by simp)

private theorem count_seq_atom (n : ℕ) : (atom.seq (by simp)).count n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_seq_succ]
    simp_rw [count_atom]
    rw [sum_antidiagonal_ite_one, one_mul, ih]

/-- There is a unique object of size `n` in `posInt` for `n ≥ 1`, and none for `n = 0`. -/
@[simp, scoped grind =]
theorem count_posInt (n : ℕ) : posInt.count n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [posInt]
  | succ n =>
    rw [posInt, seqPos, count_prod]
    simp_rw [count_atom]
    rw [sum_antidiagonal_ite_one, one_mul, count_seq_atom, ite_eq_right (Nat.succ_ne_zero n)]

/-- Integer compositions `𝒞 = SEQ(ℐ) = SEQ(SEQ₊(𝒵))`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def compositions : CombClass := posInt.seq (by simp)

/-- OGF equation for integer compositions: `(1 - 2 • X) * C(X) = 1 - X`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem ogf_compositions_mul (R : Type*) [CommRing R] :
    (1 - (2 : ℕ) • X) * compositions.ogf R = 1 - X := by
  have hI : (1 - X) * posInt.ogf R = X := by
    simpa only [posInt, ogf_atom] using ogf_seqPos_mul atom (by simp) R
  have hC : (1 - posInt.ogf R) * compositions.ogf R = 1 := ogf_seq_mul posInt (by simp) R
  have hsub : (1 - (2 : ℕ) • (X : R⟦X⟧)) = (1 - X) * (1 - posInt.ogf R) := by
    rw [mul_sub, mul_one, hI, two_nsmul]
    ring
  rw [hsub, mul_assoc, hC, mul_one]

/-- There is a unique empty composition of `0`. -/
@[simp, scoped grind =]
theorem count_compositions_zero : compositions.count 0 = 1 := count_seq_zero posInt (by simp)

/-- There are `2 ^ n` integer compositions of `n + 1`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem count_compositions_succ (n : ℕ) : compositions.count (n + 1) = 2 ^ n := by
  have hrec : ∀ k : ℕ, (compositions.count (k + 1) : ℤ) - 2 * (compositions.count k : ℤ) =
      if k = 0 then -1 else 0 := fun k => by
    have hk := congrArg (coeff (k + 1)) (ogf_compositions_mul ℤ)
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_nsmul, coeff_succ_X_mul, coeff_ogf,
      coeff_ogf, map_sub, coeff_one, coeff_X] at hk
    cases k with
    | zero =>
      simpa only [Nat.succ_ne_zero, ite_false, ite_true, nsmul_eq_mul, Nat.cast_ofNat,
        zero_sub] using hk
    | succ k =>
      simpa only [Nat.succ_ne_zero, ite_false, show k + 1 + 1 ≠ 1 by omega, sub_self,
        nsmul_eq_mul, Nat.cast_ofNat] using hk
  induction n with
  | zero =>
    have h0 := hrec 0
    simp only [count_compositions_zero, ite_true, Nat.cast_one, mul_one] at h0
    omega
  | succ n ih =>
    have h1 := hrec (n + 1)
    simp only [Nat.succ_ne_zero, ite_false] at h1
    have hnat : compositions.count (n + 1 + 1) = 2 * compositions.count (n + 1) := by omega
    rw [hnat, ih, pow_succ']

/-- The counting sequence of `compositions` agrees with Mathlib's `Composition n`. -/
theorem count_compositions_eq_card (n : ℕ) :
    compositions.count n = Fintype.card (Composition n) := by
  rw [composition_card]
  cases n <;> simp

/-- Plane binary trees graded by number of internal nodes, backed by Mathlib's `BinaryTree Unit`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
def binaryTrees : CombClass where
  carrier n := { t : BinaryTree Unit // t.numNodes = n }
  instFintype n := Fintype.subtype (BinaryTree.treesOfNumNodesEq n) fun _ =>
    BinaryTree.mem_treesOfNumNodesEq

/-- Symbolic isomorphism `𝒯 ≃ ℰ + 𝒵 × (𝒯 × 𝒯)` for plane binary trees
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def binaryTreesEquiv :
    binaryTrees.Equiv (epsilon.sum (atom.prod (binaryTrees.prod binaryTrees))) where
  equiv n :=
    { toFun := fun ⟨t, ht⟩ =>
        match t, n, ht with
        | .nil, 0, _ => Sum.inl ()
        | .node () l r, n + 1, ht =>
          have hsum : l.numNodes + r.numNodes = n := by
            simp only [BinaryTree.numNodes] at ht; omega
          Sum.inr ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩, (),
            ⟨⟨l.numNodes, Nat.lt_succ_of_le (by change l.numNodes ≤ n + 1 - 1; omega)⟩,
              ⟨l, rfl⟩, ⟨r, by change r.numNodes = n + 1 - 1 - l.numNodes; omega⟩⟩⟩
      invFun := fun x =>
        match n, x with
        | 0, Sum.inl () => ⟨.nil, rfl⟩
        | _ + 1, Sum.inl e => Empty.elim e
        | n, Sum.inr ⟨⟨1, h1⟩, (), ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩⟩ =>
          ⟨.node () l r, by
            rw [BinaryTree.numNodes, hl, hr]
            change i + (n - 1 - i) + 1 = n
            change i < n - 1 + 1 at hi
            omega⟩
        | _, Sum.inr ⟨⟨0, _⟩, e, _⟩ => Empty.elim e
        | _, Sum.inr ⟨⟨_ + 2, _⟩, e, _⟩ => Empty.elim e
      left_inv := fun ⟨t, ht⟩ => by
        cases t with
        | nil => cases ht; rfl
        | node u l r => cases u; cases ht; rfl
      right_inv := fun x => by
        rcases x with e | ⟨⟨k, hk⟩, a, ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩⟩
        · cases n with | zero => cases e; rfl | succ _ => exact Empty.elim e
        · rcases k with _ | _ | _
          · exact Empty.elim a
          · cases n with | zero => omega | succ _ => cases a; cases hl; rfl
          · exact Empty.elim a }

/-- Semiring OGF functional equation for binary trees: `T(X) = 1 + X * T(X)^2`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem ogf_binaryTrees_eq (R : Type*) [Semiring R] :
    binaryTrees.ogf R = 1 + X * binaryTrees.ogf R ^ 2 := by
  simpa only [ogf_sum, ogf_epsilon, ogf_prod, ogf_atom, sq] using binaryTreesEquiv.ogf_eq R

/-- Quadratic OGF functional equation for binary trees: `X * T(X)^2 - T(X) + 1 = 0`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem ogf_binaryTrees_quadratic (R : Type*) [CommRing R] :
    X * binaryTrees.ogf R ^ 2 - binaryTrees.ogf R + 1 = 0 := by
  have h := ogf_binaryTrees_eq R
  linear_combination -h

/-- The number of binary trees of size `n` is the `n`-th Catalan number
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem count_binaryTrees (n : ℕ) : binaryTrees.count n = catalan n := by
  rw [count, ← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  let _ : Fintype { t : BinaryTree Unit // t.numNodes = n } := binaryTrees.instFintype n
  exact Fintype.card_of_subtype (BinaryTree.treesOfNumNodesEq n)
    fun _ => BinaryTree.mem_treesOfNumNodesEq

/-- The OGF of `binaryTrees` over `ℕ` is Mathlib's `PowerSeries.catalanSeries`. -/
theorem ogf_binaryTrees_eq_catalanSeries : binaryTrees.ogf ℕ = catalanSeries := by
  ext n
  simp

/-- Integer partitions `𝒫 = MSET(ℐ) = MSET(SEQ₊(𝒵))`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def intPartitions : CombClass := posInt.mset (by simp)

/-- Infinite Euler product for integer partitions:
`∏_{k ≥ 1} (1 - X^k)⁻¹ = P(X)` [FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem hasProd_ogf_intPartitions (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd (fun i : ℕ => (1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) (intPartitions.ogf K) := by
  simpa [intPartitions] using hasProd_ogf_mset posInt (by simp) K

private theorem inv_one_sub_X_pow_eq_tsum {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [Field K] (i : ℕ) :
    (1 - (X : K⟦X⟧) ^ (i + 1))⁻¹ = ∑' j : ℕ, (X : K⟦X⟧) ^ ((i + 1) * j) := by
  have h0 : constantCoeff (1 - (X : K⟦X⟧) ^ (i + 1)) ≠ 0 := by simp
  refine (inv_eq_iff_mul_eq_one h0).mpr ?_
  simp_rw [pow_mul]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

/-- The counting sequence of `intPartitions` agrees with Mathlib's `Nat.Partition n`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem count_intPartitions (n : ℕ) : intPartitions.count n = Fintype.card (Nat.Partition n) := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have h1 := hasProd_ogf_intPartitions ℚ
  have hfun : (fun i : ℕ => if True then ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * j) else 1) =
      fun i : ℕ => (1 - (X : ℚ⟦X⟧) ^ (i + 1))⁻¹ := by
    funext i
    rw [ite_eq_left trivial, inv_one_sub_X_pow_eq_tsum]
  have hser : (PowerSeries.mk fun m => ((Nat.Partition.restricted m fun _ => True).card : ℚ)) =
      PowerSeries.mk fun m => (Fintype.card (Nat.Partition m) : ℚ) := by
    ext m
    simp [Nat.Partition.restricted]
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ (fun _ => True)
  rw [hfun, hser] at h2
  have heq := congrArg (coeff n) (h1.unique h2)
  rw [coeff_ogf, coeff_mk, Nat.cast_inj] at heq
  exact heq

/-- Partitions into distinct parts `𝒫_d = PSET(ℐ) = PSET(SEQ₊(𝒵))`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
noncomputable def distinctPartitions : CombClass := posInt.pset

/-- Infinite Euler product for partitions into distinct parts:
`∏_{k ≥ 1} (1 + X^k) = P_d(X)` [FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
theorem hasProd_ogf_distinctPartitions (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ => 1 + (X : R⟦X⟧) ^ (i + 1)) (distinctPartitions.ogf R) := by
  simpa [distinctPartitions] using hasProd_ogf_pset_of_count_zero posInt (by simp) R

/-- The counting sequence of `distinctPartitions` agrees with Mathlib's `Nat.Partition.distincts n`
[FlajoletSedgewick2009, Chapter I (locator not verified)]. -/
@[simp, scoped grind =]
theorem count_distinctPartitions (n : ℕ) :
    distinctPartitions.count n = (Nat.Partition.distincts n).card := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have h1 := hasProd_ogf_distinctPartitions ℚ
  have hfun : (fun i : ℕ => ∑ j ∈ range 2, (X : ℚ⟦X⟧) ^ ((i + 1) * j)) =
      fun i : ℕ => 1 + (X : ℚ⟦X⟧) ^ (i + 1) := by
    funext i
    simp [sum_range_succ]
  have hser : (PowerSeries.mk fun m => ((Nat.Partition.countRestricted m 2).card : ℚ)) =
      PowerSeries.mk fun m => ((Nat.Partition.distincts m).card : ℚ) := by
    ext m
    simp [Nat.Partition.countRestricted_two]
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℚ (m := 2) (by decide)
  rw [hfun, hser] at h2
  have heq := congrArg (coeff n) (h1.unique h2)
  rw [coeff_ogf, coeff_mk, Nat.cast_inj] at heq
  exact heq

/-! ### Concrete boundary and small-count checks -/

private example : [0, 1, 2, 3, 4, 5].map binaryWords.count = [1, 2, 4, 8, 16, 32] := by
  simp only [List.map, count_binaryWords]
  decide

private example : [0, 1, 2, 3, 4, 5].map compositions.count = [1, 1, 2, 4, 8, 16] := by
  simp only [List.map, count_compositions_zero, count_compositions_succ]
  decide

private example : [0, 1, 2, 3, 4].map binaryTrees.count = [1, 1, 2, 5, 14] := by
  simp only [List.map, count_binaryTrees, catalan_eq_centralBinom_div]
  decide

private example : [0, 1, 2, 3, 4, 5].map intPartitions.count = [1, 1, 2, 3, 5, 7] := by
  have h : ∀ n, intPartitions.count n = Nat.Partition.restrictedCount (fun _ => True) n n := by
    intro n
    rw [count_intPartitions, ← Nat.Partition.card_restricted_eq_restrictedCount]
    simp [Nat.Partition.restricted]
  simp only [List.map, h]
  decide

private example : [0, 1, 2, 3, 4, 5, 6].map distinctPartitions.count = [1, 1, 1, 2, 2, 3, 4] := by
  have h : ∀ n, distinctPartitions.count n =
      Nat.Partition.restrictedCount (fun k => ¬ Even k) n n := by
    intro n
    rw [count_distinctPartitions, ← Nat.Partition.card_odds_eq_card_distincts,
      Nat.Partition.odds, Nat.Partition.card_restricted_eq_restrictedCount]
  simp only [List.map, h]
  decide

private example : binaryWords.point.count 4 = 64 := by
  simp only [count_point, count_binaryWords]
  decide

private example : epsilon.pset.count 0 = 2 := by
  have h := coeff_prod_pset_eq epsilon ℕ (n := 0) (N := 0) le_rfl
  simp at h
  omega

private example : ((atom.sum atom).subst posInt (by simp)).count 3 = 2 := by
  have hpow : (posInt.pow 1).count 3 = 1 := by
    rw [pow, count_prod]
    simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  rw [count_subst]
  simp [sum_range_succ, hpow]

end CombClass

end Cslib.Combinatorics.Analytic
