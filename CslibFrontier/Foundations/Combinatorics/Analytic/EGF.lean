/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Log

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Prufer
import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen
import CslibFrontier.Foundations.RingTheory.PowerSeries.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Labelled Combinatorial Structures and Exponential Generating Functions

Labelled combinatorial classes and exponential generating functions (EGFs) following
[FlajoletSedgewick2009, Chapter II, §§II.1–II.6, printed pp. 96–140].

Cited endpoints formalized in this module are Theorem II.1 (basic labelled admissibility, §II.2,
pp. 103–104), the pointing clause of Theorem II.3 (§II.6.1, p. 137), Theorem II.5 (boxed product,
§II.6.3, Eq. (60), p. 139), the unconstrained (`Ω = ℤ_{≥0}`) case of Proposition II.5 (Cayley
trees, §II.5, pp. 127–128), and the Chapter II classical EGFs for permutations (Example II.2,
pp. 98–99; §II.4, Eq. (36), p. 120), `r = 1` derangements (Example II.14, pp. 122–123), set
partitions and surjections (§II.3, Eq. (15), pp. 107–110). Counting recurrences, ODEs, and
`abel_binomial_poly` supply supporting API.

## Main definitions

* `LabelledClass`: size-graded finite labelled class with `count` and `egf`.
* `LabelledClass.empty`, `LabelledClass.epsilon`, `LabelledClass.atom`, `LabelledClass.pos`,
  `LabelledClass.sum`, `LabelledClass.lprod`, `LabelledClass.lpoint`, `LabelledClass.boxedProd`:
  atomic classes, sum, labelled product (`⋆`), pointing, and boxed product.
* `LabelledClass.lseq`, `LabelledClass.lset`, `LabelledClass.lcyc`: `SEQ`, `SET`, and `CYC`.
* `LabelledClass.perms`, `LabelledClass.derangements`, `LabelledClass.setPartitions`,
  `LabelledClass.surjections`, `LabelledClass.cayleyTrees`: classical labelled families.

## Main results

* `LabelledClass.egf_lprod`, `LabelledClass.egf_lpoint`, `LabelledClass.derivative_egf_boxedProd`,
  `LabelledClass.one_sub_mul_egf_lseq`, `LabelledClass.egf_lset`, `LabelledClass.egf_lcyc`:
  symbolic-method EGF transfer theorems.
* `LabelledClass.egf_lseq_atom`, `LabelledClass.egf_lset_lcyc_atom`,
  `LabelledClass.egf_derangements_mul_one_sub`, `LabelledClass.count_setPartitions`,
  `LabelledClass.egf_setPartitions`, `LabelledClass.count_surjections`,
  `LabelledClass.two_sub_exp_mul_egf_surjections`, `abel_binomial_poly`,
  `LabelledClass.count_cayleyTrees`, `LabelledClass.egf_cayleyTrees`: classical EGF identities.
-/

public section

namespace Cslib.Combinatorics.Analytic

open scoped BigOperators
open PowerSeries

/-! ### Core definitions -/

/-- A labelled combinatorial class: a size-graded family of finite types on `Fin n`
([FlajoletSedgewick2009, Definition II.1, §II.1, printed p. 96]). -/
structure LabelledClass where
  /-- Labelled structures of size `n` (canonically relabelled on `Fin n`). -/
  carrier : ℕ → Type
  /-- Finiteness of structures at each size `n`. -/
  instFintype : ∀ n, Fintype (carrier n)

attribute [instance] LabelledClass.instFintype

namespace LabelledClass

/-- The counting sequence `c_n = |C_n|` of a labelled combinatorial class. -/
@[expose] def count (C : LabelledClass) (n : ℕ) : ℕ := Fintype.card (C.carrier n)

/-- The exponential generating function `∑_{n ≥ 0} (C.count n / n!) X^n` over a `ℚ`-algebra `R`
([FlajoletSedgewick2009, Definition II.2, §II.1, printed pp. 97–98]). -/
@[expose] noncomputable def egf (C : LabelledClass) (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries R :=
  PowerSeries.mk fun n => algebraMap ℚ R ((C.count n : ℚ) / (n.factorial : ℚ))

private theorem isUnit_one_sub {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : constantCoeff f = 0) : IsUnit (1 - f) :=
  isUnit_iff_constantCoeff.mpr (by simp [hf])

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The `n`-th coefficient of `C.egf R` is `C.count n / n!`. -/
@[simp, scoped grind =]
theorem coeff_egf (C : LabelledClass) (n : ℕ) :
    coeff n (C.egf R) = algebraMap ℚ R ((C.count n : ℚ) / (n.factorial : ℚ)) := coeff_mk n _

/-- The constant term of `C.egf R` is `C.count 0`. -/
@[simp, scoped grind =]
theorem constantCoeff_egf (C : LabelledClass) : constantCoeff (C.egf R) = (C.count 0 : R) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]
  simp

/-- Two labelled classes with the same counting sequence have equal EGFs. -/
theorem egf_congr {A B : LabelledClass} (h : ∀ n, A.count n = B.count n) : A.egf R = B.egf R :=
  PowerSeries.ext fun n => by simp [h n]

/-- Two labelled classes with equal EGFs over a nontrivial `ℚ`-algebra have equal counts. -/
theorem count_eq_of_egf_eq [Nontrivial R] {A B : LabelledClass} (h : A.egf R = B.egf R) (n : ℕ) :
    A.count n = B.count n := by
  have hq : ((A.count n : ℚ) / (n.factorial : ℚ)) = (B.count n : ℚ) / (n.factorial : ℚ) :=
    (algebraMap ℚ R).injective (by simpa only [coeff_egf] using congrArg (coeff n) h)
  exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp hq

/-- Differentiating `C.egf R` shifts the counting sequence left by one. -/
theorem coeff_derivative_egf (C : LabelledClass) (n : ℕ) :
    coeff n (derivative (C.egf R)) =
      algebraMap ℚ R ((C.count (n + 1) : ℚ) / (n.factorial : ℚ)) := by
  rw [coeff_derivative, coeff_egf, show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp,
    ← map_mul]
  refine congrArg (algebraMap ℚ R) ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Binomial-factorial identity in `ℚ`: `C(n, k) / n! = (k!)⁻¹ * ((n - k)!)⁻¹` for `k ≤ n`. -/
theorem choose_div_factorial {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℚ) / (n.factorial : ℚ) = (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← hch]
  field_simp

private theorem coeff_egfSeq_mul (a b : ℕ → ℕ) (n : ℕ) :
    coeff n ((PowerSeries.mk fun k => algebraMap ℚ R ((a k : ℚ) / (k.factorial : ℚ))) *
        PowerSeries.mk fun k => algebraMap ℚ R ((b k : ℚ) / (k.factorial : ℚ))) =
      algebraMap ℚ R (((∑ k ∈ Finset.range (n + 1), n.choose k * a k * b (n - k) : ℕ) : ℚ) /
        (n.factorial : ℚ)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, ← map_mul, ← map_sum, Nat.cast_sum, Finset.sum_div]
  refine congrArg (algebraMap ℚ R) (Finset.sum_congr rfl fun k hk => ?_)
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
    ← choose_div_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  ring

/-- Coefficient of the product of two EGFs is the binomial convolution divided by `n!`. -/
theorem coeff_egf_mul (A B : LabelledClass) (n : ℕ) :
    coeff n (A.egf R * B.egf R) =
      algebraMap ℚ R (((∑ k ∈ Finset.range (n + 1), n.choose k * A.count k * B.count (n - k) : ℕ) :
        ℚ) / (n.factorial : ℚ)) := coeff_egfSeq_mul A.count B.count n

/-! ### Atomic classes, positive-size restriction, and disjoint union -/

/-- The empty labelled class `∅` (`count n = 0`, EGF `0`). -/
@[expose] def empty : LabelledClass := ⟨fun _ => Empty, fun _ => inferInstance⟩

/-- The neutral labelled class `ε` with one structure of size `0` (`EGF = 1`). -/
@[expose] def epsilon : LabelledClass := ⟨fun n => PLift (n = 0), fun _ => inferInstance⟩

/-- The atomic labelled class `Z` with one structure of size `1` (`EGF = X`). -/
@[expose] def atom : LabelledClass := ⟨fun n => PLift (n = 1), fun _ => inferInstance⟩

/-- Positive-size restriction `A₊`: drops size-`0` structures and preserves positive sizes. -/
@[expose] def pos (A : LabelledClass) : LabelledClass where
  carrier | 0 => Empty | n + 1 => A.carrier (n + 1)
  instFintype | 0 => inferInstance | n + 1 => A.instFintype (n + 1)

/-- Disjoint union `A + B` of two labelled classes. -/
@[expose] def sum (A B : LabelledClass) : LabelledClass :=
  ⟨fun n => A.carrier n ⊕ B.carrier n, fun n =>
    @instFintypeSum (A.carrier n) (B.carrier n) (A.instFintype n) (B.instFintype n)⟩

private theorem card_plift_prop (p : Prop) [Decidable p] :
    Fintype.card (PLift p) = if p then 1 else 0 := by
  split_ifs with h
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun _ => rfl⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨hp⟩ => h hp⟩

/-- The empty class has `0` structures of every size. -/
@[simp, scoped grind =]
theorem count_empty (n : ℕ) : empty.count n = 0 := Fintype.card_empty

/-- The neutral class `ε` has `1` structure of size `0` and `0` otherwise. -/
@[simp, scoped grind =]
theorem count_epsilon (n : ℕ) : epsilon.count n = if n = 0 then 1 else 0 := card_plift_prop (n = 0)

/-- The atomic class `Z` has `1` structure of size `1` and `0` otherwise. -/
@[simp, scoped grind =]
theorem count_atom (n : ℕ) : atom.count n = if n = 1 then 1 else 0 := card_plift_prop (n = 1)

/-- The positive-size restriction `A₊` has `0` structures of size `0`. -/
@[simp, scoped grind =]
theorem count_pos_zero (A : LabelledClass) : A.pos.count 0 = 0 := Fintype.card_empty

/-- The positive-size restriction `A₊` agrees with `A` at positive sizes. -/
@[simp, scoped grind =]
theorem count_pos_succ (A : LabelledClass) (n : ℕ) : A.pos.count (n + 1) = A.count (n + 1) := rfl

/-- Counting formula for the disjoint union `A + B`. -/
@[simp, scoped grind =]
theorem count_sum (A B : LabelledClass) (n : ℕ) : (A.sum B).count n = A.count n + B.count n :=
  @Fintype.card_sum (A.carrier n) (B.carrier n) (A.instFintype n) (B.instFintype n)

/-- The EGF of the empty class is `0`. -/
@[simp, scoped grind =]
theorem egf_empty : empty.egf R = 0 := PowerSeries.ext fun _ => by simp

/-- The EGF of the neutral class `ε` is `1`. -/
@[simp, scoped grind =]
theorem egf_epsilon : epsilon.egf R = 1 := PowerSeries.ext fun n => by cases n <;> simp [coeff_one]

/-- The EGF of the atomic class `Z` is `X`. -/
@[simp, scoped grind =]
theorem egf_atom : atom.egf R = X :=
  PowerSeries.ext fun n => by rcases n with _ | _ | n <;> simp [coeff_X]

/-- **Disjoint Union EGF Transfer Theorem**
([FlajoletSedgewick2009, Theorem II.1, §II.2, printed p. 103]):
`(A + B).egf R = A.egf R + B.egf R`. -/
@[simp, scoped grind =]
theorem egf_sum (A B : LabelledClass) : (A.sum B).egf R = A.egf R + B.egf R :=
  PowerSeries.ext fun n => by simp only [coeff_egf, count_sum, map_add, Nat.cast_add, add_div]

/-- The EGF of `A.pos` subtracts the constant term `A.count 0`. -/
theorem egf_pos (A : LabelledClass) :
    A.pos.egf R = A.egf R - C (A.count 0 : R) := PowerSeries.ext fun n => by
  cases n with
  | zero => simp [map_sub]
  | succ n =>
    rw [map_sub, coeff_egf, coeff_egf, count_pos_succ, coeff_C, ite_eq_right (Nat.succ_ne_zero n),
      sub_zero]

/-! ### Labelled product, pointing, and boxed product -/

private theorem sum_subsets_containing {α : Type*} [DecidableEq α]
    (s : Finset α) {a : α} (ha : a ∈ s) (f : ℕ → ℕ) :
    (∑ B ∈ s.powerset.filter (a ∈ ·), f B.card) =
      ∑ k ∈ Finset.range s.card, (s.card - 1).choose k * f (k + 1) := by
  have hnot : ∀ T ∈ (s.erase a).powerset, a ∉ T :=
    fun T hT h => (Finset.notMem_erase a s) (Finset.mem_powerset.mp hT h)
  have himg : (s.erase a).powerset.image (insert a) = s.powerset.filter (a ∈ ·) :=
    Finset.ext fun B => by
      simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun ⟨T, hT, hB⟩ => hB ▸ ⟨Finset.insert_subset ha (hT.trans (Finset.erase_subset a s)),
          Finset.mem_insert_self a T⟩,
        fun ⟨hBs, haB⟩ => ⟨B.erase a, Finset.erase_subset_erase a hBs, Finset.insert_erase haB⟩⟩
  rw [← himg, Finset.sum_image fun T₁ hT₁ T₂ hT₂ heq => by
      simpa [Finset.erase_insert (hnot T₁ hT₁), Finset.erase_insert (hnot T₂ hT₂)]
        using congrArg (·.erase a) heq,
    Finset.sum_congr rfl fun T hT => congrArg f (Finset.card_insert_of_notMem (hnot T hT)),
    Finset.sum_powerset_apply_card (fun k => f (k + 1)), Finset.card_erase_of_mem ha,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)]
  simp only [smul_eq_mul]

/-- An element of the labelled product `A ⋆ B` of size `n`. -/
structure LProdElem (A B : LabelledClass) (n : ℕ) where
  /-- Subset of labels assigned to the first component. -/
  labels : Finset (Fin n)
  /-- `A`-structure on `labels` (order-relabelled to `Fin labels.card`). -/
  fst : A.carrier labels.card
  /-- `B`-structure on `labelsᶜ` (order-relabelled to `Fin (n - labels.card)`). -/
  snd : B.carrier (n - labels.card)

instance instFintypeLProdElem (A B : LabelledClass) (n : ℕ) : Fintype (LProdElem A B n) :=
  Fintype.ofEquiv (Σ S : Finset (Fin n), A.carrier S.card × B.carrier (n - S.card))
    ⟨fun ⟨S, a, b⟩ => ⟨S, a, b⟩, fun x => ⟨x.labels, x.fst, x.snd⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-- The labelled product `A ⋆ B` of two labelled classes
([FlajoletSedgewick2009, Definition II.3, §II.2, printed p. 101]). -/
@[expose] def lprod (A B : LabelledClass) : LabelledClass := ⟨LProdElem A B, fun _ => inferInstance⟩

/-- Scoped notation `A ⋆ B` for the labelled product `LabelledClass.lprod`. -/
scoped infixl:70 " ⋆ " => LabelledClass.lprod

/-- Counting formula for the labelled product: binomial convolution of `A.count` and `B.count`. -/
theorem count_lprod (A B : LabelledClass) (n : ℕ) :
    (A.lprod B).count n = ∑ k ∈ Finset.range (n + 1), n.choose k * A.count k * B.count (n - k) := by
  conv_lhs => dsimp only [count, lprod, instFintypeLProdElem]
  rw [Fintype.ofEquiv_card, Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  change (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, A.count S.card * B.count (n - S.card)) = _
  rw [Finset.sum_powerset_apply_card (fun k => A.count k * B.count (n - k)),
    Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_assoc]

/-- **Labelled Product Transfer Theorem**
([FlajoletSedgewick2009, Theorem II.1, §II.2, printed p. 103]):
`(A ⋆ B).egf R = A.egf R * B.egf R`. -/
@[simp, scoped grind =]
theorem egf_lprod (A B : LabelledClass) : (A.lprod B).egf R = A.egf R * B.egf R :=
  PowerSeries.ext fun n => by rw [coeff_egf, count_lprod, coeff_egf_mul]

/-- Labelled pointing `Θ A`: pairs each `A`-structure of size `n` with a distinguished label. -/
@[expose] def lpoint (A : LabelledClass) : LabelledClass :=
  ⟨fun n => Fin n × A.carrier n, fun n =>
    @instFintypeProd (Fin n) (A.carrier n) inferInstance (A.instFintype n)⟩

/-- Counting formula for labelled pointing: `(Θ A).count n = n * A.count n`. -/
@[simp, scoped grind =]
theorem count_lpoint (A : LabelledClass) (n : ℕ) : A.lpoint.count n = n * A.count n :=
  (@Fintype.card_prod (Fin n) (A.carrier n) inferInstance (A.instFintype n)).trans
    (congrArg (· * _) (Fintype.card_fin n))

/-- **Labelled Pointing Transfer Theorem** (pointing clause of
[FlajoletSedgewick2009, Theorem II.3, §II.6.1, printed p. 137]; substitution is not formalized
here): `A.lpoint.egf R = X * d⁄dX (A.egf R)`. -/
theorem egf_lpoint (A : LabelledClass) : A.lpoint.egf R = X * derivative (A.egf R) :=
  PowerSeries.ext fun n => by
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_egf, count_lpoint, coeff_succ_X_mul, coeff_derivative_egf]
      refine congrArg (algebraMap ℚ R) ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp

/-- An element of the boxed labelled product `A□ ⋆ B` of size `n` (`0 ∈ labels`). -/
structure BoxedProdElem (A B : LabelledClass) (n : ℕ) where
  /-- Positivity of `n`, ensuring a minimum label exists. -/
  pos : 0 < n
  /-- Subset of labels assigned to the `A`-component. -/
  labels : Finset (Fin n)
  /-- The minimum label `0` belongs to `labels`. -/
  zero_mem : (⟨0, pos⟩ : Fin n) ∈ labels
  /-- `A`-structure on `labels`. -/
  fst : A.carrier labels.card
  /-- `B`-structure on `labelsᶜ`. -/
  snd : B.carrier (n - labels.card)

instance instFintypeBoxedProdElem (A B : LabelledClass) (n : ℕ) : Fintype (BoxedProdElem A B n) :=
  Fintype.ofEquiv
    (Σ h : PLift (0 < n),
      Σ S : {S : Finset (Fin n) // (⟨0, h.down⟩ : Fin n) ∈ S},
        A.carrier S.val.card × B.carrier (n - S.val.card))
    ⟨fun ⟨⟨h⟩, ⟨S, h0⟩, a, b⟩ => ⟨h, S, h0, a, b⟩,
      fun x => ⟨⟨x.pos⟩, ⟨x.labels, x.zero_mem⟩, x.fst, x.snd⟩,
      fun ⟨⟨_⟩, ⟨_, _⟩, _, _⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩

/-- The boxed labelled product `A□ ⋆ B`: forces the smallest label `0` into the `A`-component
([FlajoletSedgewick2009, §II.6.3, printed p. 139]). -/
@[expose] def boxedProd (A B : LabelledClass) : LabelledClass :=
  ⟨BoxedProdElem A B, fun _ => inferInstance⟩

/-- The boxed product has `0` structures of size `0` (no minimum label exists). -/
@[simp, scoped grind =]
theorem count_boxedProd_zero (A B : LabelledClass) : (A.boxedProd B).count 0 = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x => absurd x.pos (Nat.lt_irrefl 0)⟩

/-- Counting formula for the boxed product at size `n + 1`. -/
theorem count_boxedProd_succ (A B : LabelledClass) (n : ℕ) :
    (A.boxedProd B).count (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * A.count (k + 1) * B.count (n - k) := by
  have : Unique (PLift (0 < n + 1)) := ⟨⟨⟨Nat.succ_pos n⟩⟩, fun _ => rfl⟩
  dsimp only [count, boxedProd, instFintypeBoxedProdElem]
  rw [Fintype.ofEquiv_card, Fintype.card_sigma, Fintype.sum_unique, Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  change (∑ x : {S : Finset (Fin (n + 1)) // (0 : Fin (n + 1)) ∈ S},
      A.count x.val.card * B.count (n + 1 - x.val.card)) = _
  rw [← Finset.sum_subtype ((Finset.univ : Finset (Fin (n + 1))).powerset.filter (0 ∈ ·))
        (fun _ => by simp) (fun S => A.count S.card * B.count (n + 1 - S.card)),
    sum_subsets_containing (Finset.univ : Finset (Fin (n + 1))) (Finset.mem_univ 0)
      (fun m => A.count m * B.count (n + 1 - m)),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.succ_sub_succ, mul_assoc]
  rfl

/-- **Boxed Product Transfer Theorem** (differentiated form of
[FlajoletSedgewick2009, Theorem II.5, §II.6.3, Eq. (60), printed p. 139], together with
`count_boxedProd_zero`): `d⁄dX ((A.boxedProd B).egf R) = d⁄dX (A.egf R) * B.egf R`. -/
theorem derivative_egf_boxedProd (A B : LabelledClass) :
    derivative ((A.boxedProd B).egf R) = derivative (A.egf R) * B.egf R :=
  PowerSeries.ext fun n => by
    have hA : derivative (A.egf R) =
        PowerSeries.mk fun k => algebraMap ℚ R ((A.count (k + 1) : ℚ) / (k.factorial : ℚ)) :=
      PowerSeries.ext fun k => by rw [coeff_derivative_egf, coeff_mk]
    rw [coeff_derivative_egf, count_boxedProd_succ, hA, egf, coeff_egfSeq_mul]

/-! ### Shared partition-peeling lemma for `SET`, `SEQ`, and `CYC` -/

private theorem sum_finpartition_empty {α : Type*} [DecidableEq α]
    (h : Finpartition (∅ : Finset α) → ℕ) : ∑ P, h P = h (Finpartition.empty _) :=
  Finset.sum_eq_single (Finpartition.empty _)
    (fun _ _ hne => absurd (Finpartition.ext (Finpartition.parts_eq_empty_iff.mpr rfl)) hne)
    (fun hm => absurd (Finset.mem_univ _) hm)

private theorem sum_finpartition_sdiff {α : Type*} [DecidableEq α] (f g : ℕ → ℕ)
    {s B₀ : Finset α} (hB₀s : B₀ ⊆ s) (hB₀ : B₀.Nonempty) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition s => B₀ ∈ P.parts),
        g (P.parts.card - 1) * ∏ b ∈ P.parts, f b.card) =
      f B₀.card * ∑ Q : Finpartition (s \ B₀), g Q.parts.card * ∏ c ∈ Q.parts, f c.card := by
  rw [Finset.mul_sum]
  symm
  have hnot : ∀ Q : Finpartition (s \ B₀), B₀ ∉ Q.parts :=
    fun Q h => hB₀.ne_empty (disjoint_sdiff_self_left.symm.eq_bot_of_le (Q.le h))
  refine Finset.sum_bij
    (fun Q _ => Q.extend hB₀.ne_empty disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hB₀s))
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
    (fun _ _ _ _ heq => Finpartition.ext <| by
      simpa only [Finpartition.extend_parts, Finset.erase_insert (hnot _)]
        using congrArg (fun P => P.parts.erase B₀) heq)
    (fun P hP => by
      have hmem : B₀ ∈ P.parts := (Finset.mem_filter.mp hP).right
      refine ⟨P.avoid B₀, Finset.mem_univ _, Finpartition.ext (Finset.ext fun b => ?_)⟩
      simp only [Finpartition.extend_parts, Finset.mem_insert, Finpartition.mem_avoid]
      exact ⟨fun hb => hb.elim (· ▸ hmem) fun ⟨d, hd, hle, hdb⟩ =>
          hdb ▸ (P.disjoint hd hmem fun h => hle (h ▸ le_rfl)).sdiff_eq_left.symm ▸ hd,
        fun hb => (eq_or_ne b B₀).imp_right fun hbe =>
          have hdisj : Disjoint b B₀ := P.disjoint hb hmem hbe
          ⟨b, hb, fun hle => P.ne_empty hb (hdisj.eq_bot_of_le hle), hdisj.sdiff_eq_left⟩⟩)
    (fun Q _ => by
      rw [Finpartition.card_extend, Nat.add_sub_cancel, Finpartition.extend_parts,
        Finset.prod_insert (hnot Q)]
      ring)

private theorem sum_finpartition_peel {f : ℕ → ℕ} :
    ∀ (m : ℕ) (g : ℕ → ℕ) {n : ℕ} (s : Finset (Fin n)), s.card = m →
      (∑ P : Finpartition s, g P.parts.card * ∏ b ∈ P.parts, f b.card) =
        match m with
        | 0 => g 0
        | m + 1 => ∑ k ∈ Finset.range (m + 1), m.choose k * f (k + 1) *
            ∑ Q : Finpartition (Finset.univ : Finset (Fin (m - k))),
              g (Q.parts.card + 1) * ∏ c ∈ Q.parts, f c.card := fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro g n s hs
    cases m with
    | zero =>
      rcases Finset.card_eq_zero.mp hs with rfl
      simp [sum_finpartition_empty]
    | succ m =>
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : Finpartition s => P.part a)
          (t := s.powerset.filter (a ∈ ·)) fun P _ => Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (P.le (P.part_mem.mpr ha)), P.mem_part ha⟩,
        Finset.sum_congr rfl fun B₀ hB₀ => by
          have hsub : B₀ ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₀).left
          have haB : a ∈ B₀ := (Finset.mem_filter.mp hB₀).right
          have hpos : 0 < B₀.card := Finset.card_pos.mpr ⟨a, haB⟩
          have hfib : Finset.univ.filter (fun P : Finpartition s => P.part a = B₀) =
              Finset.univ.filter (fun P : Finpartition s => B₀ ∈ P.parts) := Finset.ext fun P => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h ▸ P.part_mem.mpr ha, fun hm => P.part_eq_of_mem hm haB⟩
          rw [hfib, Finset.sum_congr rfl fun P _ => congrArg (· * _)
              (congrArg g (Nat.sub_add_cancel (Finset.card_pos.mpr
                (P.parts_nonempty (Finset.ne_empty_iff_nonempty.mpr ⟨a, ha⟩)))).symm),
            sum_finpartition_sdiff f (fun r => g (r + 1)) hsub ⟨a, haB⟩,
            ih (m + 1 - B₀.card) (by omega) (fun r => g (r + 1)) (s \ B₀)
              (by rw [Finset.card_sdiff_of_subset hsub, hs]),
            ← ih (m + 1 - B₀.card) (by omega) (fun r => g (r + 1))
              (Finset.univ : Finset (Fin (m + 1 - B₀.card))) (by simp)],
        sum_subsets_containing s ha (fun c => f c *
          ∑ Q : Finpartition (Finset.univ : Finset (Fin (m + 1 - c))),
            g (Q.parts.card + 1) * ∏ b ∈ Q.parts, f b.card), hs, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ, mul_assoc]

private theorem sum_finpartition_eq_univ (f : ℕ → ℕ) {n m : ℕ} (g : ℕ → ℕ)
    (s : Finset (Fin n)) (hs : s.card = m) :
    (∑ P : Finpartition s, g P.parts.card * ∏ b ∈ P.parts, f b.card) =
      ∑ Q : Finpartition (Finset.univ : Finset (Fin m)),
        g Q.parts.card * ∏ c ∈ Q.parts, f c.card :=
  (sum_finpartition_peel m g s hs).trans
    (sum_finpartition_peel m g (Finset.univ : Finset (Fin m)) (by simp)).symm

private theorem sum_finpartition_by_zero_block {n : ℕ} (f g : ℕ → ℕ) :
    (∑ P : Finpartition (Finset.univ : Finset (Fin (n + 1))),
        g (P.parts.card - 1) * ∏ b ∈ P.parts, f b.card) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * f (k + 1) *
        ∑ Q : Finpartition (Finset.univ : Finset (Fin (n - k))),
          g Q.parts.card * ∏ c ∈ Q.parts, f c.card := by
  simpa only [Nat.add_sub_cancel] using
    sum_finpartition_peel (f := f) (n + 1) (fun r => g (r - 1))
      (Finset.univ : Finset (Fin (n + 1))) (by simp)

/-! ### Labelled set `SET(A)` -/

/-- An element of the labelled set `SET(A)` of size `n`. -/
structure LSetElem (A : LabelledClass) (n : ℕ) where
  /-- Underlying partition of `Fin n` into nonempty blocks. -/
  part : Finpartition (Finset.univ : Finset (Fin n))
  /-- `A`-structure assigned to each block `b`. -/
  val : ∀ b : part.parts, A.carrier b.val.card

instance instFintypeLSetElem (A : LabelledClass) (n : ℕ) : Fintype (LSetElem A n) :=
  Fintype.ofEquiv
    (Σ P : Finpartition (Finset.univ : Finset (Fin n)), ∀ b : P.parts, A.carrier b.val.card)
    ⟨fun ⟨P, v⟩ => ⟨P, v⟩, fun x => ⟨x.part, x.val⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- Labelled set construction `SET(A)`: unordered partitions of `Fin n` into nonempty `A`-blocks
([FlajoletSedgewick2009, §II.2, printed p. 103]). Because `Finpartition` blocks are nonempty,
size-`0` elements of `A` are ignored (so `A.lset` coincides with `A.pos.lset`); the transfer
theorem `egf_lset` requires `A.count 0 = 0`. -/
@[expose] def lset (A : LabelledClass) : LabelledClass := ⟨LSetElem A, fun _ => inferInstance⟩

private theorem count_lset_eq_sum (A : LabelledClass) (n : ℕ) :
    A.lset.count n =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ b ∈ P.parts, A.count b.card := by
  dsimp only [count, lset, instFintypeLSetElem]
  rw [Fintype.ofEquiv_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun P _ =>
    Fintype.card_pi.trans (Finset.prod_coe_sort P.parts (fun b => A.count b.card))

/-- At size `0`, `SET(A)` has `1` element (the empty set of blocks). -/
@[simp, scoped grind =]
theorem count_lset_zero (A : LabelledClass) : A.lset.count 0 = 1 := by
  rw [count_lset_eq_sum, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, sum_finpartition_empty]
  simp

/-- Counting recurrence for `SET(A)`. -/
theorem count_lset_succ (A : LabelledClass) (n : ℕ) :
    A.lset.count (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * A.count (k + 1) * A.lset.count (n - k) := by
  rw [count_lset_eq_sum]
  simpa only [one_mul, count_lset_eq_sum] using
    sum_finpartition_by_zero_block (n := n) A.count (fun _ => 1)

/-- Differential equation for `SET(A)`: `d⁄dX (SET(A)) = d⁄dX (A) * SET(A)`. -/
theorem derivative_egf_lset (A : LabelledClass) :
    derivative (A.lset.egf R) = derivative (A.egf R) * A.lset.egf R := by
  rw [← derivative_egf_boxedProd]
  exact PowerSeries.ext fun n => by
    rw [coeff_derivative_egf, coeff_derivative_egf, count_lset_succ, count_boxedProd_succ]

private theorem eq_of_derivative_eq_mul {f₁ f₂ g : PowerSeries R}
    (h1 : derivative f₁ = g * f₁) (h2 : derivative f₂ = g * f₂)
    (hc : constantCoeff f₁ = constantCoeff f₂) : f₁ = f₂ := PowerSeries.ext fun n => by
  have : HasUniqueDiv R := .of_module_rat R
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hd : coeff n (derivative f₁) = coeff n (derivative f₂) := by
        rw [h1, h2, coeff_mul, coeff_mul]
        exact Finset.sum_congr rfl fun p hp => by
          rw [ih p.snd (by linarith [Finset.mem_antidiagonal.mp hp])]
      rw [coeff_derivative, coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul,
        mul_comm, ← nsmul_eq_mul] at hd
      exact (smul_right_inj (Nat.succ_ne_zero n)).mp hd

/-- **Set Transfer Theorem** ([FlajoletSedgewick2009, Theorem II.1, §II.2, printed p. 104]):
if `A.count 0 = 0`, then `A.lset.egf R = (exp R).subst (A.egf R)`. -/
theorem egf_lset {A : LabelledClass} (h0 : A.count 0 = 0) :
    A.lset.egf R = (exp R).subst (A.egf R) := by
  have hcA : constantCoeff (A.egf R) = 0 := by simp [h0]
  have hsub : HasSubst (A.egf R) := HasSubst.of_constantCoeff_zero' hcA
  refine eq_of_derivative_eq_mul (g := derivative (A.egf R)) (derivative_egf_lset A)
    (by rw [derivative_subst hsub, derivative_exp, mul_comm]) ?_
  rw [constantCoeff_egf, count_lset_zero, Nat.cast_one]
  exact ((constantCoeff_subst_of_constantCoeff_zero hcA _).trans
    (by rw [constantCoeff_exp, map_one])).symm

/-! ### Labelled sequence `SEQ(A)` -/

/-- An element of the labelled sequence `SEQ(A)` of size `n`. -/
structure LSeqElem (A : LabelledClass) (n : ℕ) where
  /-- Underlying partition of `Fin n` into nonempty blocks. -/
  part : Finpartition (Finset.univ : Finset (Fin n))
  /-- Linear ordering of the blocks of `part`. -/
  order : Fin part.parts.card ≃ part.parts
  /-- `A`-structure assigned to each block. -/
  val : ∀ b : part.parts, A.carrier b.val.card

instance instFintypeLSeqElem (A : LabelledClass) (n : ℕ) : Fintype (LSeqElem A n) :=
  Fintype.ofEquiv
    (Σ P : Finpartition (Finset.univ : Finset (Fin n)),
      (Fin P.parts.card ≃ P.parts) × (∀ b : P.parts, A.carrier b.val.card))
    ⟨fun ⟨P, ord, v⟩ => ⟨P, ord, v⟩, fun x => ⟨x.part, x.order, x.val⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-- Labelled sequence construction `SEQ(A)`: ordered partitions of `Fin n` into nonempty `A`-blocks
([FlajoletSedgewick2009, §II.2, printed p. 102]). Size-`0` elements of `A` are ignored because
partition blocks are nonempty; `one_sub_mul_egf_lseq` requires `A.count 0 = 0`. -/
@[expose] def lseq (A : LabelledClass) : LabelledClass := ⟨LSeqElem A, fun _ => inferInstance⟩

private theorem count_lseq_eq_sum (A : LabelledClass) (n : ℕ) :
    A.lseq.count n =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        P.parts.card.factorial * ∏ b ∈ P.parts, A.count b.card := by
  dsimp only [count, lseq, instFintypeLSeqElem]
  rw [Fintype.ofEquiv_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Fintype.card_prod, Fintype.card_pi,
    Finset.prod_coe_sort P.parts (fun b => Fintype.card (A.carrier b.card)),
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq
      (by simp : Fintype.card (Fin P.parts.card) = Fintype.card P.parts)).symm),
    Fintype.card_perm, Fintype.card_fin]

/-- At size `0`, `SEQ(A)` has `1` element (the empty sequence). -/
@[simp, scoped grind =]
theorem count_lseq_zero (A : LabelledClass) : A.lseq.count 0 = 1 := by
  rw [count_lseq_eq_sum, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, sum_finpartition_empty]
  simp

/-- Counting recurrence for `SEQ(A)` at size `n + 1`. -/
theorem count_lseq_succ (A : LabelledClass) (n : ℕ) :
    A.lseq.count (n + 1) = (A.pos.lprod A.lseq).count (n + 1) := by
  rw [count_lseq_eq_sum, count_lprod]
  have hsplit : ∀ P : Finpartition (Finset.univ : Finset (Fin (n + 1))),
      P.parts.card.factorial * (∏ b ∈ P.parts, A.count b.card) =
        ∑ B₀ : Finset (Fin (n + 1)), if B₀ ∈ P.parts then
          (P.parts.card - 1).factorial * ∏ b ∈ P.parts, A.count b.card else 0 := fun P => by
    obtain ⟨B, hB, _⟩ := P.exists_mem (Finset.mem_univ (0 : Fin (n + 1)))
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, ← mul_assoc, Nat.mul_factorial_pred (Finset.card_pos.mpr ⟨B, hB⟩).ne']
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hterm : ∀ B₀ : Finset (Fin (n + 1)),
      (∑ P : Finpartition (Finset.univ : Finset (Fin (n + 1))), if B₀ ∈ P.parts then
        (P.parts.card - 1).factorial * ∏ b ∈ P.parts, A.count b.card else 0) =
      A.pos.count B₀.card * A.lseq.count (n + 1 - B₀.card) := fun B₀ => by
    rw [← Finset.sum_filter]
    by_cases hne : B₀.Nonempty
    · rw [sum_finpartition_sdiff A.count Nat.factorial (Finset.subset_univ B₀) hne,
        sum_finpartition_eq_univ A.count Nat.factorial (Finset.univ \ B₀)
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ B₀), Finset.card_univ,
            Fintype.card_fin]), ← count_lseq_eq_sum]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
      rw [hm, count_pos_succ]
    · rcases Finset.not_nonempty_iff_eq_empty.mp hne with rfl
      simp [Finpartition.empty_notMem_parts]
  simp_rw [hterm]
  change (∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
    A.pos.count S.card * A.lseq.count (n + 1 - S.card)) = _
  rw [Finset.sum_powerset_apply_card (fun k => A.pos.count k * A.lseq.count (n + 1 - k)),
    Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_assoc]

/-- **Sequence Transfer Theorem** ([FlajoletSedgewick2009, Theorem II.1, §II.2, printed p. 104]):
if `A.count 0 = 0`, then `(1 - A.egf R) * A.lseq.egf R = 1`. -/
theorem one_sub_mul_egf_lseq {A : LabelledClass} (h0 : A.count 0 = 0) :
    (1 - A.egf R) * A.lseq.egf R = 1 := by
  have heq : A.lseq.egf R = 1 + A.egf R * A.lseq.egf R := by
    rw [show A.egf R = A.pos.egf R by rw [egf_pos, h0, Nat.cast_zero, map_zero, sub_zero],
      ← egf_epsilon, ← egf_lprod, ← egf_sum]
    refine egf_congr fun n => ?_
    cases n with
    | zero => simp [count_lprod]
    | succ n => simp [count_lseq_succ]
  linear_combination heq

/-! ### Labelled cycle `CYC(A)` -/

/-- An element of the labelled cycle `CYC(A)` of size `n`: a nonempty set partition of `Fin n`
with a transitive single-cycle permutation `next` on its blocks and an `A`-structure per block. -/
structure LCycElem (A : LabelledClass) (n : ℕ) where
  /-- Positivity of `n` (cycles have at least one block). -/
  pos : 0 < n
  /-- Underlying partition of `Fin n` into nonempty blocks. -/
  part : Finpartition (Finset.univ : Finset (Fin n))
  /-- Cyclic successor permutation on the blocks. -/
  next : Equiv.Perm part.parts
  /-- `next` acts transitively (forms a single cycle visiting every block). -/
  transitive : ∀ b₁ b₂ : part.parts, ∃ m : ℕ, (next ^ m) b₁ = b₂
  /-- `A`-structure assigned to each block. -/
  val : ∀ b : part.parts, A.carrier b.val.card

noncomputable instance instFintypeLCycElem (A : LabelledClass) (n : ℕ) :
    Fintype (LCycElem A n) :=
  open scoped Classical in
  Fintype.ofEquiv
    (Σ _ : PLift (0 < n),
      Σ P : Finpartition (Finset.univ : Finset (Fin n)),
        {σ : Equiv.Perm P.parts // ∀ b₁ b₂ : P.parts, ∃ m : ℕ, (σ ^ m) b₁ = b₂} ×
          (∀ b : P.parts, A.carrier b.val.card))
    ⟨fun ⟨⟨h⟩, ⟨P, ⟨σ, htr⟩, v⟩⟩ => ⟨h, P, σ, htr, v⟩,
      fun x => ⟨⟨x.pos⟩, ⟨x.part, ⟨x.next, x.transitive⟩, x.val⟩⟩,
      fun ⟨⟨_⟩, ⟨_, ⟨_, _⟩, _⟩⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩

/-- Labelled cycle construction `CYC(A)`: nonempty cyclic arrangements of `A`-labelled blocks
([FlajoletSedgewick2009, §II.2, printed p. 103]). Size-`0` elements of `A` are ignored because
partition blocks are nonempty; `egf_lcyc` requires `A.count 0 = 0`. -/
@[expose] noncomputable def lcyc (A : LabelledClass) : LabelledClass :=
  ⟨LCycElem A, fun _ => inferInstance⟩

/-- At size `0`, `CYC(A)` has `0` elements (cycles are nonempty). -/
@[simp, scoped grind =]
theorem count_lcyc_zero (A : LabelledClass) : A.lcyc.count 0 = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x => absurd x.pos (Nat.lt_irrefl 0)⟩

private theorem card_transitive_perm {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [DecidablePred fun σ : Equiv.Perm S => ∀ x y : S, ∃ m : ℕ, (σ ^ m) x = y] :
    Fintype.card {σ : Equiv.Perm S // ∀ x y : S, ∃ m : ℕ, (σ ^ m) x = y} =
      (Fintype.card S - 1).factorial := by
  classical
  by_cases h1 : Fintype.card S = 1
  · have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp h1.le
    rw [h1]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, fun x y => ⟨0, Subsingleton.elim x y⟩⟩,
      fun ⟨σ, _⟩ => Subtype.ext (Equiv.ext fun x => Subsingleton.elim _ _)⟩
  · have h2 : 2 ≤ Fintype.card S := by
      have := Fintype.card_pos (α := S)
      omega
    have hiff : ∀ σ : Equiv.Perm S,
        (∀ x y : S, ∃ m : ℕ, (σ ^ m) x = y) ↔ σ.cycleType = {Fintype.card S} := fun σ => by
      constructor
      · intro htr
        have hmov : ∀ x : S, σ x ≠ x := fun x hx => by
          obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card h2 x
          obtain ⟨m, hm⟩ := htr x y
          have hfix : ∀ k, (σ ^ k) x = x := fun k => by
            induction k with
            | zero => rfl
            | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
          exact hy (hm.symm.trans (hfix m))
        have hcyc : σ.IsCycle := ⟨Classical.arbitrary S, hmov _, fun y _ => by
          obtain ⟨m, hm⟩ := htr _ y
          exact ⟨(m : ℤ), by simpa using hm⟩⟩
        have hsupp : σ.supportFinset = Finset.univ :=
          Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_supportFinset_iff.mpr (hmov x)
        rw [hcyc.cycleType, hsupp, Finset.card_univ]
      · intro hc
        have hcyc : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [hc])
        have hsupp : σ.supportFinset = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [← Equiv.Perm.sum_cycleType, hc, Multiset.sum_singleton])
        intro x y
        have hx : σ x ≠ x := Equiv.Perm.mem_supportFinset_iff.mp (by simp [hsupp])
        have hy : σ y ≠ y := Equiv.Perm.mem_supportFinset_iff.mp (by simp [hsupp])
        exact (hcyc.sameCycle hx hy).exists_nat_pow_eq
    rw [Fintype.card_subtype, Finset.filter_congr fun σ _ => hiff σ,
      Equiv.Perm.card_of_cycleType_singleton h2 le_rfl, Nat.choose_self, mul_one]

/-- Counting recurrence for `CYC(A)`. -/
theorem count_lcyc_succ (A : LabelledClass) (n : ℕ) :
    A.lcyc.count (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * A.count (k + 1) * A.lseq.count (n - k) := by
  classical
  have : Unique (PLift (0 < n + 1)) := ⟨⟨⟨Nat.succ_pos n⟩⟩, fun _ => rfl⟩
  conv_lhs => dsimp only [count, lcyc, instFintypeLCycElem]
  rw [Fintype.ofEquiv_card, Fintype.card_sigma, Fintype.sum_unique, Fintype.card_sigma]
  calc _ = ∑ P : Finpartition (Finset.univ : Finset (Fin (n + 1))),
        (P.parts.card - 1).factorial * ∏ b ∈ P.parts, A.count b.card :=
      Finset.sum_congr rfl fun P _ => by
        obtain ⟨B₀, hB₀, _⟩ := P.exists_mem (Finset.mem_univ (0 : Fin (n + 1)))
        have : Nonempty P.parts := ⟨⟨B₀, hB₀⟩⟩
        rw [Fintype.card_prod, card_transitive_perm, Fintype.card_coe, Fintype.card_pi,
          Finset.prod_coe_sort P.parts (fun b => Fintype.card (A.carrier b.card))]
        rfl
    _ = _ := by
      simpa only [count_lseq_eq_sum] using
        sum_finpartition_by_zero_block (n := n) A.count Nat.factorial

/-- Derivative of `CYC(A)`'s EGF equals `d⁄dX (A.egf R) * A.lseq.egf R`. -/
theorem derivative_egf_lcyc (A : LabelledClass) :
    derivative (A.lcyc.egf R) = derivative (A.egf R) * A.lseq.egf R := by
  rw [← derivative_egf_boxedProd]
  exact PowerSeries.ext fun n => by
    rw [coeff_derivative_egf, coeff_derivative_egf, count_lcyc_succ, count_boxedProd_succ]

/-- Differential equation for `CYC(A)`: `(1 - A.egf R) * d⁄dX (A.lcyc.egf R) = d⁄dX (A.egf R)`. -/
theorem one_sub_mul_derivative_egf_lcyc {A : LabelledClass} (h0 : A.count 0 = 0) :
    (1 - A.egf R) * derivative (A.lcyc.egf R) = derivative (A.egf R) := by
  rw [derivative_egf_lcyc, mul_left_comm, one_sub_mul_egf_lseq h0, mul_one]

/-- **Cycle Transfer Theorem** ([FlajoletSedgewick2009, Theorem II.1, §II.2, printed p. 104]):
`A.lcyc.egf R = -((log R).subst (-A.egf R))` if `A.count 0 = 0`. -/
theorem egf_lcyc {A : LabelledClass} (h0 : A.count 0 = 0) :
    A.lcyc.egf R = -((log R).subst (-A.egf R)) := by
  have : HasUniqueDiv R := .of_module_rat R
  have hf : constantCoeff (1 - A.egf R) = 1 := by simp [h0]
  have hlogOf : (log R).subst (-A.egf R) = logOf (1 - A.egf R) := by
    rw [logOf_eq, show (1 - A.egf R) - 1 = -A.egf R by ring]
  rw [hlogOf]
  refine derivative.ext ?_ ?_
  · apply (isUnit_one_sub (by simp [h0] : constantCoeff (A.egf R) = 0)).mul_left_cancel
    have hlog := Cslib.ForMathlib.PowerSeries.derivative_logOf hf
    rw [map_sub, derivative_one, zero_sub] at hlog
    rw [one_sub_mul_derivative_egf_lcyc h0, map_neg]
    linear_combination hlog
  · rw [constantCoeff_egf, count_lcyc_zero, Nat.cast_zero, map_neg, constantCoeff_logOf hf,
      neg_zero]

/-! ### Verified classical labelled families -/

/-- Permutations of `Fin n` as a labelled combinatorial class. -/
@[expose] def perms : LabelledClass := ⟨fun n => Equiv.Perm (Fin n), fun _ => inferInstance⟩

/-- There are `n!` permutations of `Fin n`
([FlajoletSedgewick2009, Example II.2, §II.1, printed pp. 98–99]). -/
@[simp, scoped grind =]
theorem count_perms (n : ℕ) : perms.count n = n.factorial :=
  Fintype.card_perm.trans (congrArg Nat.factorial (Fintype.card_fin n))

/-- Fundamental EGF identity for permutations
([FlajoletSedgewick2009, Example II.2, §II.1, printed pp. 98–99]): `(1 - X) * perms.egf R = 1`. -/
theorem one_sub_X_mul_egf_perms : (1 - X) * perms.egf R = 1 := by
  have hmk : perms.egf R = PowerSeries.mk 1 := PowerSeries.ext fun n => by
    rw [coeff_egf, count_perms, coeff_mk, Pi.one_apply,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [hmk, mul_comm, mk_one_mul_one_sub_eq_one]

/-- Permutations as labelled sequences of atoms (`P ≅ SEQ(Z)`). -/
theorem egf_lseq_atom : atom.lseq.egf R = perms.egf R :=
  (isUnit_one_sub constantCoeff_X).mul_left_cancel <| by
    rw [one_sub_X_mul_egf_perms, ← egf_atom, one_sub_mul_egf_lseq (by simp)]

/-- Permutations as sets of cycles (`P ≅ SET(CYC(Z))`). -/
theorem egf_lset_lcyc_atom : atom.lcyc.lset.egf R = perms.egf R := by
  have : HasUniqueDiv R := .of_module_rat R
  apply (isUnit_one_sub constantCoeff_X).mul_left_cancel
  rw [one_sub_X_mul_egf_perms]
  have hcyc : (1 - X) * derivative (atom.lcyc.egf R) = 1 := by
    simpa only [egf_atom, derivative_X] using
      one_sub_mul_derivative_egf_lcyc (R := R) (A := atom) (by simp)
  refine derivative.ext ?_ (by simp)
  rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, zero_sub, derivative_egf_lset,
    smul_eq_mul, smul_eq_mul]
  linear_combination atom.lcyc.lset.egf R * hcyc

/-- Derangements of `Fin n` (fixed-point-free permutations) as a labelled combinatorial class. -/
@[expose] def derangements : LabelledClass :=
  ⟨fun n => _root_.derangements (Fin n), fun _ => inferInstance⟩

/-- `derangements.count n` equals Mathlib's `numDerangements n`. -/
@[simp, scoped grind =]
theorem count_derangements (n : ℕ) : derangements.count n = numDerangements n :=
  card_derangements_fin_eq_numDerangements

/-- **Derangements EGF Transfer Theorem** (`r = 1` case of
[FlajoletSedgewick2009, Example II.14, §II.4, Eq. (42) and Figure II.8, printed pp. 122–123]):
`derangements.egf R * (1 - X) = (exp R).subst (-X)`. -/
theorem egf_derangements_mul_one_sub :
    derangements.egf R * (1 - X) = (exp R).subst (-X) := by
  rw [show (exp R).subst (-X) = rescale (-1 : R) (exp R) by rw [rescale_eq_subst, neg_one_smul]]
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [coeff_rescale]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_egf, coeff_egf, count_derangements,
      count_derangements, coeff_rescale, coeff_exp, ← map_sub,
      show (-1 : R) ^ (n + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1)) by simp, ← map_mul]
    refine congrArg (algebraMap ℚ R) ?_
    have hrec : (numDerangements (n + 1) : ℚ) =
        ((n : ℚ) + 1) * (numDerangements n : ℚ) - (-1 : ℚ) ^ n := by
      exact_mod_cast numDerangements_succ n
    have : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hrec, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    field_simp
    ring

/-- Set partitions of `Fin n`, constructed symbolically as `SET(SET_{≥1}(Z))`. -/
@[expose] def setPartitions : LabelledClass := atom.lset.pos.lset

private theorem count_lset_atom (n : ℕ) : atom.lset.count n = 1 := by
  have h := congrArg (coeff n)
    (show atom.lset.egf ℚ = exp ℚ by rw [egf_lset (by simp), egf_atom, X_subst])
  rw [coeff_egf, coeff_exp] at h
  exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp h

private theorem egf_pos_lset_atom : atom.lset.pos.egf R = exp R - 1 := by
  rw [egf_pos, egf_lset (by simp), egf_atom, X_subst, count_lset_zero, Nat.cast_one, map_one]

/-- `setPartitions.count n` equals Mathlib's `n`-th Bell number `Nat.bell n`. -/
@[simp, scoped grind =]
theorem count_setPartitions (n : ℕ) : setPartitions.count n = Nat.bell n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [setPartitions]
    | succ n =>
      rw [setPartitions, count_lset_succ, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [count_pos_succ, count_lset_atom, mul_one]
      exact congrArg (n.choose k * ·) (ih (n - k) (by omega))

/-- **Bell EGF Theorem** ([FlajoletSedgewick2009, §II.3, Eq. (15) and Figure II.3,
printed pp. 107, 109]): `setPartitions.egf R = (exp R).subst (exp R - 1)`. -/
theorem egf_setPartitions : setPartitions.egf R = (exp R).subst (exp R - 1) := by
  rw [setPartitions, egf_lset (by simp), egf_pos_lset_atom]

/-- Surjections (ordered set partitions of `Fin n`), constructed as `SEQ(SET_{≥1}(Z))`. -/
@[expose] def surjections : LabelledClass := atom.lset.pos.lseq

/-- Counting formula for surjections (ordered Bell / Fubini numbers):
`surjections.count n = ∑_{k=0}^n k! · S(n, k)`, where each summand counts surjections
`Fin n → Fin k` (`StirlingBellBernoulli.card_surjective_eq_factorial_mul_stirlingSecond`). -/
theorem count_surjections (n : ℕ) :
    surjections.count n =
      ∑ k ∈ Finset.range (n + 1), k.factorial * Nat.stirlingSecond n k := by
  rw [surjections, count_lseq_eq_sum]
  have hprod : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      (∏ b ∈ P.parts, atom.lset.pos.count b.card) = 1 := fun P =>
    Finset.prod_eq_one fun b hb => by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (Finset.card_pos.mpr (P.nonempty_of_mem_parts hb)).ne'
      rw [hm, count_pos_succ, count_lset_atom]
  simp_rw [hprod, mul_one]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : Finpartition _ => P.parts.card)
    (t := Finset.range (n + 1)) fun P _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using P.card_parts_le_card))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun P hP => congrArg Nat.factorial (Finset.mem_filter.mp hP).right,
    Finset.sum_const, smul_eq_mul, mul_comm,
    StirlingBellBernoulli.card_finpartition_eq_stirlingSecond]

/-- **Surjections EGF Theorem** ([FlajoletSedgewick2009, §II.3, Eq. (15) and Figure II.3,
printed pp. 107, 109]): `(2 - exp(X)) * surjections.egf R = 1`. -/
theorem two_sub_exp_mul_egf_surjections : (2 - exp R) * surjections.egf R = 1 := by
  have h := one_sub_mul_egf_lseq (R := R) (A := atom.lset.pos) (by simp)
  rw [egf_pos_lset_atom] at h
  rw [surjections]
  linear_combination h

/-- A Cayley labelled rooted tree on `Fin n`: a tree `tree : SimpleGraph (Fin n)` with root. -/
structure CayleyTreeElem (n : ℕ) where
  /-- The underlying simple graph on `Fin n`. -/
  tree : SimpleGraph (Fin n)
  /-- Proof that `tree` is a tree (connected and acyclic). -/
  isTree : tree.IsTree
  /-- Distinguished root vertex. -/
  root : Fin n

noncomputable instance instFintypeCayleyTreeElem (n : ℕ) : Fintype (CayleyTreeElem n) :=
  open scoped Classical in
  Fintype.ofEquiv ({T : SimpleGraph (Fin n) // T.IsTree} × Fin n)
    ⟨fun ⟨⟨T, hT⟩, r⟩ => ⟨T, hT, r⟩, fun x => (⟨x.tree, x.isTree⟩, x.root),
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-- Cayley labelled rooted trees as a labelled combinatorial class. -/
@[expose] noncomputable def cayleyTrees : LabelledClass := ⟨CayleyTreeElem, fun _ => inferInstance⟩

/-- There are no rooted trees on `0` vertices. -/
@[simp, scoped grind =]
theorem count_cayleyTrees_zero : cayleyTrees.count 0 = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x => x.root.elim0⟩

/-- **Cayley's Formula for Labelled Rooted Trees** (via Prüfer's bijection; unconstrained
`Ω = ℤ_{≥0}` case of [FlajoletSedgewick2009, Proposition II.5 and Note II.17, §II.5, Eq. (46),
printed pp. 127–128]): for all `1 ≤ n`, `cayleyTrees.count n = n ^ (n - 1)`. -/
theorem count_cayleyTrees {n : ℕ} (hn : 1 ≤ n) : cayleyTrees.count n = n ^ (n - 1) := by
  classical
  dsimp only [count, cayleyTrees, instFintypeCayleyTreeElem]
  rw [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_fin]
  rcases n with _ | _ | m
  · omega
  · have h1 : Fintype.card {T : SimpleGraph (Fin 1) // T.IsTree} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨⊥, ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩,
        fun _ p hp => by cases p with | nil => exact hp.ne_nil rfl | cons h _ => exact h.elim⟩⟩,
        fun ⟨T, _⟩ => Subtype.ext (SimpleGraph.ext (funext fun u => funext fun v => by
          simp [Subsingleton.elim u v]))⟩
    simp [h1]
  · rw [Fintype.card_congr (ChaikenAndPrufer.pruferEquiv m), Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, show m + 2 - 1 = m + 1 by omega, pow_succ]

end LabelledClass

/-- **Abel's Polynomial Identity**:
`∑_{k=0}^n C(n+1, k+1) (k+1)^k (X - (k+1))^(n-k) = (n+1) X^n` in `ℤ[X]`. -/
theorem abel_binomial_poly (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((((n + 1).choose (k + 1) * (k + 1) ^ k) : ℕ) : ℤ) *
          (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℤ)) ^ (n - k)) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hderiv : Polynomial.derivative (∑ k ∈ Finset.range (m + 2),
          Polynomial.C ((((m + 2).choose (k + 1) * (k + 1) ^ k) : ℕ) : ℤ) *
            (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℤ)) ^ (m + 1 - k)) =
        Polynomial.derivative (Polynomial.C ((m + 2 : ℕ) : ℤ) * Polynomial.X ^ (m + 1)) := by
      rw [map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C,
        add_zero, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        ← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = (m - k) + 1 by omega, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow, map_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc,
        ← Polynomial.C_mul]
      have hch := Nat.add_one_mul_choose_eq (m + 1) (m - k)
      rw [show m - k = m + 1 - (k + 1) by omega, Nat.choose_symm (by omega : k + 1 ≤ m + 1),
        show m + 1 - (k + 1) + 1 = m + 2 - (k + 1) by omega,
        Nat.choose_symm (by omega : k + 1 ≤ m + 2),
        show m + 2 - (k + 1) = m - k + 1 by omega] at hch
      have hchZ : ((m + 2 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ) =
          ((m + 2).choose (k + 1) : ℤ) * ((m - k + 1 : ℕ) : ℤ) := by exact_mod_cast hch
      refine congrArg (· * _) (congrArg Polynomial.C ?_)
      push_cast at hchZ ⊢
      linear_combination ((k : ℤ) + 1) ^ k * (-hchZ)
    have heval0 : (Polynomial.evalRingHom (0 : ℤ)) (∑ k ∈ Finset.range (m + 2),
        Polynomial.C ((((m + 2).choose (k + 1) * (k + 1) ^ k) : ℕ) : ℤ) *
          (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℤ)) ^ (m + 1 - k)) = 0 := by
      have h0 :=
        StirlingBellBernoulli.factorial_mul_stirlingSecond_eq_alternating_sum (m + 1) (m + 2)
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _), mul_zero, Nat.cast_zero,
        Finset.sum_range_succ', Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), mul_zero,
        add_zero] at h0
      rw [map_sum]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans h0.symm
      have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, zero_sub, Nat.succ_sub_succ]
      rw [neg_eq_neg_one_mul, mul_pow]
      push_cast
      rw [mul_assoc, mul_left_comm (((k : ℤ) + 1) ^ k), ← pow_add, Nat.add_sub_of_le hkm]
      ring
    ext r
    cases r with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coe_evalRingHom, heval0]
      simp
    | succ r =>
      have hr := congrArg (fun p => p.coeff r) hderiv
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hr
      exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero r) hr

namespace LabelledClass

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Cayley tree ODE: `X * T' = T * (1 + X * T')` for `T = cayleyTrees.egf R`. -/
private theorem X_mul_derivative_egf_cayleyTrees :
    X * derivative (cayleyTrees.egf R) =
      cayleyTrees.egf R * (1 + X * derivative (cayleyTrees.egf R)) := by
  have h1Xdt : 1 + X * derivative (cayleyTrees.egf R) =
      PowerSeries.mk fun m => algebraMap ℚ R (((m ^ m : ℕ) : ℚ) / (m.factorial : ℚ)) :=
    PowerSeries.ext fun
      | 0 => by simp
      | m + 1 => by
        rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add, coeff_succ_X_mul,
          coeff_derivative_egf, count_cayleyTrees (Nat.succ_pos m), Nat.succ_sub_one, coeff_mk,
          Nat.factorial_succ, pow_succ', Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
  exact PowerSeries.ext fun
    | 0 => by simp
    | n + 1 => by
      have hlhs := congrArg (coeff (n + 1)) h1Xdt
      simp only [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_mk] at hlhs
      rw [hlhs, h1Xdt, egf, coeff_egfSeq_mul]
      congr 2
      refine congrArg Nat.cast (Nat.cast_injective (R := ℤ) ?_)
      have heval := congrArg (Polynomial.evalRingHom ((n + 1 : ℕ) : ℤ)) (abel_binomial_poly n)
      rw [map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, ← pow_succ'] at heval
      rw [Finset.sum_range_succ', count_cayleyTrees_zero, mul_zero, zero_mul, add_zero,
        Nat.cast_pow, ← heval, Nat.cast_sum]
      refine (Finset.sum_congr rfl fun k hk => ?_).symm
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, count_cayleyTrees (Nat.succ_pos k), Nat.succ_sub_succ, Nat.sub_zero,
        show ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = ((n - k : ℕ) : ℤ) by omega]
      push_cast
      ring

/-- **Cayley Tree Functional Equation** (unconstrained `Ω = ℤ_{≥0}` case of
[FlajoletSedgewick2009, Proposition II.5, §II.5, Eqs. (44)–(45), printed pp. 127–128]):
`T = X * (exp R).subst T` for `T = cayleyTrees.egf R`. -/
theorem egf_cayleyTrees : cayleyTrees.egf R = X * (exp R).subst (cayleyTrees.egf R) := by
  have : HasUniqueDiv R := .of_module_rat R
  set T : PowerSeries R := cayleyTrees.egf R
  have hcT : constantCoeff T = 0 := by simp [T]
  have hcTN : constantCoeff (-T) = 0 := by simp [hcT]
  have hsubN : HasSubst (-T) := HasSubst.of_constantCoeff_zero' hcTN
  have hce (S : PowerSeries R) (hS : constantCoeff S = 0) :
      constantCoeff ((exp R).subst S) = 1 :=
    (constantCoeff_subst_of_constantCoeff_zero hS _).trans (by rw [constantCoeff_exp, map_one])
  have hexp_inv : (exp R).subst (-T) * (exp R).subst T = 1 :=
    derivative.ext (by
      rw [Derivation.leibniz, derivative_subst (HasSubst.of_constantCoeff_zero' hcT),
        derivative_subst hsubN, derivative_exp, map_neg, derivative_one, smul_eq_mul, smul_eq_mul]
      ring) (by rw [map_mul, hce _ hcTN, hce _ hcT, mul_one, map_one])
  set H : PowerSeries R := T * (exp R).subst (-T)
  have hXH : X * derivative H = H := by
    rw [show H = T * (exp R).subst (-T) from rfl, Derivation.leibniz, derivative_subst hsubN,
      derivative_exp, map_neg, smul_eq_mul, smul_eq_mul]
    linear_combination (exp R).subst (-T) * (X_mul_derivative_egf_cayleyTrees (R := R))
  have hHX : H = X := PowerSeries.ext fun
    | 0 => by simp [H, hcT]
    | 1 => by
      simp [H, T, coeff_mul, Finset.Nat.sum_antidiagonal_succ, hce _ hcTN, count_cayleyTrees le_rfl]
    | n + 2 => by
      have hc := congrArg (coeff (n + 2)) hXH
      rw [coeff_succ_X_mul, coeff_derivative] at hc
      have h0 : (n + 1) • coeff (n + 2) H = 0 := by
        rw [nsmul_eq_mul]
        linear_combination hc
      rw [coeff_X, ite_eq_right (by omega)]
      exact (smul_right_inj (Nat.succ_ne_zero n)).mp (h0.trans (smul_zero _).symm)
  rw [← hHX, mul_assoc, hexp_inv, mul_one]

/-! ### Inline structural and boundary checks -/

private example : (atom.lprod atom).count 2 = 2 ∧ (atom.boxedProd atom).count 2 = 1 ∧
    epsilon.lset.count 1 = 0 ∧ surjections.count 3 = 13 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_lprod]
    simp [Finset.sum_range_succ]
  · rw [count_boxedProd_succ]
    simp [Finset.sum_range_succ]
  · rw [count_lset_succ]
    simp
  · rw [count_surjections]
    decide

end LabelledClass

end Cslib.Combinatorics.Analytic
