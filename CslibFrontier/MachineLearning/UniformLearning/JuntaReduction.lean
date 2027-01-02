/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.PropertyTesting.Boolean.JuntaAndDictatorPincer
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing exact `k`-junta learning to relevant-coordinate finding

Formalizes [O'Donnell, Lemma 6.37, p. 156][ODonnell2014] and its three-part proof outline in
[O'Donnell, Exercise 6.31(a)–(c), pp. 167–168][ODonnell2014]. Native multi-tape Turing machine
(`ComputableInOWithOutput`) bounds for these routines live in
`CslibFrontier.MachineLearning.UniformLearning.JuntaReductionTime`.

1. **Constant testing (Exercise 6.31(a)):** `constTest` checks whether all labels in a batch of
   `m₀` examples agree. On constant functions (`1 ≤ m₀`), it returns the exact constant value with
   probability `1` (`constTest_of_const`); on any nonconstant `k`-junta, it mistakenly reports a
   constant with probability at most `2 * exp (-m₀ / 2 ^ k)` (`constTest_nonconst_failure_le`).
2. **Subcube restriction sampling (Exercise 6.31(b)):** Given a set `P` of fixed relevant
   coordinates (`#P ≤ k`) and values `z`, `dropCoords P` projects the subcube
   `{x | ∀ i ∈ P, x i = z i}` bijectively onto `BitString (n - #P)`, producing exact i.i.d.
   uniform examples of the `(k - #P)`-junta `subcubeRestrict P z f` (`subcubeRestrict_isJunta`,
   `uniform_hitsList_bad_le`), with insufficient-hit probability at most
   `exp (-N_draw / (2 * 4 ^ k))` whenever `2 * 2 ^ k * M ≤ N_draw` (`uniform_card_hits_lt_le`).
3. **Decision-tree reduction (Lemma 6.37 / Exercise 6.31(c)):** Given any relevant-coordinate finder
   `find` succeeding on nonconstant `k'`-juntas (`1 ≤ k' ≤ k`) with failure probability at most
   `δ / (3 * 2 ^ (k + 1))`, `juntaTreeLearner` builds a depth-`≤ k` decision tree using disjoint
   sample blocks at the `2 ^ (k + 1) - 1` heap-indexed tree positions, achieving exact `0`-error
   learning (`juntaTreeLearner_learns`). The breadth-first streaming implementation
   `juntaTreeNodes` produces the exact same tree (`decodeHeapTree_juntaTreeNodes_eq`).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.juntaClass`: the concept class of `k`-juntas on
  `BitString n`.
* `Cslib.MachineLearning.UniformLearning.IsRelevant`: relevant-coordinate predicate.
* `Cslib.MachineLearning.UniformLearning.freeIdxEquiv`, `.dropCoords`, `.liftCoords`,
  `.subcubeRestrict`: subcube projection and coordinate-dropping restriction.
* `Cslib.MachineLearning.UniformLearning.constTest`: constant-function tester (Exercise 6.31(a)).
* `Cslib.MachineLearning.UniformLearning.filterRestriction`: subcube example filter
  (Exercise 6.31(b)).
* `Cslib.MachineLearning.UniformLearning.juntaTreeNodes`, `.decodeHeapTree`,
  `.juntaTreeLearner`: heap-encoded breadth-first decision-tree learner (Lemma 6.37).

## Main results

* `Cslib.MachineLearning.UniformLearning.constTest_of_const`,
  `.constTest_nonconst_failure_le`: Exercise 6.31(a).
* `Cslib.MachineLearning.UniformLearning.subcubeRestrict_isJunta`,
  `.isRelevant_lift_of_subcubeRestrict`, `.uniform_hitsList_bad_le`,
  `.uniform_card_hits_lt_le`: Exercise 6.31(b).
* `Cslib.MachineLearning.UniformLearning.juntaTreeLearner_learns`,
  `.decodeHeapTree_juntaTreeNodes_eq`: Lemma 6.37 and Exercise 6.31(c).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, §6.6, Lemma 6.37 and Exercise 6.31,
  pp. 156, 167–168][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM
open Complexity.XORSAT
open scoped BigOperators Complexity.XORSAT.Dense

/-! ### Section 1: Juntas, relevant coordinates, and subcube restriction -/

section JuntaSubcube

/-- The concept class of `k`-juntas on `BitString n`. -/
@[expose] def juntaClass (n k : ℕ) : ConceptClass (BitString n) Bool :=
  {f | IsJunta k f}

/-- Coordinate `i : Fin n` is **relevant** to `f : BitString n → Bool` if flipping bit `i`
changes the value of `f` on at least one input [O'Donnell, Definition 2.18][ODonnell2014]. -/
@[expose] def IsRelevant {n : ℕ} (f : BitString n → Bool) (i : Fin n) : Prop :=
  ∃ x : BitString n, f (Function.update x i (!x i)) ≠ f x

/-- If `f` depends only on `J`, every relevant coordinate belongs to `J`. -/
theorem mem_of_isRelevant_of_dependsOn {n : ℕ} {f : BitString n → Bool} {J : Finset (Fin n)}
    (hdep : DependsOn f (J : Set (Fin n))) {i : Fin n} (hi : IsRelevant f i) : i ∈ J := by
  by_contra hnot
  obtain ⟨x, hx⟩ := hi
  apply hx
  apply hdep
  intro j hj
  have hne : j ≠ i := fun h => hnot (h ▸ Finset.mem_coe.mp hj)
  exact Function.update_of_ne hne (!x i) x

/-- A `0`-junta is constant. -/
theorem isConst_of_isJunta_zero {n : ℕ} {f : BitString n → Bool} (hf : IsJunta 0 f) :
    ∃ b : Bool, ∀ x, f x = b := by
  obtain ⟨J, hJ, hdep⟩ := hf
  have hJe : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
  refine ⟨f (fun _ => false), fun x => hdep fun j hj => ?_⟩
  simp [hJe] at hj

/-- Canonical order-preserving bijection from `Fin (n - #P)` to the free coordinates
`{i // i ∉ P}`. -/
@[expose] noncomputable def freeIdxEquiv {n : ℕ} (P : Finset (Fin n)) :
    Fin (n - #P) ≃ {i : Fin n // i ∉ P} :=
  have hcard : #(Pᶜ) = n - #P := by rw [Finset.card_compl, Fintype.card_fin]
  { toFun := fun j =>
      ⟨Pᶜ.orderEmbOfFin hcard j, Finset.mem_compl.mp (Pᶜ.orderEmbOfFin_mem hcard j)⟩
    invFun := fun i =>
      (Pᶜ.orderIsoOfFin hcard).symm ⟨i.val, Finset.mem_compl.mpr i.property⟩
    left_inv := fun j => by
      exact (Pᶜ.orderIsoOfFin hcard).symm_apply_apply j
    right_inv := fun i => by
      apply Subtype.ext
      exact congrArg (fun x : {x : Fin n // x ∈ Pᶜ} => x.val)
        ((Pᶜ.orderIsoOfFin hcard).apply_symm_apply ⟨i.val, Finset.mem_compl.mpr i.property⟩) }

/-- Project `x : BitString n` onto the `n - #P` free coordinates outside `P`. -/
@[expose] noncomputable def dropCoords {n : ℕ} (P : Finset (Fin n)) (x : BitString n) :
    BitString (n - #P) :=
  fun j => x (freeIdxEquiv P j).val

/-- Lift `y : BitString (n - #P)` back to `BitString n` by setting coordinates in `P` to `z`. -/
@[expose] noncomputable def liftCoords {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (y : BitString (n - #P)) : BitString n :=
  fun i => if h : i ∈ P then z i else y ((freeIdxEquiv P).symm ⟨i, h⟩)

/-- Subcube restriction of `f : BitString n → Bool` fixing coordinates in `P` to `z` and
dropping them to obtain a function on `BitString (n - #P)`. -/
@[expose] noncomputable def subcubeRestrict {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (f : BitString n → Bool) : BitString (n - #P) → Bool :=
  fun y => f (liftCoords P z y)

/-- Dropping coordinates in `P` after lifting a restricted input recovers the input. -/
@[simp] theorem dropCoords_liftCoords {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (y : BitString (n - #P)) :
    dropCoords P (liftCoords P z y) = y := by
  funext j
  simp [dropCoords, liftCoords, (freeIdxEquiv P j).property]

/-- Lifting the projection of an input that agrees with `z` on `P` recovers the input. -/
theorem liftCoords_dropCoords {n : ℕ} {P : Finset (Fin n)} {z x : BitString n}
    (hx : ∀ i ∈ P, x i = z i) :
    liftCoords P z (dropCoords P x) = x := by
  funext i
  by_cases hi : i ∈ P
  · simp [liftCoords, hi, hx i hi]
  · simp [liftCoords, dropCoords, hi]

/-- On fixed coordinates `i ∈ P`, `liftCoords P z y` equals `z i`. -/
theorem liftCoords_mem {n : ℕ} (P : Finset (Fin n)) (z : BitString n) (y : BitString (n - #P))
    {i : Fin n} (hi : i ∈ P) :
    liftCoords P z y i = z i := by
  simp [liftCoords, hi]

/-- Updating a free coordinate in `y` updates the corresponding coordinate of `liftCoords P z y`. -/
theorem liftCoords_update {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (y : BitString (n - #P)) (j : Fin (n - #P)) (b : Bool) :
    liftCoords P z (Function.update y j b) =
      Function.update (liftCoords P z y) (freeIdxEquiv P j).val b := by
  funext i
  by_cases hi : i ∈ P
  · have hne : i ≠ (freeIdxEquiv P j).val := fun h => (freeIdxEquiv P j).property (h ▸ hi)
    simp [liftCoords, hi, hne]
  · by_cases hij : i = (freeIdxEquiv P j).val
    · subst hij
      simp [liftCoords, (freeIdxEquiv P j).property]
    · have hne' : (freeIdxEquiv P).symm ⟨i, hi⟩ ≠ j := by
        intro h
        apply hij
        have := congrArg (fun u => (freeIdxEquiv P u).val) h
        simpa using this
      simp [liftCoords, hi, hij, hne']

/-- Restricting a `k`-junta on a set `P` of relevant coordinates yields a `(k - #P)`-junta
on `BitString (n - #P)` (and `#P ≤ k`). -/
theorem subcubeRestrict_isJunta {n k : ℕ} {f : BitString n → Bool} (hf : IsJunta k f)
    {P : Finset (Fin n)} (hP : ∀ i ∈ P, IsRelevant f i) (z : BitString n) :
    #P ≤ k ∧ IsJunta (k - #P) (subcubeRestrict P z f) := by
  obtain ⟨J, hJ, hdep⟩ := hf
  have hPJ : P ⊆ J := fun i hi => mem_of_isRelevant_of_dependsOn hdep (hP i hi)
  have hcardP : #P ≤ k := (Finset.card_le_card hPJ).trans hJ
  refine ⟨hcardP, ?_⟩
  let J' : Finset (Fin (n - #P)) := Finset.univ.filter fun j => (freeIdxEquiv P j).val ∈ J \ P
  have hcardJ' : #J' ≤ k - #P := by
    have hinj : Set.InjOn (fun j : Fin (n - #P) => (freeIdxEquiv P j).val) (J' : Set _) :=
      fun a _ b _ h => (freeIdxEquiv P).injective (Subtype.ext h)
    have hsub : J'.image (fun j => (freeIdxEquiv P j).val) ⊆ J \ P := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    have hle : #J' ≤ #(J \ P) := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hPJ] at hle
    omega
  refine ⟨J', hcardJ', fun y₁ y₂ hy => ?_⟩
  apply hdep
  intro i hi
  by_cases hiP : i ∈ P
  · simp [liftCoords, hiP]
  · simp only [liftCoords, hiP, ↓reduceDIte]
    apply hy
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hi, hiP⟩

/-- Any coordinate relevant to `subcubeRestrict P z f` lifts to a relevant coordinate of `f`
outside `P`. -/
theorem isRelevant_lift_of_subcubeRestrict {n : ℕ} {P : Finset (Fin n)} {z : BitString n}
    {f : BitString n → Bool} {j : Fin (n - #P)}
    (hj : IsRelevant (subcubeRestrict P z f) j) :
    IsRelevant f (freeIdxEquiv P j).val ∧ (freeIdxEquiv P j).val ∉ P := by
  refine ⟨?_, (freeIdxEquiv P j).property⟩
  obtain ⟨y, hy⟩ := hj
  refine ⟨liftCoords P z y, ?_⟩
  have hbit : liftCoords P z y (freeIdxEquiv P j).val = y j := by
    simp [liftCoords, (freeIdxEquiv P j).property]
  rw [hbit, ← liftCoords_update]
  exact hy

end JuntaSubcube

/-! ### Section 2: Exercise 6.31(a) — Constant-function testing -/

section ConstTest

/-- Constant-function tester on a list of labeled rows: returns `some b` if the list is nonempty
and every row has label `b`, and `none` otherwise [O'Donnell, Exercise 6.31(a)][ODonnell2014]. -/
@[expose] def constTest (rows : Dense.System) : Option Bool :=
  match rows with
  | [] => none
  | r :: rest => if rest.all (fun e => e.rhs == r.rhs) then some r.rhs else none

/-- On a nonempty batch labeled by a constant function `fun _ => b`, `constTest` always returns
`some b` with zero error. -/
theorem constTest_of_const {n m₀ : ℕ} (hm₀ : 1 ≤ m₀) (b : Bool)
    (x : Fin m₀ → BitString n) :
    constTest (sampleSystem (examples (fun _ => b) x)).rows = some b := by
  cases m₀ with
  | zero => omega
  | succ m' =>
    have hall : (List.ofFn fun i : Fin m' =>
        Dense.Row.mk (List.ofFn (x i.succ)) b).all (fun e => e.rhs == b) = true := by
      rw [List.all_eq_true]
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      simp
    simp [sampleSystem, List.ofFn_succ, constTest, examples_apply, hall]

/-- A nonconstant `k`-junta takes each Boolean value `b` on at least a `2⁻ᵏ` fraction of
`BitString n`. -/
theorem card_filter_eq_ge_of_nonconst_isJunta {n k : ℕ} {f : BitString n → Bool}
    (hf : IsJunta k f) (hnc : ∃ x y, f x ≠ f y) (b : Bool) :
    2 ^ (n - k) ≤ #{x : BitString n | f x = b} := by
  obtain ⟨J, hJ, hdep⟩ := hf
  have hex : ∃ x₀ : BitString n, f x₀ = b := by
    obtain ⟨x, y, hxy⟩ := hnc
    cases hx : f x <;> cases hy : f y <;> cases b <;>
      first | exact ⟨x, hx⟩ | exact ⟨y, hy⟩ | exact absurd (hx.trans hy.symm) hxy
  obtain ⟨x₀, hx₀⟩ := hex
  have hsub : (Finset.univ.filter fun x : BitString n => ∀ i ∈ J, x i = x₀ i) ⊆
      Finset.univ.filter fun x : BitString n => f x = b := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hdep fun i hi => hx i (Finset.mem_coe.mp hi), hx₀]
  have hcard : #{x : BitString n | ∀ i ∈ J, x i = x₀ i} = 2 ^ (n - #J) := by
    have heq : Finset.univ.filter (fun x : BitString n => ∀ i ∈ J, x i = x₀ i) =
        Finset.univ.image (liftCoords J x₀) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨dropCoords J x, liftCoords_dropCoords hx⟩
      · rintro ⟨y, rfl⟩ i hi; exact liftCoords_mem J x₀ y hi
    rw [heq, Finset.card_image_of_injective _
      (Function.LeftInverse.injective (dropCoords_liftCoords J x₀))]
    simp
  exact ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hJ n)).trans_eq
    hcard.symm).trans (Finset.card_le_card hsub)

/-- Fraction of `BitString n` where a nonconstant `k`-junta takes a fixed value `b` is at most
`1 - 2⁻ᵏ`. -/
theorem uniform_eq_le_one_sub_two_pow_of_nonconst_isJunta {n k : ℕ} {f : BitString n → Bool}
    (hf : IsJunta k f) (hnc : ∃ x y, f x ≠ f y) (b : Bool) :
    ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {x | f x = b}).toReal ≤
      1 - 1 / (2 : ℝ) ^ k := by
  have hnot := card_filter_eq_ge_of_nonconst_isJunta hf hnc (!b)
  have hcompl : #{x : BitString n | f x = b} + #{x : BitString n | f x = !b} = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x => f x = b)
    have hne : (Finset.univ.filter fun x : BitString n => ¬f x = b) =
        Finset.univ.filter fun x : BitString n => f x = !b := by
      ext x; cases f x <;> cases b <;> simp
    rw [hne] at h
    simpa [Fintype.card_fun] using h
  have hdiv : (1 : ℝ) / 2 ^ k ≤ (#{x : BitString n | f x = !b} : ℝ) / 2 ^ n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    by_cases hkn : k ≤ n
    · have hpow : (2 : ℕ) ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hnat : 2 ^ n ≤ #{x : BitString n | f x = !b} * 2 ^ k := by
        rw [hpow]; exact Nat.mul_le_mul_right _ hnot
      exact_mod_cast hnat
    · have hpos : 1 ≤ #{x : BitString n | f x = !b} := (Nat.one_le_two_pow).trans hnot
      have hpow : (2 : ℕ) ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hnat : 2 ^ n ≤ #{x : BitString n | f x = !b} * 2 ^ k :=
        hpow.trans (Nat.le_mul_of_pos_left _ hpos)
      exact_mod_cast hnat
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_all : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
  have hsumR :
      (#{x : BitString n | f x = b} : ℝ) + #{x : BitString n | f x = !b} = (2 : ℝ) ^ n := by
    exact_mod_cast hcompl
  have hset : #{x : BitString n | x ∈ {y | f y = b}} = #{x : BitString n | f x = b} := rfl
  rw [hset, hcard_all]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have : (#{x : BitString n | f x = b} : ℝ) / 2 ^ n =
      1 - (#{x : BitString n | f x = !b} : ℝ) / 2 ^ n := by
    field_simp; linarith
  linarith

/-- **Exercise 6.31(a)** [O'Donnell, p. 168][ODonnell2014]: on `m₀` independent uniform examples
of a nonconstant `k`-junta `f`, `constTest` falsely reports a constant function with probability
at most `2 * exp (-m₀ / 2 ^ k)`. -/
theorem constTest_nonconst_failure_le {n k m₀ : ℕ} {f : BitString n → Bool}
    (hf : IsJunta k f) (hnc : ∃ x y, f x ≠ f y) :
    ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
      {x | constTest (sampleSystem (examples f x)).rows ≠ none}).toReal ≤
      2 * Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
  by_cases hm₀ : m₀ = 0
  · subst hm₀
    have hE : {x : Fin 0 → BitString n |
        constTest (sampleSystem (examples f x)).rows ≠ none} = ∅ := by
      ext x; simp [sampleSystem, constTest]
    rw [hE]
    simp
  have hsub : {x : Fin m₀ → BitString n |
      constTest (sampleSystem (examples f x)).rows ≠ none} ⊆
      {x | ∀ j : Fin m₀, f (x j) = false} ∪ {x | ∀ j : Fin m₀, f (x j) = true} := by
    intro x hx
    change constTest (sampleSystem (examples f x)).rows ≠ none at hx
    rcases Nat.exists_eq_succ_of_ne_zero hm₀ with ⟨m', rfl⟩
    simp only [sampleSystem, List.ofFn_succ, constTest, examples_apply] at hx
    split_ifs at hx with hall
    · have hrest : ∀ j' : Fin m', f (x j'.succ) = f (x 0) := by
        intro j'
        have hmem : (Dense.Row.mk (List.ofFn (x j'.succ)) (f (x j'.succ))) ∈
            List.ofFn (fun i : Fin m' => Dense.Row.mk (List.ofFn (x i.succ)) (f (x i.succ))) :=
          List.mem_ofFn.mpr ⟨j', rfl⟩
        simpa using List.all_eq_true.mp hall _ hmem
      cases h0 : f (x 0)
      · left
        intro j
        exact Fin.cases h0 (fun j' => (hrest j').trans h0) j
      · right
        intro j
        exact Fin.cases h0 (fun j' => (hrest j').trans h0) j
    · exact absurd rfl hx
  have hbound (b : Bool) :
      ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
        {x | ∀ j : Fin m₀, f (x j) = b}).toReal ≤ Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
    have hset : {x : Fin m₀ → BitString n | ∀ j : Fin m₀, f (x j) = b} =
        {x | ∀ j : Fin m₀, x j ∈ {y : BitString n | f y = b}} := rfl
    rw [hset, ← PMF.iid_uniformOfFintype, PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow]
    have h1 := uniform_eq_le_one_sub_two_pow_of_nonconst_isJunta hf hnc b
    have h0 : 0 ≤ ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {y | f y = b}).toReal :=
      ENNReal.toReal_nonneg
    have hexp : 1 - 1 / (2 : ℝ) ^ k ≤ Real.exp (-(1 / (2 : ℝ) ^ k)) := by
      have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ k)); linarith
    calc _ ≤ (Real.exp (-(1 / (2 : ℝ) ^ k))) ^ m₀ :=
          pow_le_pow_left₀ h0 (h1.trans hexp) m₀
      _ = Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  have hle := MeasureTheory.measure_mono
    (μ := (PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure) hsub
  have hu := MeasureTheory.measure_union_le
    (μ := (PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure)
    {x | ∀ j : Fin m₀, f (x j) = false} {x | ∀ j : Fin m₀, f (x j) = true}
  have hfin : (PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
      {x | ∀ j : Fin m₀, f (x j) = false} +
      (PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
      {x | ∀ j : Fin m₀, f (x j) = true} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
  calc _ ≤ ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
          {x | ∀ j : Fin m₀, f (x j) = false} +
        (PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
          {x | ∀ j : Fin m₀, f (x j) = true}).toReal :=
        ENNReal.toReal_mono hfin (hle.trans hu)
    _ = ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
          {x | ∀ j : Fin m₀, f (x j) = false}).toReal +
        ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
          {x | ∀ j : Fin m₀, f (x j) = true}).toReal :=
        ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
    _ ≤ Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) + Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) :=
        add_le_add (hbound false) (hbound true)
    _ = 2 * Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by ring

/-- Corollary of `constTest_nonconst_failure_le`: `m₀ ≥ 2 ^ k * log (2 / δ)` achieves failure
probability at most `δ`. -/
theorem constTest_nonconst_failure_le_delta {n k m₀ : ℕ} {f : BitString n → Bool}
    (hf : IsJunta k f) (hnc : ∃ x y, f x ≠ f y) {δ : ℝ} (hδ : 0 < δ)
    (hm₀ : (2 : ℝ) ^ k * Real.log (2 / δ) ≤ m₀) :
    ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
      {x | constTest (sampleSystem (examples f x)).rows ≠ none}).toReal ≤ δ := by
  refine (constTest_nonconst_failure_le hf hnc).trans ?_
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have harg : -(m₀ : ℝ) / (2 : ℝ) ^ k ≤ -Real.log (2 / δ) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpow]; linarith
  calc 2 * Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k)
      ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    _ = 2 * (δ / 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ = δ := by ring

end ConstTest

/-! ### Section 3: Exercise 6.31(b) — Subcube restriction sampling -/

section RestrictionSampler

/-- A list of `(coordinate, bit)` assignments along a decision-tree path. -/
abbrev PathConstraint := List (ℕ × Bool)

/-- Framed encoding of a `PathConstraint`. -/
abbrev encPath : PathConstraint ↪ List Bool := encList (encProd encNat encBool)

/-- Test whether a bit-list `x` matches every `(i, b)` assignment in `ρ`. -/
@[expose] def matchesPath (ρ : PathConstraint) (x : List Bool) : Bool :=
  ρ.all fun p => x.getD p.1 false == p.2

/-- Coordinates in `{0, ..., n - 1}` not assigned by `ρ`, in increasing order. -/
@[expose] def freeIndices (n : ℕ) (ρ : PathConstraint) : List ℕ :=
  (List.range n).filter fun i => !(ρ.any fun p => p.1 == i)

/-- Project a bit-list `x` onto the free coordinates `freeIndices n ρ`. -/
@[expose] def dropByPath (n : ℕ) (ρ : PathConstraint) (x : List Bool) : List Bool :=
  (freeIndices n ρ).map fun i => x.getD i false

/-- Filter a batch of labeled rows to those matching `ρ` and project each input onto
`freeIndices n ρ` [O'Donnell, Exercise 6.31(b)][ODonnell2014]. -/
@[expose] def filterRestriction (n : ℕ) (ρ : PathConstraint) (rows : Dense.System) :
    Dense.System :=
  rows.flatMap fun r =>
    if matchesPath ρ r.coeffs then [⟨dropByPath n ρ r.coeffs, r.rhs⟩] else []

private def PathRepresents {n : ℕ} (ρ : PathConstraint) (P : Finset (Fin n))
    (z : BitString n) : Prop :=
  (∀ p ∈ ρ, ∃ h : p.1 < n, ⟨p.1, h⟩ ∈ P ∧ p.2 = z ⟨p.1, h⟩) ∧
  (∀ i ∈ P, (i.val, z i) ∈ ρ)

private theorem pathRepresents_nil {n : ℕ} (z : BitString n) :
    PathRepresents ([] : PathConstraint) ∅ z :=
  ⟨by simp, by simp⟩

private theorem pathRepresents_cons {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) {i : Fin n} (hi : i ∉ P) (b : Bool) :
    PathRepresents ((i.val, b) :: ρ) (insert i P) (Function.update z i b) := by
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨i.isLt, Finset.mem_insert_self .., by simp⟩
    · obtain ⟨h, hP, hb⟩ := hρ.1 p hmem
      have hne : (⟨p.1, h⟩ : Fin n) ≠ i := fun he => hi (he ▸ hP)
      exact ⟨h, Finset.mem_insert_of_mem hP, by simpa [Function.update_of_ne hne] using hb⟩
  · rcases Finset.mem_insert.mp hj with rfl | hP
    · simp
    · have hne : j ≠ i := fun he => hi (he ▸ hP)
      rw [Function.update_of_ne hne]
      exact List.mem_cons_of_mem _ (hρ.2 j hP)

private theorem matchesPath_ofFn_iff {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) (x : BitString n) :
    matchesPath ρ (List.ofFn x) = true ↔ ∀ i ∈ P, x i = z i := by
  simp only [matchesPath, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h i hi
    have hmem := hρ.2 i hi
    have := h (i.val, z i) hmem
    simpa [List.getD_eq_getElem?_getD, i.isLt] using this
  · intro hx p hp
    obtain ⟨h, hP, hb⟩ := hρ.1 p hp
    simpa [List.getD_eq_getElem?_getD, h, hb] using hx ⟨p.1, h⟩ hP

private theorem eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact (hp.symm.nil_eq).symm
    | cons b t₂ =>
      obtain ⟨ha, ht₁⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, ht₂⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp (hp.subset (List.mem_cons_self ..)) with h | ha₂
        · exact h
        · rcases List.mem_cons.mp (hp.symm.subset (List.mem_cons_self ..)) with h | hb₁
          · exact h.symm
          · exact (lt_asymm (ha b hb₁) (hb a ha₂)).elim
      subst hab
      exact congrArg (a :: ·) (ih hp.cons_inv ht₁ ht₂)

private theorem freeIndices_eq_ofFn_freeIdxEquiv {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) :
    freeIndices n ρ = List.ofFn fun j : Fin (n - #P) => (freeIdxEquiv P j).val.val := by
  have hsorted₁ : (freeIndices n ρ).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hsorted₂ :
      (List.ofFn fun j : Fin (n - #P) => (freeIdxEquiv P j).val.val).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn, freeIdxEquiv, Equiv.coe_fn_mk]
    have hcard : #(Pᶜ) = n - #P := by rw [Finset.card_compl, Fintype.card_fin]
    have hlt : Pᶜ.orderEmbOfFin hcard ⟨a, by simpa using ha⟩ <
        Pᶜ.orderEmbOfFin hcard ⟨b, by simpa using hb⟩ :=
      (Pᶜ.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr hab)
    exact Fin.lt_def.mp hlt
  refine eq_of_perm_of_pairwise_lt ?_ hsorted₁ hsorted₂
  refine (List.perm_ext_iff_of_nodup (hsorted₁.imp ne_of_lt) (hsorted₂.imp ne_of_lt)).mpr
    fun m => ?_
  simp only [freeIndices, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq, List.mem_ofFn]
  constructor
  · rintro ⟨hm, hnot⟩
    have hnotP : (⟨m, hm⟩ : Fin n) ∉ P := fun hP => hnot (m, z ⟨m, hm⟩) (hρ.2 _ hP) rfl
    refine ⟨(freeIdxEquiv P).symm ⟨⟨m, hm⟩, hnotP⟩, ?_⟩
    simp
  · rintro ⟨j, rfl⟩
    refine ⟨(freeIdxEquiv P j).val.isLt, fun p hp hpeq => ?_⟩
    obtain ⟨h, hP, _⟩ := hρ.1 p hp
    have heq : (⟨p.1, h⟩ : Fin n) = (freeIdxEquiv P j).val := Fin.ext hpeq
    exact (freeIdxEquiv P j).property (heq ▸ hP)

private theorem dropByPath_ofFn {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)} {z : BitString n}
    (hρ : PathRepresents ρ P z) (x : BitString n) :
    dropByPath n ρ (List.ofFn x) = List.ofFn (dropCoords P x) := by
  rw [dropByPath, freeIndices_eq_ofFn_freeIdxEquiv hρ, List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getD_eq_getElem?_getD, dropCoords, (freeIdxEquiv P ⟨j, by simpa using h2⟩).val.isLt]

/-- The list of projected hits in `x : Fin N → BitString n` matching `(P, z)`. -/
@[expose] noncomputable def hitsList {n N : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (x : Fin N → BitString n) : List (BitString (n - #P)) :=
  ((List.finRange N).filter fun t => decide (∀ i ∈ P, x t i = z i)).map fun t => dropCoords P (x t)

private theorem filterRestriction_sampleSystem {n N : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) (f : BitString n → Bool)
    (x : Fin N → BitString n) :
    filterRestriction n ρ (sampleSystem (examples f x)).rows =
      (hitsList P z x).map fun y => ⟨List.ofFn y, subcubeRestrict P z f y⟩ := by
  have hofFn : (sampleSystem (examples f x)).rows =
      (List.finRange N).map fun t => Dense.Row.mk (List.ofFn (x t)) (f (x t)) := by
    simp only [sampleSystem, List.ofFn_eq_map]; rfl
  rw [filterRestriction, hofFn, List.flatMap_map, hitsList, List.map_map]
  dsimp only [Function.comp_def]
  induction (List.finRange N) with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    by_cases hmatch : ∀ i ∈ P, x t i = z i
    · have hm : matchesPath ρ (List.ofFn (x t)) = true := (matchesPath_ofFn_iff hρ (x t)).mpr hmatch
      have hd : decide (∀ i ∈ P, x t i = z i) = true := decide_eq_true hmatch
      have hsub : subcubeRestrict P z f (dropCoords P (x t)) = f (x t) := by
        rw [subcubeRestrict, liftCoords_dropCoords hmatch]
      rw [hd]
      simp only [hm, ↓reduceIte, List.singleton_append, List.map_cons]
      rw [ih, dropByPath_ofFn hρ, hsub]
    · have hm : matchesPath ρ (List.ofFn (x t)) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hmatch ((matchesPath_ofFn_iff hρ (x t)).mp h)
      have hd : decide (∀ i ∈ P, x t i = z i) = false := decide_eq_false hmatch
      rw [hd]
      simp only [hm, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]

private theorem filter_finRange_eq_orderEmb {N : ℕ} (I : Finset (Fin N)) :
    (List.finRange N).filter (fun t => decide (t ∈ I)) = List.ofFn (I.orderEmbOfFin rfl) := by
  have hs₁ : ((List.finRange N).filter fun t => decide (t ∈ I)).Pairwise (· < ·) := by
    have hr : (List.finRange N).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp [Fin.lt_def, hab]
    exact hr.filter _
  have hs₂ : (List.ofFn (I.orderEmbOfFin rfl)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn]
    exact (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
  refine eq_of_perm_of_pairwise_lt ?_ hs₁ hs₂
  refine (List.perm_ext_iff_of_nodup (hs₁.imp ne_of_lt) (hs₂.imp ne_of_lt)).mpr fun t => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · intro ht
    refine ⟨(I.orderIsoOfFin rfl).symm ⟨t, ht⟩, ?_⟩
    exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
  · rintro ⟨j, rfl⟩
    exact I.orderEmbOfFin_mem rfl j

/-- **Exact conditional i.i.d. lemma for Exercise 6.31(b)** [O'Donnell, p. 168][ODonnell2014]:
on `N` i.i.d. uniform draws from `BitString n`, conditioned on obtaining at least `M` hits in the
subcube `{u | ∀ i ∈ P, u i = z i}`, the first `M` projected hits are exact i.i.d. uniform on
`BitString (n - #P)`. Consequently, the probability of both obtaining `≥ M` hits and landing in
any bad event `E` on `Fin M → BitString (n - #P)` is at most the uniform probability of `E`. -/
theorem uniform_hitsList_bad_le {n N M : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (E : Set (Fin M → BitString (n - #P))) :
    ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure
      {x | ∃ h : M ≤ (hitsList P z x).length,
        (fun j : Fin M => (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ E}).toReal ≤
      ((PMF.uniformOfFintype (Fin M → BitString (n - #P))).toOuterMeasure E).toReal := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, PMF.toOuterMeasure_uniformOfFintype_toReal]
  let hitPred (u : BitString n) : Prop := ∀ i ∈ P, u i = z i
  let hitSet (x : Fin N → BitString n) : Finset (Fin N) := Finset.univ.filter fun t => hitPred (x t)
  let Sbad : Finset (Fin N → BitString n) :=
    Finset.univ.filter fun x =>
      ∃ h : M ≤ (hitsList P z x).length,
        (fun j : Fin M => (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ E
  let Efin : Finset (Fin M → BitString (n - #P)) := Finset.univ.filter (· ∈ E)
  have hlen_hit (x : Fin N → BitString n) : (hitsList P z x).length = #(hitSet x) := by
    have hf : (List.finRange N).filter (fun t => decide (hitPred (x t))) =
        (List.finRange N).filter (fun t => decide (t ∈ hitSet x)) := by
      apply List.filter_congr; intro t _; simp [hitSet]
    rw [hitsList, List.length_map, hf, filter_finRange_eq_orderEmb, List.length_ofFn]
  have hslice (I : Finset (Fin N)) (hIM : M ≤ #I) :
      #(Sbad.filter fun x => hitSet x = I) * Fintype.card (Fin M → BitString (n - #P)) =
        #(Finset.univ.filter fun x : Fin N → BitString n => hitSet x = I) * #Efin := by
    let idx : Fin M ↪ Fin N :=
      ⟨fun j => I.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt hIM⟩,
       fun a b hab => Fin.ext (by
         have := (I.orderEmbOfFin rfl).injective hab
         simpa using congrArg Fin.val this)⟩
    let A : Finset (Fin N) := Finset.univ.image idx
    let B : Finset (Fin N) := I \ A
    let C : Finset (Fin N) := Iᶜ
    let NonHit := {u : BitString n // ¬hitPred u}
    let splitEquiv : {x : Fin N → BitString n // hitSet x = I} ≃
        (Fin M → BitString (n - #P)) × (B → BitString (n - #P)) × (C → NonHit) :=
      { toFun := fun ⟨x, hx⟩ =>
          (fun j => dropCoords P (x (idx j)),
           fun b => dropCoords P (x b.val),
           fun c => ⟨x c.val, by
             have hnot : c.val ∉ hitSet x := by rw [hx]; exact Finset.mem_compl.mp c.property
             simpa [hitSet] using hnot⟩)
        invFun := fun ⟨yA, yB, yC⟩ =>
          ⟨fun t =>
            if ht : t ∈ I then
              if hA : ∃ j : Fin M, idx j = t then
                liftCoords P z (yA hA.choose)
              else
                liftCoords P z (yB ⟨t, Finset.mem_sdiff.mpr ⟨ht, by
                  intro hmem
                  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
                  exact hA ⟨j, hj⟩⟩⟩)
            else
              (yC ⟨t, Finset.mem_compl.mpr ht⟩).val,
           by
            ext t
            simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ht : t ∈ I
            · simp only [ht, ↓reduceDIte]
              split_ifs <;> exact ⟨fun _ => trivial, fun _ i hi => liftCoords_mem P z _ hi⟩
            · simp only [ht, ↓reduceDIte]
              exact ⟨fun h => absurd h (yC ⟨t, Finset.mem_compl.mpr ht⟩).property, False.elim⟩⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext t
          by_cases ht : t ∈ I
          · have hxt : hitPred (x t) := by
              have : t ∈ hitSet x := hx.symm ▸ ht
              simpa [hitSet] using this
            simp only [ht, ↓reduceDIte]
            split_ifs with hA
            · rw [hA.choose_spec, liftCoords_dropCoords hxt]
            · rw [liftCoords_dropCoords hxt]
          · simp [ht]
        right_inv := fun ⟨yA, yB, yC⟩ => by
          refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun b => ?_) (funext fun c => ?_))
          · have hmemI : idx j ∈ I := I.orderEmbOfFin_mem rfl _
            have hA : ∃ j' : Fin M, idx j' = idx j := ⟨j, rfl⟩
            have hch : hA.choose = j := idx.injective hA.choose_spec
            simp only [hmemI, ↓reduceDIte, hA, hch, dropCoords_liftCoords]
          · have hmemI : b.val ∈ I := (Finset.mem_sdiff.mp b.property).1
            have hnotA : ¬∃ j : Fin M, idx j = b.val := by
              rintro ⟨j, hj⟩
              exact (Finset.mem_sdiff.mp b.property).2
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
            simp only [hmemI, ↓reduceDIte, hnotA, dropCoords_liftCoords]
          · have hnotI : c.val ∉ I := Finset.mem_compl.mp c.property
            simp only [hnotI, ↓reduceDIte, Subtype.coe_eta] }
    have hfirst (x : Fin N → BitString n) (hx : hitSet x = I) (j : Fin M) :
        (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt (by rw [hlen_hit, hx]; exact hIM)) =
          dropCoords P (x (idx j)) := by
      have hf : (List.finRange N).filter (fun t => decide (∀ i ∈ P, x t i = z i)) =
          (List.finRange N).filter (fun t => decide (t ∈ I)) := by
        apply List.filter_congr; intro t _
        have : t ∈ I ↔ ∀ i ∈ P, x t i = z i := by rw [← hx]; simp [hitSet, hitPred]
        simp [this]
      simp only [hitsList, List.getElem_map]
      congr 1
      simp only [hf, filter_finRange_eq_orderEmb, List.getElem_ofFn]
      rfl
    have hcard_all :
        #(Finset.univ.filter fun x : Fin N → BitString n => hitSet x = I) =
          Fintype.card (Fin M → BitString (n - #P)) *
            (Fintype.card (B → BitString (n - #P)) * Fintype.card (C → NonHit)) := by
      rw [← Fintype.card_subtype, Fintype.card_congr splitEquiv, Fintype.card_prod,
        Fintype.card_prod]
    have hcard_bad :
        #(Sbad.filter fun x => hitSet x = I) =
          #Efin * (Fintype.card (B → BitString (n - #P)) * Fintype.card (C → NonHit)) := by
      let subEquiv : {x : Fin N → BitString n // x ∈ Sbad.filter fun x => hitSet x = I} ≃
          {y : Fin M → BitString (n - #P) // y ∈ Efin} ×
            (B → BitString (n - #P)) × (C → NonHit) :=
        { toFun := fun ⟨x, hx⟩ =>
            let hI : hitSet x = I := (Finset.mem_filter.mp hx).2
            let hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            (⟨(splitEquiv ⟨x, hI⟩).1, by
              obtain ⟨hM, hE⟩ := hS
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              convert hE using 1
              funext j; exact (hfirst x hI j).symm⟩,
             (splitEquiv ⟨x, hI⟩).2)
          invFun := fun ⟨⟨yA, hyA⟩, yBC⟩ =>
            ⟨(splitEquiv.symm (yA, yBC)).val,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hx := (splitEquiv.symm (yA, yBC)).property
                refine ⟨by rw [hlen_hit, hx]; exact hIM, ?_⟩
                have heq : (fun j : Fin M =>
                    (hitsList P z (splitEquiv.symm (yA, yBC)).val)[j.val]'(by
                      rw [hlen_hit, hx]; exact lt_of_lt_of_le j.isLt hIM)) = yA := by
                  funext j
                  rw [hfirst _ hx j]
                  exact congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply (yA, yBC))) j
                rw [heq]; exact (Finset.mem_filter.mp hyA).2⟩,
                (splitEquiv.symm (yA, yBC)).property⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            have hI : hitSet x = I := (Finset.mem_filter.mp hx).2
            dsimp only
            exact congrArg (Subtype.val : {x : Fin N → BitString n // hitSet x = I} → _)
              (splitEquiv.symm_apply_apply ⟨x, hI⟩)
          right_inv := fun ⟨⟨yA, hyA⟩, yBC⟩ => by
            have h := splitEquiv.apply_symm_apply (yA, yBC)
            dsimp only
            exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
              (congrArg (Prod.snd : (Fin M → BitString (n - #P)) × _ → _) h) }
      rw [← Fintype.card_coe, Fintype.card_congr subEquiv, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_coe]
    rw [hcard_all, hcard_bad]; ring
  have hpart_bad : Sbad = (Finset.univ.filter fun I : Finset (Fin N) => M ≤ #I).biUnion
      (fun I => Sbad.filter fun x => hitSet x = I) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨hitSet x, ?_, hx, rfl⟩
      obtain ⟨hM, _⟩ := (Finset.mem_filter.mp hx).2
      rwa [hlen_hit] at hM
    · rintro ⟨_, _, hx, _⟩; exact hx
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun I : Finset (Fin N) => M ≤ #I) : Set (Finset (Fin N)))
      (fun I => Sbad.filter fun x => hitSet x = I) := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdisjAll : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun I : Finset (Fin N) => M ≤ #I) : Set (Finset (Fin N)))
      (fun I => Finset.univ.filter fun x : Fin N → BitString n => hitSet x = I) := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hnat : #Sbad * Fintype.card (Fin M → BitString (n - #P)) ≤
      #Efin * Fintype.card (Fin N → BitString n) := by
    rw [mul_comm #Efin]
    calc #Sbad * Fintype.card (Fin M → BitString (n - #P))
        = (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) => M ≤ #I),
            #(Sbad.filter fun x => hitSet x = I)) * Fintype.card (Fin M → BitString (n - #P)) := by
          conv_lhs => rw [hpart_bad, Finset.card_biUnion hdisj]
      _ = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) => M ≤ #I),
            #(Sbad.filter fun x => hitSet x = I) * Fintype.card (Fin M → BitString (n - #P)) :=
          Finset.sum_mul ..
      _ = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) => M ≤ #I),
            #(Finset.univ.filter fun x : Fin N → BitString n => hitSet x = I) * #Efin :=
          Finset.sum_congr rfl fun I hI => hslice I (Finset.mem_filter.mp hI).2
      _ = #((Finset.univ.filter fun I : Finset (Fin N) => M ≤ #I).biUnion
            (fun I => Finset.univ.filter fun x : Fin N → BitString n => hitSet x = I)) * #Efin := by
          rw [← Finset.sum_mul, ← Finset.card_biUnion hdisjAll]
      _ ≤ Fintype.card (Fin N → BitString n) * #Efin :=
          Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have hpos1 : (0 : ℝ) < Fintype.card (Fin N → BitString n) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos2 : (0 : ℝ) < Fintype.card (Fin M → BitString (n - #P)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hSbad_eq : #{x : Fin N → BitString n | x ∈ {y | ∃ h : M ≤ (hitsList P z y).length,
      (fun j : Fin M => (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ E}} = #Sbad := rfl
  have hEfin_eq : #{y : Fin M → BitString (n - #P) | y ∈ E} = #Efin := rfl
  rw [hSbad_eq, hEfin_eq, div_le_div_iff₀ hpos1 hpos2]
  exact_mod_cast hnat

/-- **Hoeffding hit-count lower tail for Exercise 6.31(b)** [O'Donnell, p. 168][ODonnell2014]:
if `#P ≤ k` and `2 * 2 ^ k * M ≤ N` (with `1 ≤ N`), then the probability of obtaining fewer than
`M` hits in the subcube `{u | ∀ i ∈ P, u i = z i}` is at most `exp (-N / (2 * 4 ^ k))`. -/
theorem uniform_card_hits_lt_le {n k N M : ℕ} {P : Finset (Fin n)} (hP : #P ≤ k)
    (z : BitString n) (hNpos : 1 ≤ N) (hNM : 2 * 2 ^ k * M ≤ N) :
    ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure
      {x | (hitsList P z x).length < M}).toReal ≤
      Real.exp (-(N : ℝ) / (2 * (4 : ℝ) ^ k)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let g : Fin N → BitString n → ℝ := fun _ u => if ∀ i ∈ P, u i = z i then 1 else 0
  have hcardSub : #{u : BitString n | ∀ i ∈ P, u i = z i} = 2 ^ (n - #P) := by
    have heq : Finset.univ.filter (fun u : BitString n => ∀ i ∈ P, u i = z i) =
        Finset.univ.image (liftCoords P z) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hu => ⟨dropCoords P u, liftCoords_dropCoords hu⟩,
        fun ⟨y, hy⟩ i hi => hy ▸ liftCoords_mem P z y hi⟩
    rw [heq, Finset.card_image_of_injective _
      (Function.LeftInverse.injective (dropCoords_liftCoords P z))]
    simp
  have hmean : (∑ u : BitString n, g ⟨0, hNpos⟩ u) / Fintype.card (BitString n) =
      1 / (2 : ℝ) ^ #P := by
    have hsum : (∑ u : BitString n, g ⟨0, hNpos⟩ u) = (2 : ℝ) ^ (n - #P) := by
      simp only [g, Finset.sum_boole, hcardSub, Nat.cast_pow, Nat.cast_ofNat]
    have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
    have hPn : #P ≤ n := by simpa using Finset.card_le_univ P
    rw [hsum, hcard, div_eq_div_iff (by positivity) (by positivity), one_mul]
    rw [← pow_add, Nat.sub_add_cancel hPn]
  have hexp_eq :
      (∑ t : Fin N, (∑ u : BitString n, g t u) / Fintype.card (BitString n)) /
          Fintype.card (Fin N) =
        1 / (2 : ℝ) ^ #P := by
    have hcongr : ∀ t : Fin N, (∑ u : BitString n, g t u) / Fintype.card (BitString n) =
        1 / (2 : ℝ) ^ #P := fun _ => hmean
    simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  let ε : ℝ := 1 / (2 * (2 : ℝ) ^ k)
  have hε : 0 ≤ ε := by positivity
  have hhoeff := hoeffding_pi_uniform_avg_le (ι := Fin N) (Ω := BitString n) g
    (a := 0) (b := 1) (by norm_num)
    (fun _ u => by dsimp only [g]; split_ifs <;> simp) hε
  rw [PMF.pi_uniformOfFintype, hexp_eq, Fintype.card_fin] at hhoeff
  have hsub : {x : Fin N → BitString n | (hitsList P z x).length < M} ⊆
      {x : Fin N → BitString n | (∑ t : Fin N, g t (x t)) / (N : ℝ) ≤ 1 / (2 : ℝ) ^ #P - ε} := by
    intro x hx
    change (hitsList P z x).length < M at hx
    change (∑ t : Fin N, g t (x t)) / (N : ℝ) ≤ 1 / (2 : ℝ) ^ #P - ε
    have hlen : (hitsList P z x).length = #{t : Fin N | ∀ i ∈ P, x t i = z i} := by
      have hf : (List.finRange N).filter (fun t => decide (∀ i ∈ P, x t i = z i)) =
          (List.finRange N).filter (fun t => decide (t ∈ Finset.univ.filter
            fun t : Fin N => ∀ i ∈ P, x t i = z i)) := by
        apply List.filter_congr; intro t _; simp
      rw [hitsList, List.length_map, hf, filter_finRange_eq_orderEmb, List.length_ofFn]
    have hsum : (∑ t : Fin N, g t (x t)) = ((hitsList P z x).length : ℝ) := by
      simp only [g, Finset.sum_boole, hlen]
    rw [hsum]
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hNM' : (M : ℝ) / N ≤ 1 / (2 * (2 : ℝ) ^ k) := by
      rw [div_le_div_iff₀ hNposR (by positivity), one_mul]
      have : (2 : ℝ) * (2 : ℝ) ^ k * M ≤ N := by exact_mod_cast hNM
      linarith
    have hpow : (2 : ℝ) ^ #P ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hP
    have hdivP : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ #P :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hltR : ((hitsList P z x).length : ℝ) / N ≤ (M : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hx.le) hNposR.le
    dsimp only [ε]
    have hhalf : 1 / (2 * (2 : ℝ) ^ k) + 1 / (2 * (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by ring
    linarith
  refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hsub)).trans (hhoeff.trans_eq ?_)
  congr 1
  dsimp only [ε]
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  field_simp
  ring

end RestrictionSampler

/-! ### Section 4: Lemma 6.37 & Exercise 6.31(c) — Decision-tree reduction -/

section DecisionTreeReduction

/-- Heap-encoded decision-tree entry:
* `none`: unused slot beneath an ancestor leaf,
* `some (b, none)`: leaf outputting `b`,
* `some (_, some i)`: internal node querying coordinate `i`. -/
abbrev TreeEntry := Option (Bool × Option ℕ)

/-- Framed encoding of a `TreeEntry`. -/
abbrev encTreeEntry : TreeEntry ↪ List Bool :=
  encOption (encProd encBool (encOption encNat))

/-- Decode a 1-indexed heap list `nodes` into a `DecisionTree (Fin n) Bool` of depth at most `rem`
starting at heap index `u ≥ 1`. -/
@[expose] def decodeHeapTree (n : ℕ) (nodes : List TreeEntry) :
    ℕ → ℕ → DecisionTree (Fin n) Bool
  | 0, u =>
    match nodes[u - 1]? with
    | some (some (b, none)) => .leaf b
    | _ => .leaf false
  | rem + 1, u =>
    match nodes[u - 1]? with
    | some (some (b, none)) => .leaf b
    | some (some (_, some i)) =>
      if h : i < n then
        .node ⟨i, h⟩ (decodeHeapTree n nodes rem (2 * u))
          (decodeHeapTree n nodes rem (2 * u + 1))
      else .leaf false
    | _ => .leaf false

/-- The decoded heap tree always has depth at most `rem`. -/
theorem depth_decodeHeapTree_le (n : ℕ) (nodes : List TreeEntry) (rem u : ℕ) :
    (decodeHeapTree n nodes rem u).depth ≤ rem := by
  induction rem generalizing u with
  | zero =>
    unfold decodeHeapTree
    cases nodes[u - 1]? with
    | none => simp
    | some e => cases e with
      | none => simp
      | some p => rcases p with ⟨b, o⟩; cases o <;> simp
  | succ rem ih =>
    unfold decodeHeapTree
    cases nodes[u - 1]? with
    | none => simp
    | some e => cases e with
      | none => simp
      | some p =>
        rcases p with ⟨b, o⟩
        cases o with
        | none => simp
        | some i =>
          simp only
          split_ifs
          · simp only [DecisionTree.depth_node]
            have h1 := ih (2 * u); have h2 := ih (2 * u + 1); omega
          · simp

/-- One node-processing step of the decision-tree reduction, parameterized by a relevant-coordinate
finder `find : π × ℕ × ℕ × Dense.System → Option ℕ`. -/
@[expose] def juntaNodeAction {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (ρ : PathConstraint) (B : Dense.System) :
    TreeEntry × Option ℕ :=
  let (param, n, k, m₀, M_find) := cfg
  let filt := filterRestriction n ρ B
  match constTest (filt.take m₀) with
  | some b => (some (b, none), none)
  | none =>
    if k ≤ ρ.length then
      (some (false, none), none)
    else
      let free := freeIndices n ρ
      match find (param, free.length, k - ρ.length, (filt.drop m₀).take M_find) with
      | none => (some (false, none), none)
      | some j =>
        match free[j]? with
        | none => (some (false, none), none)
        | some i => (some (false, some i), some i)

/-- Recursive depth-`≤ rem` decision-tree builder using 1-indexed heap blocks `blocks u`
(`1 ≤ u < 2 ^ (k + 1)`). -/
@[expose] def buildJuntaTree {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : ℕ → Dense.System) :
    ℕ → ℕ → PathConstraint → DecisionTree (Fin cfg.2.1) Bool
  | 0, u, ρ =>
    match (juntaNodeAction find cfg ρ (blocks u)).1 with
    | some (b, none) => .leaf b
    | _ => .leaf false
  | rem + 1, u, ρ =>
    match juntaNodeAction find cfg ρ (blocks u) with
    | (some (b, none), _) => .leaf b
    | (some (_, some i), some _) =>
      if h : i < cfg.2.1 then
        .node ⟨i, h⟩
          (buildJuntaTree find cfg blocks rem (2 * u) ((i, false) :: ρ))
          (buildJuntaTree find cfg blocks rem (2 * u + 1) ((i, true) :: ρ))
      else .leaf false
    | _ => .leaf false

/-- Single breadth-first queue step corresponding to one heap block `B`. -/
@[expose] def bfsStep {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (q : List (Option PathConstraint)) (B : Dense.System) :
    List (Option PathConstraint) × TreeEntry :=
  match q with
  | [] => ([], none)
  | none :: qt => (qt ++ [none, none], none)
  | some ρ :: qt =>
    match juntaNodeAction find cfg ρ B with
    | (e, some i) => (qt ++ [some ((i, false) :: ρ), some ((i, true) :: ρ)], e)
    | (e, none) => (qt ++ [none, none], e)

/-- Breadth-first streaming learner producing the heap-encoded tree entries for a list of
sample blocks. -/
@[expose] def juntaTreeNodes {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : List Dense.System) : List TreeEntry :=
  (blocks.foldl (fun acc B =>
    let res := bfsStep find cfg acc.1 B
    (res.1, res.2 :: acc.2)) ([some []], [])).2.reverse

/-- Slice a flat labeled sample of length `(2 ^ (k + 1) - 1) * N_node` into 1-indexed heap blocks
of length `N_node`. -/
@[expose] def heapBlocks {n k N_node : ℕ}
    (e : LabeledSample (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node)) :
    List Dense.System :=
  (List.range (2 ^ (k + 1) - 1)).map fun idx =>
    ((sampleSystem e).rows.drop (idx * N_node)).take N_node

/-- **The Lemma 6.37 decision-tree junta learner** [O'Donnell, p. 156][ODonnell2014]: runs the
breadth-first `juntaTreeNodes` algorithm on the `2 ^ (k + 1) - 1` disjoint blocks of `N_node`
examples, decodes the depth-`≤ k` decision tree, and evaluates it. -/
@[expose] def juntaTreeLearner {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (param : π) (n k m₀ M_find N_node : ℕ) :
    Learner (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node) :=
  fun e =>
    let nodes := juntaTreeNodes find (param, n, k, m₀, M_find)
      (heapBlocks (k := k) (N_node := N_node) e)
    (decodeHeapTree n nodes k 1).eval

private def heapPath {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : ℕ → Dense.System) : ℕ → Option PathConstraint
  | 0 => none
  | 1 => some []
  | u + 2 =>
    have : (u + 2) / 2 < u + 2 := by omega
    match heapPath find cfg blocks ((u + 2) / 2) with
    | none => none
    | some ρ =>
      match (juntaNodeAction find cfg ρ (blocks ((u + 2) / 2))).2 with
      | none => none
      | some i => some ((i, decide ((u + 2) % 2 = 1)) :: ρ)

private theorem heapPath_two_mul {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : ℕ → Dense.System) {u : ℕ} (hu : 1 ≤ u) :
    heapPath find cfg blocks (2 * u) =
      match heapPath find cfg blocks u with
      | none => none
      | some ρ =>
        match (juntaNodeAction find cfg ρ (blocks u)).2 with
        | none => none
        | some i => some ((i, false) :: ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h2 : 2 * (1 + m) = 2 * m + 2 := by omega
  rw [h2, heapPath]
  have hdiv : (2 * m + 2) / 2 = 1 + m := by omega
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  simp [hdiv, hmod]

private theorem heapPath_two_mul_add_one {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : ℕ → Dense.System) {u : ℕ} (hu : 1 ≤ u) :
    heapPath find cfg blocks (2 * u + 1) =
      match heapPath find cfg blocks u with
      | none => none
      | some ρ =>
        match (juntaNodeAction find cfg ρ (blocks u)).2 with
        | none => none
        | some i => some ((i, true) :: ρ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h2 : 2 * (1 + m) + 1 = (2 * m + 1) + 2 := by omega
  rw [h2, heapPath]
  have hdiv : (2 * m + 1 + 2) / 2 = 1 + m := by omega
  have hmod : (2 * m + 1 + 2) % 2 = 1 := by omega
  simp [hdiv, hmod]

private def heapEntry {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : ℕ → Dense.System) (u : ℕ) : TreeEntry :=
  match heapPath find cfg blocks u with
  | none => none
  | some ρ => (juntaNodeAction find cfg ρ (blocks u)).1

private theorem bfsFold_eq {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (blocks : ℕ → Dense.System) (L : List Dense.System)
    (t : ℕ) (acc₀ : List TreeEntry)
    (hL : ∀ j (hj : j < L.length), L[j] = blocks (t + 1 + j)) :
    L.foldl (fun acc B => let res := bfsStep find cfg acc.1 B; (res.1, res.2 :: acc.2))
        (List.ofFn (fun j : Fin (t + 1) => heapPath find cfg blocks (t + 1 + j.val)), acc₀) =
      (List.ofFn (fun j : Fin (t + L.length + 1) =>
          heapPath find cfg blocks (t + L.length + 1 + j.val)),
        (List.ofFn (fun j : Fin L.length => heapEntry find cfg blocks (t + 1 + j.val))).reverse ++
          acc₀) := by
  induction L generalizing t acc₀ with
  | nil => simp
  | cons B rest ih =>
    have hB : B = blocks (t + 1) := by simpa using hL 0 (Nat.succ_pos _)
    have hq_append :
        List.ofFn (fun j : Fin t => heapPath find cfg blocks (t + 1 + (j.val + 1))) ++
          [heapPath find cfg blocks (2 * (t + 1)), heapPath find cfg blocks (2 * (t + 1) + 1)] =
          List.ofFn (fun j : Fin (t + 2) => heapPath find cfg blocks (t + 2 + j.val)) := by
      apply List.ext_getElem (by simp)
      intro j h1 h2
      rw [List.getElem_append, List.getElem_ofFn]
      by_cases hjt : j < t
      · simp only [List.length_ofFn, hjt, ↓reduceDIte, List.getElem_ofFn]
        congr 1; omega
      · simp only [List.length_ofFn, hjt, ↓reduceDIte]
        have hj2 : j - t = 0 ∨ j - t = 1 := by simp at h2; omega
        rcases hj2 with h0 | h1'
        · simp only [h0, List.getElem_cons_zero]; congr 1; omega
        · simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
    have hstep :
        bfsStep find cfg
            (List.ofFn (fun j : Fin (t + 1) => heapPath find cfg blocks (t + 1 + j.val))) B =
          (List.ofFn (fun j : Fin (t + 2) => heapPath find cfg blocks (t + 2 + j.val)),
            heapEntry find cfg blocks (t + 1)) := by
      rw [List.ofFn_succ, hB]
      unfold bfsStep heapEntry
      have h0 : t + 1 + 0 = t + 1 := by omega
      simp only [Fin.val_zero, h0, Fin.val_succ]
      cases hp : heapPath find cfg blocks (t + 1) with
      | none =>
        have hc0 := heapPath_two_mul find cfg blocks (Nat.succ_pos t)
        have hc1 := heapPath_two_mul_add_one find cfg blocks (Nat.succ_pos t)
        simp only [hp, Nat.succ_eq_add_one] at hc0 hc1
        rw [← hq_append]
        simp only [hc0, hc1]
      | some ρ =>
        have hc0 := heapPath_two_mul find cfg blocks (Nat.succ_pos t)
        have hc1 := heapPath_two_mul_add_one find cfg blocks (Nat.succ_pos t)
        simp only [hp, Nat.succ_eq_add_one] at hc0 hc1
        rcases hact : juntaNodeAction find cfg ρ (blocks (t + 1)) with ⟨e, o⟩
        rw [hact] at hc0 hc1
        cases o with
        | none =>
          rw [← hq_append]
          simp only [hact, hc0, hc1]
        | some i =>
          rw [← hq_append]
          simp only [hact, hc0, hc1]
    simp only [List.foldl_cons, hstep]
    have hrest : ∀ j (hj : j < rest.length), rest[j] = blocks ((t + 1) + 1 + j) := by
      intro j hj
      have := hL (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [ih (t + 1) (heapEntry find cfg blocks (t + 1) :: acc₀) hrest]
    refine Prod.ext ?_ ?_
    · dsimp only
      apply List.ext_getElem (by simp [List.length_cons]; omega)
      intro j _ _
      simp only [List.getElem_ofFn]; congr 1; simp [List.length_cons]; omega
    · dsimp only
      rw [List.length_cons, List.ofFn_succ, List.reverse_cons, List.append_assoc]
      congr 2
      apply List.ext_getElem (by simp)
      intro j _ _
      simp only [List.getElem_ofFn, Fin.val_succ]; congr 1; omega

private theorem juntaNodeAction_fst_snd {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (cfg : π × ℕ × ℕ × ℕ × ℕ) (ρ : PathConstraint) (B : Dense.System) :
    (∀ b, (juntaNodeAction find cfg ρ B).1 = some (b, none) →
      (juntaNodeAction find cfg ρ B).2 = none) ∧
    (∀ b i, (juntaNodeAction find cfg ρ B).1 = some (b, some i) →
      (juntaNodeAction find cfg ρ B).2 = some i) := by
  unfold juntaNodeAction
  rcases cfg with ⟨param, n, k, m₀, M_find⟩
  dsimp only
  cases constTest ((filterRestriction n ρ B).take m₀) with
  | some b => simp
  | none =>
    dsimp only
    split_ifs
    · simp
    · cases find (param, (freeIndices n ρ).length, k - ρ.length,
        ((filterRestriction n ρ B).drop m₀).take M_find) with
      | none => simp
      | some j =>
        dsimp only
        cases (freeIndices n ρ)[j]? with
        | none => simp
        | some i => simp

/-- **BFS-to-recursion equivalence**: decoding the heap list produced by `juntaTreeNodes` recovers
the exact recursive decision tree `buildJuntaTree`. -/
theorem decodeHeapTree_juntaTreeNodes_eq {π : Type}
    (find : π × ℕ × ℕ × Dense.System → Option ℕ) (cfg : π × ℕ × ℕ × ℕ × ℕ)
    (blocks : ℕ → Dense.System) (blockList : List Dense.System)
    (hlen : 2 ^ (cfg.2.2.1 + 1) - 1 ≤ blockList.length)
    (hL : ∀ j (hj : j < blockList.length), blockList[j] = blocks (j + 1)) :
    decodeHeapTree cfg.2.1 (juntaTreeNodes find cfg blockList) cfg.2.2.1 1 =
      buildJuntaTree find cfg blocks cfg.2.2.1 1 [] := by
  have hnodes : juntaTreeNodes find cfg blockList =
      List.ofFn (fun j : Fin blockList.length => heapEntry find cfg blocks (j.val + 1)) := by
    unfold juntaTreeNodes
    have hinit : List.ofFn (fun j : Fin 1 => heapPath find cfg blocks (0 + 1 + j.val)) =
        [some []] := by
      rw [List.ofFn_succ, List.ofFn_zero]; simp [heapPath]
    have hfold := bfsFold_eq find cfg blocks blockList 0 []
      (fun j hj => by simpa [Nat.add_comm] using hL j hj)
    rw [hinit] at hfold
    rw [hfold]
    simp only [List.append_nil, List.reverse_reverse]
    apply List.ext_getElem (by simp)
    intro j _ _
    simp only [List.getElem_ofFn]; congr 1; omega
  have hget : ∀ u, 1 ≤ u → u ≤ blockList.length →
      (juntaTreeNodes find cfg blockList)[u - 1]? = some (heapEntry find cfg blocks u) := by
    intro u hu hle
    rw [hnodes, List.getElem?_ofFn]
    have hlt : u - 1 < blockList.length := by omega
    simp only [hlt, ↓reduceDIte, Nat.sub_add_cancel hu]
  have hrec : ∀ (rem u : ℕ) (ρ : PathConstraint), 1 ≤ u →
      (u + 1) * 2 ^ rem - 1 ≤ blockList.length →
      heapPath find cfg blocks u = some ρ →
      decodeHeapTree cfg.2.1 (juntaTreeNodes find cfg blockList) rem u =
        buildJuntaTree find cfg blocks rem u ρ := by
    intro rem
    induction rem with
    | zero =>
      intro u ρ hu hbound hp
      have hule : u ≤ blockList.length := by simp at hbound; omega
      simp only [decodeHeapTree, buildJuntaTree, hget u hu hule, heapEntry, hp]
      cases (juntaNodeAction find cfg ρ (blocks u)).1 with
      | none => rfl
      | some p => rcases p with ⟨b, o⟩; cases o <;> rfl
    | succ rem ih =>
      intro u ρ hu hbound hp
      have hpow : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_two_pow
      have hule : u ≤ blockList.length := by
        have h1 : u + 1 ≤ (u + 1) * 2 ^ (rem + 1) := Nat.le_mul_of_pos_right _ hpow
        omega
      simp only [decodeHeapTree, buildJuntaTree, hget u hu hule, heapEntry, hp]
      obtain ⟨_, hsome⟩ := juntaNodeAction_fst_snd find cfg ρ (blocks u)
      rcases hact : juntaNodeAction find cfg ρ (blocks u) with ⟨e, o⟩
      cases e with
      | none => simp
      | some p =>
        rcases p with ⟨b, oi⟩
        cases oi with
        | none => simp
        | some i =>
          have ho : o = some i := by simpa [hact] using hsome b i
          subst ho
          simp only
          split_ifs with hlt
          · have hb0 : (2 * u + 1) * 2 ^ rem - 1 ≤ blockList.length := by
              have h1 : (2 * u + 1) * 2 ^ rem ≤ (2 * (u + 1)) * 2 ^ rem :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (2 * (u + 1)) * 2 ^ rem = (u + 1) * 2 ^ (rem + 1) := by
                rw [pow_succ]; ring
              omega
            have hb1 : (2 * u + 1 + 1) * 2 ^ rem - 1 ≤ blockList.length := by
              have : (2 * u + 1 + 1) * 2 ^ rem = (u + 1) * 2 ^ (rem + 1) := by
                rw [pow_succ]; ring
              omega
            have hp0 : heapPath find cfg blocks (2 * u) = some ((i, false) :: ρ) := by
              simp only [heapPath_two_mul find cfg blocks hu, hp, hact]
            have hp1 : heapPath find cfg blocks (2 * u + 1) = some ((i, true) :: ρ) := by
              simp only [heapPath_two_mul_add_one find cfg blocks hu, hp, hact]
            rw [ih (2 * u) _ (by omega) hb0 hp0, ih (2 * u + 1) _ (by omega) hb1 hp1]
          · rfl
  have hb : (1 + 1) * 2 ^ cfg.2.2.1 - 1 ≤ blockList.length := by
    have : (1 + 1) * 2 ^ cfg.2.2.1 = 2 ^ (cfg.2.2.1 + 1) := by rw [pow_succ]; ring
    omega
  exact hrec cfg.2.2.1 1 [] le_rfl hb (by simp [heapPath])

private def subtreeNodes : ℕ → ℕ → Finset ℕ
  | 0, u => {u}
  | rem + 1, u => insert u (subtreeNodes rem (2 * u) ∪ subtreeNodes rem (2 * u + 1))

private theorem mem_subtreeNodes_bounds {rem u v : ℕ} (hv : v ∈ subtreeNodes rem u) :
    ∃ d ≤ rem, u * 2 ^ d ≤ v ∧ v < (u + 1) * 2 ^ d := by
  induction rem generalizing u with
  | zero =>
    simp only [subtreeNodes, Finset.mem_singleton] at hv
    exact ⟨0, le_rfl, by omega, by omega⟩
  | succ rem ih =>
    simp only [subtreeNodes, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | h0 | h1
    · exact ⟨0, Nat.zero_le _, by simp, by simp⟩
    · obtain ⟨d, hd, hlo, hhi⟩ := ih h0
      refine ⟨d + 1, Nat.succ_le_succ hd, ?_, ?_⟩
      · rw [pow_succ]; nlinarith
      · rw [pow_succ]; nlinarith
    · obtain ⟨d, hd, hlo, hhi⟩ := ih h1
      refine ⟨d + 1, Nat.succ_le_succ hd, ?_, ?_⟩
      · rw [pow_succ]; nlinarith
      · rw [pow_succ]; nlinarith

private theorem subtreeNodes_disjoint {rem u : ℕ} (hu : 1 ≤ u) :
    Disjoint (subtreeNodes rem (2 * u)) (subtreeNodes rem (2 * u + 1)) ∧
    u ∉ subtreeNodes rem (2 * u) ∧ u ∉ subtreeNodes rem (2 * u + 1) := by
  refine ⟨Finset.disjoint_left.mpr fun v h1 h2 => ?_, ?_, ?_⟩
  · obtain ⟨d₁, _, hlo₁, hhi₁⟩ := mem_subtreeNodes_bounds h1
    obtain ⟨d₂, _, hlo₂, hhi₂⟩ := mem_subtreeNodes_bounds h2
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · have hpow : 2 ^ (d₁ + 1) ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by decide) hlt
      have h1 : (2 * u + 1) * 2 ^ d₁ ≤ (2 * u) * 2 ^ (d₁ + 1) := by
        rw [pow_succ]; nlinarith
      have h2 : (2 * u) * 2 ^ (d₁ + 1) ≤ (2 * u + 1) * 2 ^ d₂ := by nlinarith
      omega
    · omega
    · have hpow : 2 ^ (d₂ + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hgt
      have h1 : (2 * u + 1 + 1) * 2 ^ d₂ ≤ (2 * u) * 2 ^ (d₂ + 1) := by
        rw [pow_succ]; nlinarith
      have h2 : (2 * u) * 2 ^ (d₂ + 1) ≤ (2 * u) * 2 ^ d₁ := Nat.mul_le_mul_left _ hpow
      omega
  · intro h
    obtain ⟨d, _, hlo, _⟩ := mem_subtreeNodes_bounds h
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    nlinarith
  · intro h
    obtain ⟨d, _, hlo, _⟩ := mem_subtreeNodes_bounds h
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    nlinarith

private theorem card_subtreeNodes_succ {rem u : ℕ} (hu : 1 ≤ u) :
    #(subtreeNodes (rem + 1) u) =
      1 + #(subtreeNodes rem (2 * u)) + #(subtreeNodes rem (2 * u + 1)) := by
  obtain ⟨hdisj, hn0, hn1⟩ := subtreeNodes_disjoint (rem := rem) hu
  have hnu : u ∉ subtreeNodes rem (2 * u) ∪ subtreeNodes rem (2 * u + 1) := by
    simp [hn0, hn1]
  rw [subtreeNodes, Finset.card_insert_of_notMem hnu, Finset.card_union_of_disjoint hdisj]
  omega

private theorem card_subtreeNodes {rem u : ℕ} (hu : 1 ≤ u) :
    #(subtreeNodes rem u) = 2 ^ (rem + 1) - 1 := by
  induction rem generalizing u with
  | zero => simp [subtreeNodes]
  | succ rem ih =>
    rw [card_subtreeNodes_succ hu, ih (by omega), ih (by omega)]
    have hpow : 1 ≤ 2 ^ (rem + 1) := Nat.one_le_two_pow
    rw [pow_succ]; omega

private theorem buildJuntaTree_congr_subtree {π : Type}
    (find : π × ℕ × ℕ × Dense.System → Option ℕ) (cfg : π × ℕ × ℕ × ℕ × ℕ)
    {blocks₁ blocks₂ : ℕ → Dense.System} {rem u : ℕ} {ρ : PathConstraint}
    (h : ∀ v ∈ subtreeNodes rem u, blocks₁ v = blocks₂ v) :
    buildJuntaTree find cfg blocks₁ rem u ρ = buildJuntaTree find cfg blocks₂ rem u ρ := by
  induction rem generalizing u ρ with
  | zero =>
    have hu : blocks₁ u = blocks₂ u := h u (by simp [subtreeNodes])
    simp only [buildJuntaTree, hu]
  | succ rem ih =>
    have hu : blocks₁ u = blocks₂ u := h u (by simp [subtreeNodes])
    have h0 : ∀ v ∈ subtreeNodes rem (2 * u), blocks₁ v = blocks₂ v :=
      fun v hv => h v (by simp [subtreeNodes, hv])
    have h1 : ∀ v ∈ subtreeNodes rem (2 * u + 1), blocks₁ v = blocks₂ v :=
      fun v hv => h v (by simp [subtreeNodes, hv])
    simp only [buildJuntaTree, hu]
    rcases juntaNodeAction find cfg ρ (blocks₂ u) with ⟨e, o⟩
    cases e with
    | none => rfl
    | some p =>
      rcases p with ⟨b, oi⟩
      cases oi with
      | none => rfl
      | some i =>
        cases o with
        | none => rfl
        | some _ =>
          dsimp only
          split_ifs
          · rw [ih h0, ih h1]
          · rfl

/-- Restricting a uniform tuple of `N` bit strings along an injection `φ : Fin M ↪ Fin N`
preserves uniform distribution on `Fin M → BitString n`. -/
theorem uniform_restrict_block_eq {n M N : ℕ} (φ : Fin M ↪ Fin N)
    (E : Set (Fin M → BitString n)) :
    ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure
      {x | (fun j => x (φ j)) ∈ E}).toReal =
      ((PMF.uniformOfFintype (Fin M → BitString n)).toOuterMeasure E).toReal := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, PMF.toOuterMeasure_uniformOfFintype_toReal]
  let A : Finset (Fin N) := Finset.univ.image φ
  let C : Finset (Fin N) := Aᶜ
  let splitEquiv : (Fin N → BitString n) ≃ (Fin M → BitString n) × (C → BitString n) :=
    { toFun := fun x => (fun j => x (φ j), fun c => x c.val)
      invFun := fun ⟨yA, yC⟩ t =>
        if hA : ∃ j : Fin M, φ j = t then yA hA.choose
        else yC ⟨t, Finset.mem_compl.mpr fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; exact hA ⟨j, hj⟩⟩
      left_inv := fun x => by
        funext t
        by_cases hA : ∃ j : Fin M, φ j = t
        · simp only [hA, ↓reduceDIte, hA.choose_spec]
        · simp only [hA, ↓reduceDIte]
      right_inv := fun ⟨yA, yC⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun c => ?_)
        · have hA : ∃ j' : Fin M, φ j' = φ j := ⟨j, rfl⟩
          have hch : hA.choose = j := φ.injective hA.choose_spec
          simp only [hA, ↓reduceDIte, hch]
        · have hnot : ¬∃ j : Fin M, φ j = c.val := by
            rintro ⟨j, hj⟩
            exact Finset.mem_compl.mp c.property (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
          simp only [hnot, ↓reduceDIte, Subtype.coe_eta] }
  let S : Finset (Fin N → BitString n) := Finset.univ.filter fun x => (fun j => x (φ j)) ∈ E
  let Efin : Finset (Fin M → BitString n) := Finset.univ.filter (· ∈ E)
  let subEquiv : {x // x ∈ S} ≃ {y // y ∈ Efin} × (C → BitString n) :=
    { toFun := fun ⟨x, hx⟩ =>
        (⟨(splitEquiv x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩,
         (splitEquiv x).2)
      invFun := fun ⟨⟨yA, hyA⟩, yC⟩ =>
        ⟨splitEquiv.symm (yA, yC), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h : (splitEquiv (splitEquiv.symm (yA, yC))).1 = yA :=
            congrArg Prod.fst (splitEquiv.apply_symm_apply (yA, yC))
          simpa [splitEquiv] using h.symm ▸ (Finset.mem_filter.mp hyA).2⟩⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (splitEquiv.symm_apply_apply x)
      right_inv := fun ⟨⟨yA, _⟩, yC⟩ => by
        have h := splitEquiv.apply_symm_apply (yA, yC)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (congrArg (Prod.snd : (Fin M → BitString n) × _ → _) h) }
  have hcardAll : Fintype.card (Fin N → BitString n) =
      Fintype.card (Fin M → BitString n) * Fintype.card (C → BitString n) := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
  have hcardS : #S = #Efin * Fintype.card (C → BitString n) := by
    rw [← Fintype.card_coe, Fintype.card_congr subEquiv, Fintype.card_prod, Fintype.card_coe]
  have hS_eq : #{x : Fin N → BitString n | x ∈ {y | (fun j => y (φ j)) ∈ E}} = #S := rfl
  have hE_eq : #{y : Fin M → BitString n | y ∈ E} = #Efin := rfl
  rw [hS_eq, hE_eq, hcardS, hcardAll]
  push_cast
  have hposC : (Fintype.card (C → BitString n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_right _ _ hposC

private theorem uniform_split_bad_le {n N : ℕ} {α : Type*} (S : Finset (Fin N))
    (choice : (S → BitString n) → Option α) (E : α → Set (Fin N → BitString n))
    (hindep : ∀ a x y, (∀ t ∉ S, x t = y t) → (x ∈ E a ↔ y ∈ E a))
    {p : ℝ} (hp : 0 ≤ p)
    (hE : ∀ a, ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure (E a)).toReal ≤ p) :
    ((PMF.uniformOfFintype (Fin N → BitString n)).toOuterMeasure
      {x | ∃ a, choice (fun s : S => x s.val) = some a ∧ x ∈ E a}).toReal ≤ p := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  let C : Finset (Fin N) := Sᶜ
  let combine (xS : S → BitString n) (xC : C → BitString n) : Fin N → BitString n :=
    fun t => if ht : t ∈ S then xS ⟨t, ht⟩ else xC ⟨t, Finset.mem_compl.mpr ht⟩
  let splitEquiv : (Fin N → BitString n) ≃ (S → BitString n) × (C → BitString n) :=
    { toFun := fun x => (fun s => x s.val, fun c => x c.val)
      invFun := fun ⟨xS, xC⟩ => combine xS xC
      left_inv := fun x => by funext t; by_cases ht : t ∈ S <;> simp [combine, ht]
      right_inv := fun ⟨xS, xC⟩ => by
        refine Prod.ext (funext fun s => ?_) (funext fun c => ?_)
        · simp [combine, s.property]
        · have hc : c.val ∉ S := Finset.mem_compl.mp c.property
          simp [combine, hc] }
  let Total : Finset (Fin N → BitString n) :=
    Finset.univ.filter fun x => ∃ a, choice (fun s : S => x s.val) = some a ∧ x ∈ E a
  let Slice (xS : S → BitString n) : Finset (C → BitString n) :=
    Finset.univ.filter fun xC => ∃ a, choice xS = some a ∧ combine xS xC ∈ E a
  have hcardTotal : #Total = ∑ xS : S → BitString n, #(Slice xS) := by
    calc #Total
        = ∑ x : Fin N → BitString n, if x ∈ Total then 1 else 0 := by simp
      _ = ∑ q : (S → BitString n) × (C → BitString n),
            if combine q.1 q.2 ∈ Total then 1 else 0 :=
          Fintype.sum_equiv splitEquiv _ _ fun x => by
            dsimp only [splitEquiv, Equiv.coe_fn_mk]
            have hinv : combine (fun s : S => x s.val) (fun c : C => x c.val) = x :=
              splitEquiv.symm_apply_apply x
            simp only [hinv]
      _ = ∑ xS : S → BitString n, ∑ xC : C → BitString n,
            if combine xS xC ∈ Total then 1 else 0 := Fintype.sum_prod_type _
      _ = ∑ xS : S → BitString n, #(Slice xS) := by
          refine Finset.sum_congr rfl fun xS _ => ?_
          simp only [Slice, Total, Finset.card_filter, Finset.mem_filter, Finset.mem_univ,
            true_and]
          refine Finset.sum_congr rfl fun xC _ => ?_
          have hfst : (fun s : S => combine xS xC s.val) = xS :=
            funext fun s => by simp [combine, s.property]
          simp [hfst]
  have hcardAll : Fintype.card (Fin N → BitString n) =
      Fintype.card (S → BitString n) * Fintype.card (C → BitString n) := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
  have hslice_bound (xS : S → BitString n) :
      (#(Slice xS) : ℝ) ≤ p * (Fintype.card (C → BitString n) : ℝ) := by
    cases hch : choice xS with
    | none =>
      have hemp : Slice xS = ∅ := by ext xC; simp [Slice, hch]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hp (Nat.cast_nonneg _)
    | some a =>
      have hEa := hE a
      rw [PMF.toOuterMeasure_uniformOfFintype_toReal] at hEa
      have hcardE : #{x : Fin N → BitString n | x ∈ E a} =
          Fintype.card (S → BitString n) * #(Slice xS) := by
        calc #{x : Fin N → BitString n | x ∈ E a}
            = ∑ x : Fin N → BitString n, if x ∈ E a then 1 else 0 := by simp
          _ = ∑ q : (S → BitString n) × (C → BitString n),
                if combine q.1 q.2 ∈ E a then 1 else 0 :=
              Fintype.sum_equiv splitEquiv _ _ fun x => by
                dsimp only [splitEquiv, Equiv.coe_fn_mk]
                simp only [show combine (fun s : S => x s.val) (fun c : C => x c.val) = x from
                  splitEquiv.symm_apply_apply x]
          _ = ∑ xS' : S → BitString n, ∑ xC : C → BitString n,
                if combine xS' xC ∈ E a then 1 else 0 := Fintype.sum_prod_type _
          _ = ∑ _xS' : S → BitString n, #(Slice xS) := by
              refine Finset.sum_congr rfl fun xS' _ => ?_
              simp only [Slice, hch, Option.some.injEq, exists_eq_left', Finset.card_filter]
              refine Finset.sum_congr rfl fun xC _ => ?_
              have hiff := hindep a (combine xS' xC) (combine xS xC) fun t ht => by
                simp [combine, ht]
              simp [hiff]
          _ = Fintype.card (S → BitString n) * #(Slice xS) := by simp
      rw [hcardE, hcardAll] at hEa
      push_cast at hEa
      have hposS : (Fintype.card (S → BitString n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [mul_div_mul_left _ _ hposS,
        div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hEa
      exact hEa
  have hT_eq : #{x : Fin N → BitString n |
      ∃ a, choice (fun s : S => x s.val) = some a ∧ x ∈ E a} = #Total := rfl
  simp only [Set.mem_ofPred_eq]
  rw [hT_eq, hcardTotal, hcardAll]
  push_cast
  have hsum : (∑ xS : S → BitString n, (#(Slice xS) : ℝ)) ≤
      (Fintype.card (S → BitString n) : ℝ) * (p * (Fintype.card (C → BitString n) : ℝ)) := by
    calc ∑ xS : S → BitString n, (#(Slice xS) : ℝ)
        ≤ ∑ _xS : S → BitString n, p * (Fintype.card (C → BitString n) : ℝ) :=
          Finset.sum_le_sum fun xS _ => hslice_bound xS
      _ = (Fintype.card (S → BitString n) : ℝ) * (p * (Fintype.card (C → BitString n) : ℝ)) := by
          simp
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **O'Donnell Lemma 6.37 & Exercise 6.31(c)** [O'Donnell, pp. 156, 168][ODonnell2014]:
given any relevant-coordinate finder `find` that succeeds on every nonconstant `k'`-junta
(`1 ≤ k' ≤ k`) on `BitString n'` (`n' ≤ n`) from `M_find` uniform examples with failure probability
at most `δ / (3 * 2 ^ (k + 1))`, `juntaTreeLearner` learns `juntaClass n k` **exactly** (uniform
error `0`) with confidence `1 - δ`. -/
theorem juntaTreeLearner_learns {π : Type} (find : π × ℕ × ℕ × Dense.System → Option ℕ)
    (param : π) {n k m₀ M_find N_node : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm₀_pos : 1 ≤ m₀)
    (hm₀_const : (2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ m₀)
    (hN_pos : 1 ≤ N_node)
    (hN_hits : 2 * 2 ^ k * (m₀ + M_find) ≤ N_node)
    (hN_tail : 2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) ≤ N_node)
    (hfind : ∀ {n' k' : ℕ}, n' ≤ n → 1 ≤ k' → k' ≤ k → ∀ g : BitString n' → Bool,
      IsJunta k' g → (∃ a b, g a ≠ g b) →
      ((PMF.uniformOfFintype (Fin M_find → BitString n')).toOuterMeasure
        {y | match find (param, n', k', (sampleSystem (examples g y)).rows) with
             | some j => ¬∃ hj : j < n', IsRelevant g ⟨j, hj⟩
             | none => True}).toReal ≤ δ / (3 * (2 : ℝ) ^ (k + 1))) :
    Learns (juntaTreeLearner find param n k m₀ M_find N_node) (juntaClass n k) 0 δ := by
  classical
  rw [learns_iff]
  intro f hf
  let N_tot := (2 ^ (k + 1) - 1) * N_node
  let cfg : π × ℕ × ℕ × ℕ × ℕ := (param, n, k, m₀, M_find)
  let δ_step : ℝ := δ / (3 * (2 : ℝ) ^ (k + 1))
  have hδ_step : 0 < δ_step := by positivity
  have hδ_step_le : δ_step ≤ δ / (2 : ℝ) ^ (k + 1) := by
    dsimp only [δ_step]
    exact div_le_div_of_nonneg_left hδ.le (by positivity)
      (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)])
  let blockEmb (u : ℕ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2 ^ (k + 1) - 1) : Fin N_node ↪ Fin N_tot :=
    ⟨fun t => ⟨(u - 1) * N_node + t.val, by
        have hlt : u - 1 < 2 ^ (k + 1) - 1 := by omega
        have hmul : (u - 1 + 1) * N_node ≤ N_tot := Nat.mul_le_mul_right N_node (by omega)
        nlinarith [t.isLt]⟩,
     fun a b hab => Fin.ext (by
       have := congrArg Fin.val hab; dsimp only at this; omega)⟩
  let blockAt (u : ℕ) (x : Fin N_tot → BitString n) : Fin N_node → BitString n :=
    if h : 1 ≤ u ∧ u ≤ 2 ^ (k + 1) - 1 then fun t => x (blockEmb u h.1 h.2 t)
    else fun _ _ => false
  let blockSys (x : Fin N_tot → BitString n) (u : ℕ) : Dense.System :=
    (sampleSystem (examples f (blockAt u x))).rows
  have hheapBlock (x : Fin N_tot → BitString n) (j : ℕ)
      (hj : j < (heapBlocks (k := k) (N_node := N_node) (examples f x)).length) :
      (heapBlocks (k := k) (N_node := N_node) (examples f x))[j] = blockSys x (j + 1) := by
    have hjlt : j < 2 ^ (k + 1) - 1 := by simpa [heapBlocks] using hj
    have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ 2 ^ (k + 1) - 1 := ⟨by omega, by omega⟩
    simp only [heapBlocks, List.getElem_map, List.getElem_range, blockSys, blockAt,
      hcond, and_self, ↓reduceDIte]
    apply List.ext_getElem
    · simp only [sampleSystem, List.length_take, List.length_drop, List.length_ofFn]
      have hmul : (j + 1) * N_node ≤ N_tot := Nat.mul_le_mul_right N_node (by omega)
      have : j * N_node + N_node = (j + 1) * N_node := by ring
      omega
    · intro t h1 h2
      simp only [sampleSystem, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        examples_apply, blockEmb, Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
  have htail_le : Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ k)) ≤ δ_step := by
    have harg : -(N_node : ℝ) / (2 * (4 : ℝ) ^ k) ≤ -Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
    calc Real.exp (-(N_node : ℝ) / (2 * (4 : ℝ) ^ k))
        ≤ Real.exp (-Real.log (3 * (2 : ℝ) ^ (k + 1) / δ)) := Real.exp_le_exp.mpr harg
      _ = δ_step := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hconst_le {n' k' : ℕ} {g : BitString n' → Bool} (hk' : k' ≤ k) (hg : IsJunta k' g)
      (hnc : ∃ a b, g a ≠ g b) :
      ((PMF.uniformOfFintype (Fin m₀ → BitString n')).toOuterMeasure
        {y | constTest (sampleSystem (examples g y)).rows ≠ none}).toReal ≤ δ_step := by
    apply constTest_nonconst_failure_le_delta hg hnc hδ_step
    have hpow : (2 : ℝ) ^ k' ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk'
    have hlog_eq : 2 / δ_step = 6 * (2 : ℝ) ^ (k + 1) / δ := by
      dsimp only [δ_step]; field_simp; ring
    rw [hlog_eq]
    by_cases hlog : 0 ≤ Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)
    · exact (mul_le_mul_of_nonneg_right hpow hlog).trans hm₀_const
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hlog)).trans
        (Nat.cast_nonneg _)
  have hconst_case {rem u : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)} {z : BitString n}
      (hu : 1 ≤ u) (hule : u ≤ 2 ^ (k + 1) - 1) (hρ : PathRepresents ρ P z) (hP : #P ≤ k)
      {b : Bool} (hb : ∀ y, subcubeRestrict P z f y = b) :
      ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
        {x | ∃ w : BitString n, (∀ i ∈ P, w i = z i) ∧
          (buildJuntaTree find cfg (blockSys x) rem u ρ).eval w ≠ f w}).toReal ≤
        (#(subtreeNodes rem u) : ℝ) * (δ / (2 : ℝ) ^ (k + 1)) := by
    have hsub : {x : Fin N_tot → BitString n | ∃ w : BitString n, (∀ i ∈ P, w i = z i) ∧
          (buildJuntaTree find cfg (blockSys x) rem u ρ).eval w ≠ f w} ⊆
        {x | (hitsList P z (blockAt u x)).length < m₀} := by
      intro x hx
      by_contra hge
      change ¬((hitsList P z (blockAt u x)).length < m₀) at hge
      have hge' : m₀ ≤ (hitsList P z (blockAt u x)).length := not_lt.mp hge
      obtain ⟨w, hwP, hne⟩ := hx
      have hfilt := filterRestriction_sampleSystem hρ f (blockAt u x)
      let y₀ : Fin m₀ → BitString (n - #P) :=
        fun j => (hitsList P z (blockAt u x))[j.val]'(lt_of_lt_of_le j.isLt hge')
      have htake : (filterRestriction n ρ (blockSys x u)).take m₀ =
          (sampleSystem (examples (fun _ => b) y₀)).rows := by
        dsimp only [blockSys]; rw [hfilt]
        apply List.ext_getElem
        · simp [List.length_take, List.length_map, sampleSystem, Nat.min_eq_left hge']
        · intro j h1 h2
          simp only [List.getElem_take, List.getElem_map, sampleSystem, List.getElem_ofFn,
            examples_apply, y₀, hb]
      have hct : constTest ((filterRestriction n ρ (blockSys x u)).take m₀) = some b := by
        rw [htake]; exact constTest_of_const hm₀_pos b y₀
      have heval : (buildJuntaTree find cfg (blockSys x) rem u ρ).eval w = b := by
        cases rem <;> simp [buildJuntaTree, juntaNodeAction, cfg, hct]
      have hfw : f w = b := by
        have := hb (dropCoords P w)
        rwa [subcubeRestrict, liftCoords_dropCoords hwP] at this
      exact hne (heval.trans hfw.symm)
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono
        (μ := (PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure) hsub)
    have hcond : 1 ≤ u ∧ u ≤ 2 ^ (k + 1) - 1 := ⟨hu, hule⟩
    have hmarg : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
          {x | (hitsList P z (blockAt u x)).length < m₀}).toReal =
        ((PMF.uniformOfFintype (Fin N_node → BitString n)).toOuterMeasure
          {y | (hitsList P z y).length < m₀}).toReal := by
      simpa [blockAt, hcond] using
        uniform_restrict_block_eq (blockEmb u hu hule) {y | (hitsList P z y).length < m₀}
    have hhits := uniform_card_hits_lt_le hP z hN_pos
      (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right m₀ M_find)) hN_hits)
    have hcard1 : (1 : ℝ) ≤ (#(subtreeNodes rem u) : ℝ) := by
      have hpos : 1 ≤ #(subtreeNodes rem u) := by
        rw [card_subtreeNodes hu]
        have : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
        rw [pow_succ]; omega
      exact_mod_cast hpos
    refine hmono.trans ?_
    rw [hmarg]
    exact (hhits.trans htail_le).trans
      (hδ_step_le.trans (le_mul_of_one_le_left (by positivity) hcard1))
  have hind : ∀ (rem u : ℕ) (ρ : PathConstraint) (P : Finset (Fin n)) (z : BitString n),
      1 ≤ u → (u + 1) * 2 ^ rem - 1 ≤ 2 ^ (k + 1) - 1 →
      PathRepresents ρ P z → ρ.length = #P → #P + rem = k → (∀ i ∈ P, IsRelevant f i) →
      ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
        {x | ∃ w : BitString n, (∀ i ∈ P, w i = z i) ∧
          (buildJuntaTree find cfg (blockSys x) rem u ρ).eval w ≠ f w}).toReal ≤
        (#(subtreeNodes rem u) : ℝ) * (δ / (2 : ℝ) ^ (k + 1)) := by
    intro rem
    induction rem with
    | zero =>
      intro u ρ P z hu hbound hρ hlen hsum hPrel
      have hule : u ≤ 2 ^ (k + 1) - 1 := by simp at hbound; omega
      have hsubJ := subcubeRestrict_isJunta hf hPrel z
      have hk0 : k - #P = 0 := by omega
      obtain ⟨b, hb⟩ := isConst_of_isJunta_zero (hk0 ▸ hsubJ.2)
      exact hconst_case hu hule hρ hsubJ.1 hb
    | succ rem ih =>
      intro u ρ P z hu hbound hρ hlen hsum hPrel
      have hule : u ≤ 2 ^ (k + 1) - 1 := by
        have h1 : u + 1 ≤ (u + 1) * 2 ^ (rem + 1) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
        omega
      have hsubJ := subcubeRestrict_isJunta hf hPrel z
      have hcond : 1 ≤ u ∧ u ≤ 2 ^ (k + 1) - 1 := ⟨hu, hule⟩
      by_cases hconst : ∃ b : Bool, ∀ y, subcubeRestrict P z f y = b
      · obtain ⟨b, hb⟩ := hconst
        exact hconst_case hu hule hρ hsubJ.1 hb
      · have hnc : ∃ a b, subcubeRestrict P z f a ≠ subcubeRestrict P z f b := by
          by_contra hall
          push Not at hall
          by_cases hne : Nonempty (BitString (n - #P))
          · exact hconst ⟨subcubeRestrict P z f hne.some, fun y => hall y hne.some⟩
          · exact hconst ⟨false, fun y => (hne ⟨y⟩).elim⟩
        let g := subcubeRestrict P z f
        let BadHits : Set (Fin N_tot → BitString n) :=
          {x | (hitsList P z (blockAt u x)).length < m₀ + M_find}
        let BadConst : Set (Fin N_tot → BitString n) :=
          {x | ∃ h : m₀ ≤ (hitsList P z (blockAt u x)).length,
            constTest (sampleSystem (examples g (fun j : Fin m₀ =>
              (hitsList P z (blockAt u x))[j.val]'(lt_of_lt_of_le j.isLt h)))).rows ≠ none}
        let BadFind : Set (Fin N_tot → BitString n) :=
          {x | ∃ h : m₀ + M_find ≤ (hitsList P z (blockAt u x)).length,
            match find (param, n - #P, k - #P,
                (sampleSystem (examples g (fun j : Fin M_find =>
                  (hitsList P z (blockAt u x))[m₀ + j.val]'(by
                    have := j.isLt; omega)))).rows) with
            | some j => ¬∃ hj : j < n - #P, IsRelevant g ⟨j, hj⟩
            | none => True}
        let S_u : Finset (Fin N_tot) := Finset.univ.image (blockEmb u hu hule)
        let blockFromS (xS : S_u → BitString n) : Fin N_node → BitString n :=
          fun t => xS ⟨blockEmb u hu hule t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
        let goodChoice (xS : S_u → BitString n) : Option {i : Fin n // IsRelevant f i ∧ i ∉ P} :=
          let y := blockFromS xS
          let B := (sampleSystem (examples f y)).rows
          match (juntaNodeAction find cfg ρ B).2 with
          | none => none
          | some i =>
            if h : ∃ hi : i < n, IsRelevant f ⟨i, hi⟩ ∧ ⟨i, hi⟩ ∉ P then
              some ⟨⟨i, h.choose⟩, h.choose_spec⟩
            else none
        let BadChild (c : {i : Fin n // IsRelevant f i ∧ i ∉ P}) : Set (Fin N_tot → BitString n) :=
          {x | ∃ w : BitString n, (∀ r ∈ insert c.val P, w r = Function.update z c.val false r) ∧
            (buildJuntaTree find cfg (blockSys x) rem (2 * u) ((c.val.val, false) :: ρ)).eval w ≠
              f w} ∪
          {x | ∃ w : BitString n, (∀ r ∈ insert c.val P, w r = Function.update z c.val true r) ∧
            (buildJuntaTree find cfg (blockSys x) rem (2 * u + 1) ((c.val.val, true) :: ρ)).eval w ≠
              f w}
        let BadChildren : Set (Fin N_tot → BitString n) :=
          {x | ∃ c, goodChoice (fun s : S_u => x s.val) = some c ∧ x ∈ BadChild c}
        have hcover : {x : Fin N_tot → BitString n | ∃ w : BitString n, (∀ i ∈ P, w i = z i) ∧
              (buildJuntaTree find cfg (blockSys x) (rem + 1) u ρ).eval w ≠ f w} ⊆
            BadHits ∪ BadConst ∪ BadFind ∪ BadChildren := by
          intro x hx
          by_cases hH : x ∈ BadHits
          · left; left; left; exact hH
          have hge : m₀ + M_find ≤ (hitsList P z (blockAt u x)).length := not_lt.mp hH
          have hge0 : m₀ ≤ (hitsList P z (blockAt u x)).length := by omega
          by_cases hC : x ∈ BadConst
          · left; left; right; exact hC
          by_cases hF : x ∈ BadFind
          · left; right; exact hF
          right
          have hfilt := filterRestriction_sampleSystem hρ f (blockAt u x)
          have htake : (filterRestriction n ρ (blockSys x u)).take m₀ =
              (sampleSystem (examples g (fun j : Fin m₀ =>
                (hitsList P z (blockAt u x))[j.val]'(lt_of_lt_of_le j.isLt hge0)))).rows := by
            dsimp only [blockSys]; rw [hfilt]
            apply List.ext_getElem
            · simp [List.length_take, List.length_map, sampleSystem, Nat.min_eq_left hge0]
            · intro j h1 h2
              simp [List.getElem_take, List.getElem_map, sampleSystem, g]
          have hct_none : constTest ((filterRestriction n ρ (blockSys x u)).take m₀) = none := by
            by_contra hne
            exact hC ⟨hge0, htake ▸ hne⟩
          have hslice : ((filterRestriction n ρ (blockSys x u)).drop m₀).take M_find =
              (sampleSystem (examples g (fun j : Fin M_find =>
                (hitsList P z (blockAt u x))[m₀ + j.val]'(by have := j.isLt; omega)))).rows := by
            dsimp only [blockSys]; rw [hfilt]
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop, List.length_map, sampleSystem,
                List.length_ofFn]
              omega
            · intro j h1 h2
              simp [List.getElem_take, List.getElem_drop, List.getElem_map, sampleSystem, g]
          have hfree := freeIndices_eq_ofFn_freeIdxEquiv hρ
          have hfreeLen : (freeIndices n ρ).length = n - #P := by rw [hfree, List.length_ofFn]
          have hlt_k : ¬(k ≤ #P) := by omega
          have hfind_ok : ∃ j, find (param, n - #P, k - #P,
              (sampleSystem (examples g (fun j : Fin M_find =>
                (hitsList P z (blockAt u x))[m₀ + j.val]'(by have := j.isLt; omega)))).rows) =
              some j ∧ ∃ hj : j < n - #P, IsRelevant g ⟨j, hj⟩ := by
            cases hres : find (param, n - #P, k - #P,
                (sampleSystem (examples g (fun j : Fin M_find =>
                  (hitsList P z (blockAt u x))[m₀ + j.val]'(by have := j.isLt; omega)))).rows) with
            | none => exact (hF ⟨hge, by simp [hres]⟩).elim
            | some j =>
              by_contra hbad
              push Not at hbad
              exact hF ⟨hge, by simpa [hres] using hbad j rfl⟩
          obtain ⟨j, hj_eq, hjlt, hjrel⟩ := hfind_ok
          have hfree_get : (freeIndices n ρ)[j]? = some (freeIdxEquiv P ⟨j, hjlt⟩).val.val := by
            rw [hfree, List.getElem?_ofFn]
            simp only [hjlt, ↓reduceDIte]
          let i : Fin n := (freeIdxEquiv P ⟨j, hjlt⟩).val
          have hirel : IsRelevant f i ∧ i ∉ P := isRelevant_lift_of_subcubeRestrict hjrel
          have hact : juntaNodeAction find cfg ρ (blockSys x u) =
              (some (false, some i.val), some i.val) := by
            unfold juntaNodeAction; dsimp only [cfg]
            simp only [hct_none, hlen, hlt_k, ↓reduceIte, hfreeLen, hslice, hj_eq, hfree_get]; rfl
          have hblockS : blockFromS (fun s : S_u => x s.val) = blockAt u x := by
            funext t; simp [blockFromS, blockAt, hcond]
          have hgood : goodChoice (fun s : S_u => x s.val) = some ⟨i, hirel⟩ := by
            dsimp only [goodChoice]; rw [hblockS]
            change (match (juntaNodeAction find cfg ρ (blockSys x u)).2 with
              | none => _ | some _ => _) = _
            rw [hact]
            have hex : ∃ hi : i.val < n, IsRelevant f ⟨i.val, hi⟩ ∧ ⟨i.val, hi⟩ ∉ P :=
              ⟨i.isLt, hirel⟩
            simp only [hex, ↓reduceDIte]
          refine ⟨⟨i, hirel⟩, hgood, ?_⟩
          obtain ⟨w, hwP, hne⟩ := hx
          have htree : buildJuntaTree find cfg (blockSys x) (rem + 1) u ρ =
              .node i (buildJuntaTree find cfg (blockSys x) rem (2 * u) ((i.val, false) :: ρ))
                (buildJuntaTree find cfg (blockSys x) rem (2 * u + 1) ((i.val, true) :: ρ)) := by
            dsimp only [buildJuntaTree, cfg]; rw [hact]; simp only [i.isLt, ↓reduceDIte]
          rw [htree] at hne
          have hwIns (b : Bool) (hwi : w i = b) :
              ∀ r ∈ insert i P, w r = Function.update z i b r := fun r hr => by
            rcases Finset.mem_insert.mp hr with rfl | hrP
            · simp [hwi]
            · rw [Function.update_of_ne (fun he : r = i => hirel.2 (he ▸ hrP))]; exact hwP r hrP
          cases hwi : w i with
          | false => left; exact ⟨w, hwIns false hwi, by simpa [DecisionTree.eval, hwi] using hne⟩
          | true => right; exact ⟨w, hwIns true hwi, by simpa [DecisionTree.eval, hwi] using hne⟩
        have hBadHits : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
            BadHits).toReal ≤ δ_step := by
          have hmarg : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
              BadHits).toReal = ((PMF.uniformOfFintype (Fin N_node → BitString n)).toOuterMeasure
              {y | (hitsList P z y).length < m₀ + M_find}).toReal := by
            simpa [BadHits, blockAt, hcond] using
              uniform_restrict_block_eq (blockEmb u hu hule)
                {y | (hitsList P z y).length < m₀ + M_find}
          rw [hmarg]; exact (uniform_card_hits_lt_le hsubJ.1 z hN_pos hN_hits).trans htail_le
        have hBadConst : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
            BadConst).toReal ≤ δ_step := by
          let Econst : Set (Fin m₀ → BitString (n - #P)) :=
            {y | constTest (sampleSystem (examples g y)).rows ≠ none}
          have hmarg : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
              BadConst).toReal = ((PMF.uniformOfFintype (Fin N_node → BitString n)).toOuterMeasure
              {y | ∃ h : m₀ ≤ (hitsList P z y).length,
                (fun j : Fin m₀ =>
                  (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ Econst}).toReal := by
            simpa [BadConst, Econst, blockAt, hcond] using
              uniform_restrict_block_eq (blockEmb u hu hule)
                {y | ∃ h : m₀ ≤ (hitsList P z y).length,
                  (fun j : Fin m₀ => (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ Econst}
          rw [hmarg]
          exact (uniform_hitsList_bad_le P z Econst).trans
            (hconst_le (Nat.sub_le k #P) hsubJ.2 hnc)
        have hBadFind : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
            BadFind).toReal ≤ δ_step := by
          let Efind : Set (Fin M_find → BitString (n - #P)) :=
            {y | match find (param, n - #P, k - #P, (sampleSystem (examples g y)).rows) with
                 | some j => ¬∃ hj : j < n - #P, IsRelevant g ⟨j, hj⟩
                 | none => True}
          let shiftEmb : Fin M_find ↪ Fin (m₀ + M_find) :=
            ⟨fun j => ⟨m₀ + j.val, Nat.add_lt_add_left j.isLt m₀⟩,
             fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)⟩
          let EfindFull : Set (Fin (m₀ + M_find) → BitString (n - #P)) :=
            {y | (fun j : Fin M_find => y (shiftEmb j)) ∈ Efind}
          have hsetEq : BadFind = {x | (fun t : Fin N_node => x (blockEmb u hu hule t)) ∈
              {y | ∃ h : m₀ + M_find ≤ (hitsList P z y).length,
                (fun j : Fin (m₀ + M_find) =>
                  (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ EfindFull}} := by
            ext x
            simp only [BadFind, EfindFull, Efind, shiftEmb, blockAt, hcond, and_self, ↓reduceDIte,
              Set.mem_ofPred_eq]
            rfl
          have hmarg : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
              BadFind).toReal = ((PMF.uniformOfFintype (Fin N_node → BitString n)).toOuterMeasure
              {y | ∃ h : m₀ + M_find ≤ (hitsList P z y).length,
                (fun j : Fin (m₀ + M_find) =>
                  (hitsList P z y)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ EfindFull}).toReal := by
            rw [hsetEq]; exact uniform_restrict_block_eq (blockEmb u hu hule) _
          rw [hmarg]; refine (uniform_hitsList_bad_le P z EfindFull).trans ?_
          rw [uniform_restrict_block_eq shiftEmb Efind]
          exact hfind (Nat.sub_le n #P) (by omega) (Nat.sub_le k #P) g hsubJ.2 hnc
        have hBadChildren : ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
            BadChildren).toReal ≤
            (#(subtreeNodes rem (2 * u)) + #(subtreeNodes rem (2 * u + 1)) : ℝ) *
              (δ / (2 : ℝ) ^ (k + 1)) := by
          apply uniform_split_bad_le S_u goodChoice BadChild
          · intro c x y hxy
            have hdisj := subtreeNodes_disjoint (rem := rem) hu
            have hcongr (v : ℕ) (hv : v ≠ u) : blockSys x v = blockSys y v := by
              dsimp only [blockSys, blockAt]
              split_ifs with h
              · have hfun : (fun t : Fin N_node => x (blockEmb v h.1 h.2 t)) =
                    (fun t : Fin N_node => y (blockEmb v h.1 h.2 t)) := by
                  funext t; apply hxy; intro hmem
                  obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hmem
                  have hv_eq : (u - 1) * N_node + t'.val = (v - 1) * N_node + t.val :=
                    congrArg Fin.val ht'
                  rcases lt_or_gt_of_ne (show u - 1 ≠ v - 1 by omega) with hlt | hgt
                  · have := Nat.mul_le_mul_right N_node hlt; nlinarith [t'.isLt]
                  · have := Nat.mul_le_mul_right N_node hgt; nlinarith [t.isLt]
                rw [hfun]
              · rfl
            have ht0 := buildJuntaTree_congr_subtree find cfg (rem := rem) (u := 2 * u)
              (ρ := (c.val.val, false) :: ρ) fun v hv => hcongr v fun he => hdisj.2.1 (he ▸ hv)
            have ht1 := buildJuntaTree_congr_subtree find cfg (rem := rem) (u := 2 * u + 1)
              (ρ := (c.val.val, true) :: ρ) fun v hv => hcongr v fun he => hdisj.2.2 (he ▸ hv)
            simp only [BadChild, Set.mem_union, Set.mem_ofPred_eq, ht0, ht1]
          · positivity
          · intro c
            have hcardIns : #(insert c.val P) = #P + 1 := Finset.card_insert_of_notMem c.property.2
            have hlenIns (b : Bool) : ((c.val.val, b) :: ρ).length = #(insert c.val P) := by
              simp [hlen, hcardIns]
            have hrelIns : ∀ r ∈ insert c.val P, IsRelevant f r := fun r hr => by
              rcases Finset.mem_insert.mp hr with rfl | hrP
              · exact c.property.1
              · exact hPrel r hrP
            have hpow : (2 * (u + 1)) * 2 ^ rem = (u + 1) * 2 ^ (rem + 1) := by
              rw [pow_succ]; ring
            have hb0 : (2 * u + 1) * 2 ^ rem - 1 ≤ 2 ^ (k + 1) - 1 := by
              have := Nat.mul_le_mul_right (2 ^ rem) (show 2 * u + 1 ≤ 2 * (u + 1) by omega); omega
            have hb1 : (2 * u + 1 + 1) * 2 ^ rem - 1 ≤ 2 ^ (k + 1) - 1 := by
              have : 2 * u + 1 + 1 = 2 * (u + 1) := by omega
              rw [this, hpow]; exact hbound
            have h0 := ih (2 * u) ((c.val.val, false) :: ρ) (insert c.val P)
              (Function.update z c.val false) (by omega) hb0
              (pathRepresents_cons hρ c.property.2 false) (hlenIns false) (by omega) hrelIns
            have h1 := ih (2 * u + 1) ((c.val.val, true) :: ρ) (insert c.val P)
              (Function.update z c.val true) (by omega) hb1
              (pathRepresents_cons hρ c.property.2 true) (hlenIns true) (by omega) hrelIns
            have hu_le := MeasureTheory.measure_union_le
              (μ := (PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure)
              {x | ∃ w : BitString n,
                (∀ r ∈ insert c.val P, w r = Function.update z c.val false r) ∧
                (buildJuntaTree find cfg (blockSys x) rem (2 * u)
                  ((c.val.val, false) :: ρ)).eval w ≠ f w}
              {x | ∃ w : BitString n,
                (∀ r ∈ insert c.val P, w r = Function.update z c.val true r) ∧
                (buildJuntaTree find cfg (blockSys x) rem (2 * u + 1)
                  ((c.val.val, true) :: ρ)).eval w ≠ f w}
            calc ((PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
                    (BadChild c)).toReal
                ≤ _ := ENNReal.toReal_mono
                    (ENNReal.add_ne_top.mpr
                      ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩) hu_le
              _ = _ + _ := ENNReal.toReal_add
                    (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
              _ ≤ (#(subtreeNodes rem (2 * u)) : ℝ) * (δ / (2 : ℝ) ^ (k + 1)) +
                    (#(subtreeNodes rem (2 * u + 1)) : ℝ) * (δ / (2 : ℝ) ^ (k + 1)) :=
                    add_le_add h0 h1
              _ = (#(subtreeNodes rem (2 * u)) + #(subtreeNodes rem (2 * u + 1)) : ℝ) *
                    (δ / (2 : ℝ) ^ (k + 1)) := by ring
        let μ := (PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure
        have hunion3 (A B : Set (Fin N_tot → BitString n)) :
            (μ (A ∪ B)).toReal ≤ (μ A).toReal + (μ B).toReal :=
          (ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr
              ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
            (MeasureTheory.measure_union_le A B)).trans_eq
            (ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _))
        have htot : (μ {x | ∃ w : BitString n, (∀ i ∈ P, w i = z i) ∧
              (buildJuntaTree find cfg (blockSys x) (rem + 1) u ρ).eval w ≠ f w}).toReal ≤
            (μ BadHits).toReal + (μ BadConst).toReal + (μ BadFind).toReal +
              (μ BadChildren).toReal := by
          have hm := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono (μ := μ) hcover)
          linarith [hm, hunion3 (BadHits ∪ BadConst ∪ BadFind) BadChildren,
            hunion3 (BadHits ∪ BadConst) BadFind, hunion3 BadHits BadConst]
        have hcardEq : (#(subtreeNodes (rem + 1) u) : ℝ) =
            1 + (#(subtreeNodes rem (2 * u)) : ℝ) + (#(subtreeNodes rem (2 * u + 1)) : ℝ) := by
          exact_mod_cast card_subtreeNodes_succ hu
        have h3δ : δ_step + δ_step + δ_step = δ / (2 : ℝ) ^ (k + 1) := by
          dsimp only [δ_step]; ring
        rw [hcardEq]; linarith
  have hroot := hind k 1 [] ∅ (fun _ => false) le_rfl
    (by rw [show (1 + 1) * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring])
    (pathRepresents_nil _) rfl (by simp) (by simp)
  have hsubRoot : {x : Fin N_tot → BitString n |
      0 < uniformError f (juntaTreeLearner find param n k m₀ M_find N_node (examples f x))} ⊆
      {x | ∃ w : BitString n, (∀ i ∈ (∅ : Finset (Fin n)), w i = false) ∧
        (buildJuntaTree find cfg (blockSys x) k 1 []).eval w ≠ f w} := by
    intro x hx
    change 0 < uniformError f
      (juntaTreeLearner find param n k m₀ M_find N_node (examples f x)) at hx
    by_contra hnone
    change ¬∃ w : BitString n, (∀ i ∈ (∅ : Finset (Fin n)), w i = false) ∧
      (buildJuntaTree find cfg (blockSys x) k 1 []).eval w ≠ f w at hnone
    push Not at hnone
    have heq : juntaTreeLearner find param n k m₀ M_find N_node (examples f x) = f := by
      funext w
      have hdec := decodeHeapTree_juntaTreeNodes_eq find cfg (blockSys x)
        (heapBlocks (k := k) (N_node := N_node) (examples f x))
        (by dsimp only [cfg]; simp [heapBlocks]) (hheapBlock x)
      dsimp only [juntaTreeLearner]; rw [hdec]; exact hnone w (by simp)
    rw [heq, uniformError_self] at hx; exact lt_irrefl 0 hx
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono
      (μ := (PMF.uniformOfFintype (Fin N_tot → BitString n)).toOuterMeasure) hsubRoot)
  have hcardRoot : (#(subtreeNodes k 1) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    rw [card_subtreeNodes le_rfl]; exact_mod_cast Nat.sub_le (2 ^ (k + 1)) 1
  have hfinal : (#(subtreeNodes k 1) : ℝ) * (δ / (2 : ℝ) ^ (k + 1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right hcardRoot (by positivity)).trans_eq
      (mul_div_cancel₀ δ (by positivity))
  exact (hmono.trans hroot).trans hfinal

end DecisionTreeReduction

end Cslib.MachineLearning.UniformLearning
