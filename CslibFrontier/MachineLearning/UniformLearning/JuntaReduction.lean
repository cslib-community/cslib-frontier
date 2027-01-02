/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
public import CslibFrontier.Computability.PropertyTesting.Boolean.JuntaAndDictatorPincer
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
import CslibFrontier.Computability.Complexity.Problems.XORSAT.DenseSolve
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing exact `k`-junta learning to relevant-coordinate finding

Formalizes [O'Donnell, Lemma 6.37, p. 156][ODonnell2014] and its three-part proof outline in
[O'Donnell, Exercise 6.31(a)–(c), pp. 167–168][ODonnell2014], together with native multi-tape
Turing machine (`ComputableInOWithOutput`) bounds:

1. **Constant testing (Exercise 6.31(a)):** `constTest` checks whether all labels in a batch of
   `m₀` examples agree. On constant functions (`1 ≤ m₀`), it returns the exact constant value with
   probability `1` (`constTest_of_const`); on any nonconstant `k`-junta, it mistakenly reports a
   constant with probability at most `2 * exp (-m₀ / 2 ^ k)` (`constTest_nonconst_failure_le`),
   running in native multi-tape TM time linear in `m₀` times `poly(n)` (`computableInO_constTest`).
2. **Subcube restriction sampling (Exercise 6.31(b)):** Given a set `P` of fixed relevant
   coordinates (`#P ≤ k`) and values `z`, `dropCoords P` projects the subcube
   `{x | ∀ i ∈ P, x i = z i}` bijectively onto `BitString (n - #P)`, producing exact i.i.d.
   uniform examples of the `(k - #P)`-junta `subcubeRestrict P z f` (`subcubeRestrict_isJunta`,
   `uniform_hitsList_bad_le`), with insufficient-hit probability at most `exp (-N_draw / (2 * 4 ^ k))`
   whenever `2 * 2 ^ k * M ≤ N_draw` (`uniform_card_hits_lt_le`), and native multi-tape TM
   filtering time linear in `N_draw` times `poly(n, k)` (`computableInO_filterRestriction`).
3. **Decision-tree reduction (Lemma 6.37 / Exercise 6.31(c)):** Given any relevant-coordinate finder
   `find` succeeding on nonconstant `k'`-juntas (`1 ≤ k' ≤ k`) with failure probability at most
   `δ / (3 * 2 ^ (k + 1))`, `juntaTreeLearner` builds a depth-`≤ k` decision tree using disjoint
   sample blocks at the `2 ^ (k + 1) - 1` heap-indexed tree positions, achieving exact `0`-error
   learning (`juntaTreeLearner_learns`). The breadth-first streaming implementation
   `juntaTreeNodes` produces the exact same tree (`decodeHeapTree_juntaTreeNodes_eq`) in native
   multi-tape TM time `O(2 ^ k * (poly(2 ^ k, n, |param|) + N_node * poly(n, k) + T_find))`
   (`computableInO_juntaTreeNodes`).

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
  `.constTest_nonconst_failure_le`, `.computableInO_constTest`: Exercise 6.31(a).
* `Cslib.MachineLearning.UniformLearning.subcubeRestrict_isJunta`,
  `.isRelevant_lift_of_subcubeRestrict`, `.uniform_hitsList_bad_le`,
  `.uniform_card_hits_lt_le`, `.computableInO_filterRestriction`: Exercise 6.31(b).
* `Cslib.MachineLearning.UniformLearning.juntaTreeLearner_learns`,
  `.decodeHeapTree_juntaTreeNodes_eq`, `.computableInO_juntaTreeNodes`:
  Lemma 6.37 and Exercise 6.31(c).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.5–6.6, Lemma 6.37 and Exercise 6.31,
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

/-- Canonical order-preserving bijection from `Fin (n - #P)` to the free coordinates `{i // i ∉ P}`. -/
@[expose] noncomputable def freeIdxEquiv {n : ℕ} (P : Finset (Fin n)) :
    Fin (n - #P) ≃ {i : Fin n // i ∉ P} :=
  have hcard : #(Pᶜ) = n - #P := by rw [Finset.card_compl, Fintype.card_fin]
  { toFun := fun j =>
      ⟨Pᶜ.orderEmbOfFin hcard j, Finset.mem_compl.mp (Pᶜ.orderEmbOfFin_mem hcard j)⟩
    invFun := fun i =>
      (Pᶜ.orderIsoOfFin hcard).symm ⟨i.1, Finset.mem_compl.mpr i.2⟩
    left_inv := fun j => by
      simpa [Finset.orderEmbOfFin] using (Pᶜ.orderIsoOfFin hcard).symm_apply_apply j
    right_inv := fun i => by
      ext
      simpa [Finset.orderEmbOfFin] using
        congrArg Subtype.val ((Pᶜ.orderIsoOfFin hcard).apply_symm_apply
          ⟨i.1, Finset.mem_compl.mpr i.2⟩) }

/-- Project `x : BitString n` onto the `n - #P` free coordinates outside `P`. -/
@[expose] noncomputable def dropCoords {n : ℕ} (P : Finset (Fin n)) (x : BitString n) :
    BitString (n - #P) :=
  fun j => x (freeIdxEquiv P j).1

/-- Lift `y : BitString (n - #P)` back to `BitString n` by setting coordinates in `P` to `z`. -/
@[expose] noncomputable def liftCoords {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (y : BitString (n - #P)) : BitString n :=
  fun i => if h : i ∈ P then z i else y ((freeIdxEquiv P).symm ⟨i, h⟩)

/-- Subcube restriction of `f : BitString n → Bool` fixing coordinates in `P` to `z` and
dropping them to obtain a function on `BitString (n - #P)`. -/
@[expose] noncomputable def subcubeRestrict {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (f : BitString n → Bool) : BitString (n - #P) → Bool :=
  fun y => f (liftCoords P z y)

@[simp] theorem dropCoords_liftCoords {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (y : BitString (n - #P)) :
    dropCoords P (liftCoords P z y) = y := by
  funext j
  simp [dropCoords, liftCoords, (freeIdxEquiv P j).2]

theorem liftCoords_dropCoords {n : ℕ} {P : Finset (Fin n)} {z x : BitString n}
    (hx : ∀ i ∈ P, x i = z i) :
    liftCoords P z (dropCoords P x) = x := by
  funext i
  by_cases hi : i ∈ P
  · simp [liftCoords, hi, hx i hi]
  · simp [liftCoords, dropCoords, hi]

theorem liftCoords_mem {n : ℕ} (P : Finset (Fin n)) (z : BitString n) (y : BitString (n - #P))
    {i : Fin n} (hi : i ∈ P) :
    liftCoords P z y i = z i := by
  simp [liftCoords, hi]

theorem liftCoords_update {n : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (y : BitString (n - #P)) (j : Fin (n - #P)) (b : Bool) :
    liftCoords P z (Function.update y j b) =
      Function.update (liftCoords P z y) (freeIdxEquiv P j).1 b := by
  funext i
  by_cases hi : i ∈ P
  · have hne : i ≠ (freeIdxEquiv P j).1 := fun h => (freeIdxEquiv P j).2 (h ▸ hi)
    simp [liftCoords, hi, hne]
  · by_cases hij : i = (freeIdxEquiv P j).1
    · subst hij
      simp [liftCoords, (freeIdxEquiv P j).2]
    · have hne' : (freeIdxEquiv P).symm ⟨i, hi⟩ ≠ j := by
        intro h
        apply hij
        have := congrArg (fun u => (freeIdxEquiv P u).1) h
        simpa using this.symm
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
  let J' : Finset (Fin (n - #P)) := Finset.univ.filter fun j => (freeIdxEquiv P j).1 ∈ J \ P
  have hcardJ' : #J' ≤ k - #P := by
    have hinj : Set.InjOn (fun j : Fin (n - #P) => (freeIdxEquiv P j).1) (J' : Set _) :=
      fun a _ b _ h => (freeIdxEquiv P).injective (Subtype.ext h)
    have hsub : J'.image (fun j => (freeIdxEquiv P j).1) ⊆ J \ P := by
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
    refine ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hi, hiP⟩⟩

/-- Any coordinate relevant to `subcubeRestrict P z f` lifts to a relevant coordinate of `f`
outside `P`. -/
theorem isRelevant_lift_of_subcubeRestrict {n : ℕ} {P : Finset (Fin n)} {z : BitString n}
    {f : BitString n → Bool} {j : Fin (n - #P)}
    (hj : IsRelevant (subcubeRestrict P z f) j) :
    IsRelevant f (freeIdxEquiv P j).1 ∧ (freeIdxEquiv P j).1 ∉ P := by
  refine ⟨?_, (freeIdxEquiv P j).2⟩
  obtain ⟨y, hy⟩ := hj
  refine ⟨liftCoords P z y, ?_⟩
  have hbit : liftCoords P z y (freeIdxEquiv P j).1 = y j := by
    simp [liftCoords, (freeIdxEquiv P j).2]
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
    simp only [sampleSystem, List.ofFn_succ, constTest, examples_apply, List.all_ofFn,
      beq_self_eq_true, decide_true, ↓reduceIte]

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
    simp [Fintype.card_fun]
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
  have hcard_all : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp [Fintype.card_fun]
  have hsumR : (#{x : BitString n | f x = b} : ℝ) + #{x : BitString n | f x = !b} = (2 : ℝ) ^ n := by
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
    rw [hE, OuterMeasure.empty, ENNReal.toReal_zero]
    positivity
  have hsub : {x : Fin m₀ → BitString n |
      constTest (sampleSystem (examples f x)).rows ≠ none} ⊆
      {x | ∀ j : Fin m₀, f (x j) = false} ∪ {x | ∀ j : Fin m₀, f (x j) = true} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rcases Nat.exists_eq_succ_of_ne_zero hm₀ with ⟨m', rfl⟩
    simp only [sampleSystem, List.ofFn_succ, constTest, examples_apply, List.all_ofFn,
      decide_eq_true_eq] at hx
    split_ifs at hx with hall
    · cases h0 : f (x 0)
      · left
        intro j
        refine Fin.cases h0 (fun j' => ?_) j
        have := hall j'; simp only [beq_iff_eq] at this; exact this.trans h0
      · right
        intro j
        refine Fin.cases h0 (fun j' => ?_) j
        have := hall j'; simp only [beq_iff_eq] at this; exact this.trans h0
    · exact absurd rfl hx
  have hbound (b : Bool) :
      ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
        {x | ∀ j : Fin m₀, f (x j) = b}).toReal ≤ Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
    rw [← PMF.pi_uniformOfFintype, PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow]
    have h1 := uniform_eq_le_one_sub_two_pow_of_nonconst_isJunta hf hnc b
    have h0 : 0 ≤ ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {y | f y = b}).toReal :=
      ENNReal.toReal_nonneg
    have hexp : 1 - 1 / (2 : ℝ) ^ k ≤ Real.exp (-(1 / (2 : ℝ) ^ k)) := by
      have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ k)); linarith
    calc _ ≤ (Real.exp (-(1 / (2 : ℝ) ^ k))) ^ m₀ :=
          pow_le_pow_left₀ h0 (h1.trans hexp) m₀
      _ = Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hle := MeasureTheory.measure_mono hsub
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

/-- Native multi-tape Turing machine complexity of `constTest`: runs in a single streaming pass
over `rows`, taking time and space `O((rows.length + 1) * (maxRowWidth rows + 1) ^ D)`. -/
theorem computableInO_constTest :
    ∃ D : ℕ, ComputableInOWithOutput constTest Dense.encSystem (encOption encBool)
      (fun rows => (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ D)
      (fun rows => (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ D) := by
  let next : (Bool × Bool) × Dense.Row → Bool × Bool :=
    fun p => (p.1.1 || !p.2.rhs, p.1.2 || p.2.rhs)
  let finish : Bool × Bool → Option Bool :=
    fun s => if s.1 && !s.2 then some false else if !s.1 && s.2 then some true else none
  have hfold_eq : ∀ rows : Dense.System,
      finish (rows.foldl (fun s r => next (s, r)) (false, false)) = constTest rows := by
    intro rows
    have haux : ∀ (G : Dense.System) (s : Bool × Bool),
        G.foldl (fun acc r => next (acc, r)) s =
          (s.1 || G.any (fun r => !r.rhs), s.2 || G.any (fun r => r.rhs)) := by
      intro G; induction G with
      | nil => intro s; simp
      | cons r G ih => intro s; simp only [List.foldl_cons, ih, next, List.any_cons, Bool.or_assoc]
    rw [haux]
    cases rows with
    | nil => simp [finish, constTest]
    | cons r rest =>
      simp only [Bool.false_or, List.any_cons, constTest, finish]
      cases hr : r.rhs
      · by_cases hall : rest.all fun e => e.rhs == false
        · have hany : rest.any (fun e => e.rhs) = false :=
            List.any_eq_false.mpr fun e he => by simpa using List.all_eq_true.mp hall e he
          simp [hall, hany]
        · have hany : rest.any (fun e => e.rhs) = true := by
            rw [Bool.eq_false_iff, List.all_eq_true] at hall; push_neg at hall
            obtain ⟨e, he, hne⟩ := hall
            exact List.any_eq_true.mpr ⟨e, he, by cases hre : e.rhs <;> simp_all⟩
          simp [hall, hany]
      · by_cases hall : rest.all fun e => e.rhs == true
        · have hany : rest.any (fun e => !e.rhs) = false :=
            List.any_eq_false.mpr fun e he => by simpa using List.all_eq_true.mp hall e he
          simp [hall, hany]
        · have hany : rest.any (fun e => !e.rhs) = true := by
            rw [Bool.eq_false_iff, List.all_eq_true] at hall; push_neg at hall
            obtain ⟨e, he, hne⟩ := hall
            exact List.any_eq_true.mpr ⟨e, he, by cases hre : e.rhs <;> simp_all⟩
          simp [hall, hany]
  have hnext : ComputableInPolyTime next (encProd (encProd encBool encBool) Dense.encRow)
      (encProd encBool encBool) := by unfold next; polytime
  have hfinish : ComputableInPolyTime finish (encProd encBool encBool) (encOption encBool) := by
    unfold finish; polytime
  let lMax : (Bool × Bool) × Dense.System → ℕ := fun p => 2 * Dense.maxRowWidth p.2 + 5
  obtain ⟨D, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := Dense.encRow) (encS := encProd encBool encBool) (encOut := encOption encBool)
    hnext hfinish (lMax := lMax)
    (fun p j _ => by dsimp only [lMax]; enc_len)
    (fun p j hj => by
      have := Dense.length_encRow_le_of_mem (List.getElem_mem hj); dsimp only [lMax]; omega)
  have hpair : ComputableInOWithOutput (fun rows : Dense.System => ((false, false), rows))
      Dense.encSystem (encProd (encProd encBool encBool) Dense.encSystem)
      (fun rows => (Dense.encSystem rows).length) (fun rows => (Dense.encSystem rows).length) := by
    have h0 := (ComputableInOWithOutput.constZero (encIn := Dense.encSystem)
      (encMid := encProd encBool encBool) (false, false)).prod ComputableInOWithOutput.id'
    exact h0.mono 2 (fun _ => by omega) (fun _ => by omega)
  have hcomp := (hsf.comp hpair).of_enc_eq fun rows => congrArg (encOption encBool) (hfold_eq rows)
  have hbound (rows : Dense.System) :
      (Dense.encSystem rows).length + (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        (7 ^ max D 1 + 6) * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1 + 1) := by
    have hsys := Dense.length_encSystem_le rows
    have hD1 : Dense.maxRowWidth rows + 1 ≤ (Dense.maxRowWidth rows + 1) ^ max D 1 :=
      Nat.le_self_pow (by omega) _
    have hpow : (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1 := by
      have h1 : 2 * Dense.maxRowWidth rows + 5 + 1 ≤ 7 * (Dense.maxRowWidth rows + 1) := by omega
      calc (2 * Dense.maxRowWidth rows + 5 + 1) ^ D
          ≤ (7 * (Dense.maxRowWidth rows + 1)) ^ D := Nat.pow_le_pow_left h1 D
        _ ≤ (7 * (Dense.maxRowWidth rows + 1)) ^ max D 1 :=
            Nat.pow_le_pow_right (by omega) (le_max_left D 1)
        _ = 7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1 := Nat.mul_pow _ _ _
    have h5 : (Dense.encSystem rows).length ≤
        5 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by
      have h4 : 4 * Dense.maxRowWidth rows + 5 ≤ 5 * (Dense.maxRowWidth rows + 1) := by omega
      calc (Dense.encSystem rows).length
          ≤ rows.length * (4 * Dense.maxRowWidth rows + 5) := hsys
        _ ≤ rows.length * (5 * (Dense.maxRowWidth rows + 1)) := Nat.mul_le_mul_left _ h4
        _ = 5 * (rows.length * (Dense.maxRowWidth rows + 1)) := by ring
        _ ≤ 5 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.le_succ _) hD1)
    have h6 : (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        7 ^ max D 1 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by
      calc _ ≤ (rows.length + 1) * (7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1) :=
            Nat.mul_le_mul_left _ hpow
        _ = 7 ^ max D 1 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by ring
    nlinarith
  refine ⟨max D 1, hcomp.mono (7 ^ max D 1 + 6) (fun rows => hbound rows) (fun rows => ?_)⟩
  have h1 : (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
      (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.add_le_add_left h1 _).trans (hbound rows)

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

/-- A `PathConstraint` `ρ` represents `(P, z)` on `BitString n` when its coordinates are
`P` and every entry `(i, b) ∈ ρ` satisfies `b = z i`. -/
@[expose] def PathRepresents {n : ℕ} (ρ : PathConstraint) (P : Finset (Fin n))
    (z : BitString n) : Prop :=
  (∀ p ∈ ρ, ∃ h : p.1 < n, ⟨p.1, h⟩ ∈ P ∧ p.2 = z ⟨p.1, h⟩) ∧
  (∀ i ∈ P, (i.val, z i) ∈ ρ)

theorem pathRepresents_nil {n : ℕ} (z : BitString n) : PathRepresents ([] : PathConstraint) ∅ z :=
  ⟨by simp, by simp⟩

theorem pathRepresents_cons {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)} {z : BitString n}
    (hρ : PathRepresents ρ P z) {i : Fin n} (hi : i ∉ P) (b : Bool) :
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

theorem matchesPath_ofFn_iff {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)} {z : BitString n}
    (hρ : PathRepresents ρ P z) (x : BitString n) :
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

theorem freeIndices_eq_ofFn_freeIdxEquiv {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) :
    freeIndices n ρ = List.ofFn fun j : Fin (n - #P) => (freeIdxEquiv P j).1.val := by
  have hsorted₁ : (freeIndices n ρ).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hsorted₂ : (List.ofFn fun j : Fin (n - #P) => (freeIdxEquiv P j).1.val).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn, freeIdxEquiv, Equiv.coe_fn_mk]
    have hcard : #(Pᶜ) = n - #P := by rw [Finset.card_compl, Fintype.card_fin]
    have hlt : Pᶜ.orderEmbOfFin hcard ⟨a, by simpa using ha⟩ <
        Pᶜ.orderEmbOfFin hcard ⟨b, by simpa using hb⟩ :=
      (Pᶜ.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr hab)
    exact Fin.lt_def.mp hlt
  refine List.eq_of_perm_of_sorted ?_ hsorted₁ hsorted₂
  refine (List.perm_ext_iff_of_nodup (hsorted₁.imp ne_of_lt) (hsorted₂.imp ne_of_lt)).mpr fun m => ?_
  simp only [freeIndices, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
    beq_eq_false_iff_ne, ne_eq, List.mem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨hm, hnot⟩
    have hnotP : (⟨m, hm⟩ : Fin n) ∉ P := fun hP => hnot (m, z ⟨m, hm⟩) (hρ.2 _ hP) rfl
    refine ⟨(freeIdxEquiv P).symm ⟨⟨m, hm⟩, hnotP⟩, ?_⟩
    simp
  · rintro ⟨j, rfl⟩
    refine ⟨(freeIdxEquiv P j).1.isLt, fun p hp hpeq => ?_⟩
    obtain ⟨h, hP, _⟩ := hρ.1 p hp
    have heq : (⟨p.1, h⟩ : Fin n) = (freeIdxEquiv P j).1 := Fin.ext hpeq
    exact (freeIdxEquiv P j).2 (heq ▸ hP)

theorem dropByPath_ofFn {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)} {z : BitString n}
    (hρ : PathRepresents ρ P z) (x : BitString n) :
    dropByPath n ρ (List.ofFn x) = List.ofFn (dropCoords P x) := by
  rw [dropByPath, freeIndices_eq_ofFn_freeIdxEquiv hρ, List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getD_eq_getElem?_getD, dropCoords, (freeIdxEquiv P ⟨j, by simpa using h2⟩).1.isLt]

/-- The list of projected hits in `x : Fin N → BitString n` matching `(P, z)`. -/
@[expose] noncomputable def hitsList {n N : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (x : Fin N → BitString n) : List (BitString (n - #P)) :=
  ((List.finRange N).filter fun t => decide (∀ i ∈ P, x t i = z i)).map fun t => dropCoords P (x t)

theorem filterRestriction_sampleSystem {n N : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) (f : BitString n → Bool)
    (x : Fin N → BitString n) :
    filterRestriction n ρ (sampleSystem (examples f x)).rows =
      (hitsList P z x).map fun y => ⟨List.ofFn y, subcubeRestrict P z f y⟩ := by
  simp only [filterRestriction, sampleSystem, hitsList, List.map_map, List.flatMap_eq_foldl]
  have hofFn : List.ofFn (fun j : Fin N =>
      Dense.Row.mk (List.ofFn (examples f x j).1) (examples f x j).2) =
      (List.finRange N).map fun t => Dense.Row.mk (List.ofFn (x t)) (f (x t)) := by
    rw [List.ofFn_eq_map]; rfl
  rw [hofFn, ← List.flatMap_eq_foldl, List.flatMap_map]
  induction (List.finRange N) with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.filter_cons, List.map_cons]
    by_cases hmatch : ∀ i ∈ P, x t i = z i
    · have hm : matchesPath ρ (List.ofFn (x t)) = true := (matchesPath_ofFn_iff hρ (x t)).mpr hmatch
      have hsub : subcubeRestrict P z f (dropCoords P (x t)) = f (x t) := by
        rw [subcubeRestrict, liftCoords_dropCoords hmatch]
      simp [hm, hmatch, dropByPath_ofFn hρ, hsub, ih]
    · have hm : matchesPath ρ (List.ofFn (x t)) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hmatch ((matchesPath_ofFn_iff hρ (x t)).mp h)
      simp [hm, hmatch, ih]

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
  refine List.eq_of_perm_of_sorted ?_ hs₁ hs₂
  refine (List.perm_ext_iff_of_nodup (hs₁.imp ne_of_lt) (hs₂.imp ne_of_lt)).mpr fun t => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn,
    Set.mem_range]
  constructor
  · intro ht
    refine ⟨(I.orderIsoOfFin rfl).symm ⟨t, ht⟩, ?_⟩
    simpa [Finset.orderEmbOfFin] using
      congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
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
           fun b => dropCoords P (x b.1),
           fun c => ⟨x c.1, by
             have hnot : c.1 ∉ hitSet x := by rw [hx]; exact Finset.mem_compl.mp c.2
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
              (yC ⟨t, Finset.mem_compl.mpr ht⟩).1,
           by
            ext t
            simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ht : t ∈ I
            · simp only [ht, ↓reduceDIte]
              split_ifs <;> exact ⟨fun _ => ht, fun _ i hi => liftCoords_mem P z _ hi⟩
            · simp only [ht, ↓reduceDIte]
              exact ⟨fun h => absurd h (yC ⟨t, Finset.mem_compl.mpr ht⟩).2, fun h => absurd h ht⟩⟩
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
          · have hmemI : b.1 ∈ I := (Finset.mem_sdiff.mp b.2).1
            have hnotA : ¬∃ j : Fin M, idx j = b.1 := by
              rintro ⟨j, hj⟩
              exact (Finset.mem_sdiff.mp b.2).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
            simp only [hmemI, ↓reduceDIte, hnotA, dropCoords_liftCoords]
          · have hnotI : c.1 ∉ I := Finset.mem_compl.mp c.2
            simp only [hnotI, ↓reduceDIte, Subtype.coe_eta] }
    have hfirst (x : Fin N → BitString n) (hx : hitSet x = I) (j : Fin M) :
        (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt (by rw [hlen_hit, hx]; exact hIM)) =
          dropCoords P (x (idx j)) := by
      have hf : (List.finRange N).filter (fun t => decide (hitPred (x t))) =
          (List.finRange N).filter (fun t => decide (t ∈ I)) := by
        apply List.filter_congr; intro t _
        have : t ∈ I ↔ hitPred (x t) := by rw [← hx]; simp [hitSet]
        simp [this]
      simp only [hitsList, List.getElem_map, hf, filter_finRange_eq_orderEmb, List.getElem_ofFn,
        idx, Function.Embedding.coeFn_mk]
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
            let ⟨x, hx⟩ := splitEquiv.symm (yA, yBC)
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              refine ⟨by rw [hlen_hit, hx]; exact hIM, ?_⟩
              have heq : (fun j : Fin M => (hitsList P z x)[j.val]'(by
                  rw [hlen_hit, hx]; exact lt_of_lt_of_le j.isLt hIM)) = yA := by
                funext j
                rw [hfirst x hx j]
                have hsp : (splitEquiv ⟨x, hx⟩).1 = yA := by simp [x, hx]
                exact congrFun hsp j
              rw [heq]; exact (Finset.mem_filter.mp hyA).2⟩, hx⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            have hI : hitSet x = I := (Finset.mem_filter.mp hx).2
            simpa using congrArg Subtype.val (splitEquiv.symm_apply_apply ⟨x, hI⟩)
          right_inv := fun ⟨⟨yA, hyA⟩, yBC⟩ => by
            have h := splitEquiv.apply_symm_apply (yA, yBC)
            rcases hpair : splitEquiv.symm (yA, yBC) with ⟨x, hx⟩
            rw [hpair] at h
            simp only [Prod.mk.injEq] at h
            ext1
            · exact Subtype.ext h.1
            · exact h.2 }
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
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdisjAll : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun I : Finset (Fin N) => M ≤ #I) : Set (Finset (Fin N)))
      (fun I => Finset.univ.filter fun x : Fin N → BitString n => hitSet x = I) := by
    intro I₁ _ I₂ _ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hnat : #Sbad * Fintype.card (Fin M → BitString (n - #P)) ≤
      Fintype.card (Fin N → BitString n) * #Efin := by
    calc #Sbad * Fintype.card (Fin M → BitString (n - #P))
        = (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) => M ≤ #I),
            #(Sbad.filter fun x => hitSet x = I)) * Fintype.card (Fin M → BitString (n - #P)) := by
          rw [hpart_bad, Finset.card_biUnion hdisj]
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
  haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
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
    simp [Fintype.card_fun]
  have hmean : (∑ u : BitString n, g ⟨0, hNpos⟩ u) / Fintype.card (BitString n) =
      1 / (2 : ℝ) ^ #P := by
    have hsum : (∑ u : BitString n, g ⟨0, hNpos⟩ u) = (2 : ℝ) ^ (n - #P) := by
      simp only [g, Finset.sum_boole, hcardSub, Nat.cast_pow, Nat.cast_ofNat]
    have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp [Fintype.card_fun]
    have hPn : #P ≤ n := by simpa using Finset.card_le_univ P
    rw [hsum, hcard, div_eq_div_iff (by positivity) (by positivity), one_mul]
    rw [← pow_add, Nat.sub_add_cancel hPn]
  have hexp_eq :
      (∑ t : Fin N, (∑ u : BitString n, g t u) / Fintype.card (BitString n)) / Fintype.card (Fin N) =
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
    simp only [Set.mem_setOf_eq] at hx ⊢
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

/-- Native multi-tape Turing machine complexity of `filterRestriction`: linear in `rows.length`
times a polynomial in `n`, `ρ`, and maximum row width. -/
theorem computableInO_filterRestriction :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : (ℕ × PathConstraint) × Dense.System => filterRestriction q.1.1 q.1.2 q.2)
      (encStateStream (encProd encUnary encPath) Dense.encRow) Dense.encSystem
      (fun q => (encStateStream (encProd encUnary encPath) Dense.encRow q).length +
        (q.2.length + 1) *
          ((encProd encUnary encPath q.1).length +
            listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ d)
      (fun q => (encStateStream (encProd encUnary encPath) Dense.encRow q).length +
        (q.2.length + 1) *
          ((encProd encUnary encPath q.1).length +
            listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ d) := by
  let perRow : (ℕ × PathConstraint) × Dense.Row → Dense.System :=
    fun p => if matchesPath p.1.2 p.2.coeffs then
      [⟨dropByPath p.1.1 p.1.2 p.2.coeffs, p.2.rhs⟩] else []
  have hper : ComputableInPolyTime perRow
      (encProd (encProd encUnary encPath) Dense.encRow) Dense.encSystem := by
    unfold perRow matchesPath dropByPath freeIndices
    polytime
  exact computableInO_streamFlatMapWith perRow hper

/-- Native multi-tape Turing machine complexity of slicing `rows.drop skip |>.take count`:
linear in `rows.length` times a polynomial in `log(rows.length)`, `log(skip)`, `log(count)`,
and maximum row width. -/
theorem computableInO_sliceRows :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : (ℕ × ℕ) × Dense.System => (q.2.drop q.1.1).take q.1.2)
      (encProd (encProd encNat encNat) Dense.encSystem) Dense.encSystem
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length +
        (q.2.length + 1) *
          (q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ d)
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length +
        (q.2.length + 1) *
          (q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ d) := by
  have hslice_eq (lo len : ℕ) (L : Dense.System) :
      (L.drop lo).take len =
        L.zipIdx.flatMap fun p => if lo ≤ p.2 && p.2 < lo + len then [p.1] else [] := by
    have haux : ∀ (G : Dense.System) (k : ℕ),
        (G.zipIdx k).flatMap (fun p => if lo ≤ p.2 && p.2 < lo + len then [p.1] else []) =
          (G.drop (lo - k)).take (lo + len - max lo k) := by
      intro G
      induction G with
      | nil => intro k; simp
      | cons r G ih =>
        intro k
        rw [List.zipIdx_cons, List.flatMap_cons, ih]
        by_cases h1 : lo ≤ k
        · have hsub : lo - k = 0 := by omega
          have hsub1 : lo - (k + 1) = 0 := by omega
          have hmax : max lo k = k := max_eq_right h1
          have hmax1 : max lo (k + 1) = k + 1 := max_eq_right (by omega)
          rw [hsub, hsub1, hmax, hmax1, List.drop_zero, List.drop_zero]
          by_cases h2 : k < lo + len
          · have hsucc : lo + len - k = (lo + len - (k + 1)) + 1 := by omega
            simp [h1, h2, hsucc]
          · have hz1 : lo + len - k = 0 := by omega
            have hz2 : lo + len - (k + 1) = 0 := by omega
            simp [h1, h2, hz1, hz2]
        · have hlt : k < lo := by omega
          have hsub : lo - k = (lo - (k + 1)) + 1 := by omega
          have hmax : max lo k = lo := max_eq_left hlt.le
          have hmax1 : max lo (k + 1) = lo := max_eq_left (by omega)
          simp [h1, hsub, hmax, hmax1]
    have := haux L 0
    simpa using this.symm
  obtain ⟨dz, hzip⟩ := computableInO_zipIdx (encA := Dense.encRow)
  let perItem : (ℕ × ℕ) × (Dense.Row × ℕ) → Dense.System :=
    fun p => if p.1.1 ≤ p.2.2 && p.2.2 < p.1.1 + p.1.2 then [p.2.1] else []
  have hper : ComputableInPolyTime perItem
      (encProd (encProd encNat encNat) (encProd Dense.encRow encNat)) Dense.encSystem := by
    unfold perItem; polytime
  obtain ⟨df, hflt⟩ := computableInO_streamFlatMapWith perItem hper
  let prep : (ℕ × ℕ) × Dense.System → (ℕ × ℕ) × List (Dense.Row × ℕ) :=
    fun q => (q.1, q.2.zipIdx)
  have hprep : ComputableInOWithOutput prep
      (encProd (encProd encNat encNat) Dense.encSystem)
      (encStateStream (encProd encNat encNat) (encProd Dense.encRow encNat))
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length +
        (q.2.length + 1) * (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1)
      (fun q => (encProd (encProd encNat encNat) Dense.encSystem q).length +
        (q.2.length + 1) * (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1) := by
    have hp1 := ComputableInOWithOutput.fst (encProd encNat encNat) Dense.encSystem
    have hp2 := hzip.comp (ComputableInOWithOutput.snd (encProd encNat encNat) Dense.encSystem)
    have hprod := hp1.prod hp2
    refine hprod.weaken_same (4 ^ max dz 1 + 10) fun q => ?_
    have hmax : listMax (fun r => (Dense.encRow r).length) q.2 ≤ 2 * Dense.maxRowWidth q.2 + 2 :=
      listMax_le fun r hr => Dense.length_encRow_le_of_mem hr
    have hpow : (q.2.length.size + listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ dz ≤
        4 ^ max dz 1 * (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1 := by
      have h1 : q.2.length.size + listMax (fun r => (Dense.encRow r).length) q.2 + 1 ≤
          4 * (q.2.length.size + Dense.maxRowWidth q.2 + 1) := by omega
      calc _ ≤ (4 * (q.2.length.size + Dense.maxRowWidth q.2 + 1)) ^ dz := Nat.pow_le_pow_left h1 _
        _ ≤ (4 * (q.2.length.size + Dense.maxRowWidth q.2 + 1)) ^ max dz 1 :=
            Nat.pow_le_pow_right (by omega) (le_max_left dz 1)
        _ = 4 ^ max dz 1 * (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1 :=
            Nat.mul_pow _ _ _
    have hlen2 : (Dense.encSystem q.2).length ≤
        (encProd (encProd encNat encNat) Dense.encSystem q).length := by enc_len
    have hmul : (q.2.length + 1) *
        (q.2.length.size + listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ dz ≤
        4 ^ max dz 1 * ((q.2.length + 1) *
          (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1) := by
      calc _ ≤ (q.2.length + 1) *
            (4 ^ max dz 1 * (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1) :=
            Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
    dsimp only
    nlinarith
  have hcomp := (hflt.comp hprep).of_enc_eq fun q =>
    congrArg Dense.encSystem (hslice_eq q.1.1 q.1.2 q.2).symm
  let D := max (max dz 1) df + 2
  refine ⟨D, hcomp.weaken_same (12 ^ D + 30) fun q => ?_⟩
  set W := q.1.1.size + q.1.2.size + q.2.length.size + Dense.maxRowWidth q.2 + 1
  have hmaxZ : listMax (fun p => (encProd Dense.encRow encNat p).length) q.2.zipIdx ≤
      4 * Dense.maxRowWidth q.2 + q.2.length.size + 5 := by
    refine listMax_le fun p hp => ?_
    have hr := Dense.length_encRow_le_of_mem (List.fst_mem_of_mem_zipIdx hp)
    have hi : p.2 < q.2.length := by simpa using List.snd_lt_of_mem_zipIdx hp
    have hsz : (encNat p.2).length ≤ q.2.length.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
    enc_len
  have hlenP : (encProd encNat encNat q.1).length ≤ 2 * q.1.1.size + q.1.2.size + 1 := by
    rw [length_encProd, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  have hlenZip : (encList (encProd Dense.encRow encNat) q.2.zipIdx).length ≤
      q.2.length * (2 * (4 * Dense.maxRowWidth q.2 + q.2.length.size + 5) + 1) := by
    have h1 := length_encList_le_length_mul_max (encProd Dense.encRow encNat) q.2.zipIdx
    rw [List.length_zipIdx] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (by omega))
  have hstateLen : (encStateStream (encProd encNat encNat) (encProd Dense.encRow encNat)
      (prep q)).length ≤ 15 * ((q.2.length + 1) * W) := by
    have h1 : (encStateStream (encProd encNat encNat) (encProd Dense.encRow encNat) (prep q)).length =
        2 * (encProd encNat encNat q.1).length + 1 +
          (encList (encProd Dense.encRow encNat) q.2.zipIdx).length := by
      rw [length_encProd]
    have hW1 : W ≤ (q.2.length + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hqW : q.2.length * (2 * (4 * Dense.maxRowWidth q.2 + q.2.length.size + 5) + 1) ≤
        11 * (q.2.length * W) := by
      have : 2 * (4 * Dense.maxRowWidth q.2 + q.2.length.size + 5) + 1 ≤ 11 * W := by omega
      calc _ ≤ q.2.length * (11 * W) := Nat.mul_le_mul_left _ this
        _ = 11 * (q.2.length * W) := by ring
    have hqW2 : q.2.length * W ≤ (q.2.length + 1) * W := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hP4 : 2 * (encProd encNat encNat q.1).length + 1 ≤ 4 * W := by omega
    omega
  have hWD : W ≤ W ^ D := Nat.le_self_pow (by omega) _
  have hpow1 : (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1 ≤ W ^ D :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow2 :
      ((encProd encNat encNat q.1).length +
        listMax (fun p => (encProd Dense.encRow encNat p).length) q.2.zipIdx + 1) ^ df ≤
        12 ^ D * W ^ D := by
    have hbase : (encProd encNat encNat q.1).length +
        listMax (fun p => (encProd Dense.encRow encNat p).length) q.2.zipIdx + 1 ≤ 12 * W := by
      omega
    calc _ ≤ (12 * W) ^ df := Nat.pow_le_pow_left hbase df
      _ ≤ (12 * W) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 12 ^ D * W ^ D := Nat.mul_pow _ _ _
  have hmul1 : (q.2.length + 1) * (q.2.length.size + Dense.maxRowWidth q.2 + 1) ^ max dz 1 ≤
      (q.2.length + 1) * W ^ D := Nat.mul_le_mul_left _ hpow1
  have hmul2 : (q.2.length + 1) *
      ((encProd encNat encNat q.1).length +
        listMax (fun p => (encProd Dense.encRow encNat p).length) q.2.zipIdx + 1) ^ df ≤
      12 ^ D * ((q.2.length + 1) * W ^ D) := by
    calc _ ≤ (q.2.length + 1) * (12 ^ D * W ^ D) := Nat.mul_le_mul_left _ hpow2
      _ = 12 ^ D * ((q.2.length + 1) * W ^ D) := by ring
  have hmulW : (q.2.length + 1) * W ≤ (q.2.length + 1) * W ^ D := Nat.mul_le_mul_left _ hWD
  dsimp only [prep]
  rw [List.length_zipIdx]
  nlinarith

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
      | some p => cases p.2 <;> simp
  | succ rem ih =>
    unfold decodeHeapTree
    cases nodes[u - 1]? with
    | none => simp
    | some e => cases e with
      | none => simp
      | some p => cases p.2 with
        | none => simp
        | some i =>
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
    let nodes := juntaTreeNodes find (param, n, k, m₀, M_find) (heapBlocks (k := k) (N_node := N_node) e)
    (decodeHeapTree n nodes k 1).eval

end DecisionTreeReduction

end Cslib.MachineLearning.UniformLearning
