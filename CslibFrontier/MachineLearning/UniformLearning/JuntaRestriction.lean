/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Computability.PropertyTesting.Boolean.JuntaAndDictatorPincer
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Junta subcube restriction sampling and constant testing

Formalizes the first two parts of [O'Donnell, Exercise 6.31(a)–(b), pp. 167–168][ODonnell2014]
supporting [O'Donnell, Lemma 6.37, p. 156][ODonnell2014]. The decision-tree reduction itself
(Exercise 6.31(c) and Lemma 6.37) lives in
`CslibFrontier.MachineLearning.UniformLearning.JuntaReduction`, and native multi-tape Turing
machine complexity bounds live in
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

## Main definitions

* `Cslib.MachineLearning.UniformLearning.juntaClass`: the concept class of `k`-juntas on
  `BitString n`.
* `Cslib.MachineLearning.UniformLearning.freeIdxEquiv`, `.dropCoords`, `.liftCoords`,
  `.subcubeRestrict`: subcube projection and coordinate-dropping restriction.
* `Cslib.MachineLearning.UniformLearning.constTest`: constant-function tester (Exercise 6.31(a)).
* `Cslib.MachineLearning.UniformLearning.PathEntry`, `.PathConstraint`, `.PathRepresents`,
  `.freeIndices`, `.dropByPath`, `.filterRestriction`, `.hitsList`: subcube path constraints and
  example filter (Exercise 6.31(b)).

## Main results

* `Cslib.MachineLearning.UniformLearning.constTest_of_const`,
  `.constTest_nonconst_failure_le`, `.constTest_nonconst_failure_le_delta`: Exercise 6.31(a).
* `Cslib.MachineLearning.UniformLearning.subcubeRestrict_isJunta`,
  `.influence_lift_of_subcubeRestrict`, `.uniform_hitsList_bad_le`,
  `.uniform_card_hits_lt_le`: Exercise 6.31(b).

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

/-- If `f` depends only on `J`, every relevant coordinate (nonzero influence) belongs to `J`. -/
theorem mem_of_influence_ne_zero_of_dependsOn {n : ℕ} {f : BitString n → Bool}
    {J : Finset (Fin n)} (hdep : DependsOn f (J : Set (Fin n))) {i : Fin n}
    (hi : influence i (fun x => signVal (f x)) ≠ 0) : i ∈ J := by
  by_contra hnot
  obtain ⟨x, hx⟩ := (influence_signVal_ne_zero_iff f i).mp hi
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
    left_inv := fun j => (Pᶜ.orderIsoOfFin hcard).symm_apply_apply j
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
    {P : Finset (Fin n)} (hP : ∀ i ∈ P, influence i (fun x => signVal (f x)) ≠ 0)
    (z : BitString n) :
    #P ≤ k ∧ IsJunta (k - #P) (subcubeRestrict P z f) := by
  obtain ⟨J, hJ, hdep⟩ := hf
  have hPJ : P ⊆ J := fun i hi => mem_of_influence_ne_zero_of_dependsOn hdep (hP i hi)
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
theorem influence_lift_of_subcubeRestrict {n : ℕ} {P : Finset (Fin n)} {z : BitString n}
    {f : BitString n → Bool} {j : Fin (n - #P)}
    (hj : influence j (fun y => signVal (subcubeRestrict P z f y)) ≠ 0) :
    influence (freeIdxEquiv P j).val (fun x => signVal (f x)) ≠ 0 ∧
      (freeIdxEquiv P j).val ∉ P := by
  refine ⟨(influence_signVal_ne_zero_iff f _).mpr ?_, (freeIdxEquiv P j).property⟩
  obtain ⟨y, hy⟩ := (influence_signVal_ne_zero_iff (subcubeRestrict P z f) j).mp hj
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

private theorem card_subcube_eq {n : ℕ} (P : Finset (Fin n)) (z : BitString n) :
    #{x : BitString n | ∀ i ∈ P, x i = z i} = 2 ^ (n - #P) := by
  have heq : Finset.univ.filter (fun x : BitString n => ∀ i ∈ P, x i = z i) =
      Finset.univ.image (liftCoords P z) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨dropCoords P x, liftCoords_dropCoords hx⟩
    · rintro ⟨y, rfl⟩ i hi
      exact liftCoords_mem P z y hi
  rw [heq, Finset.card_image_of_injective _
    (Function.LeftInverse.injective (dropCoords_liftCoords P z))]
  simp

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
  exact ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hJ n)).trans_eq
    (card_subcube_eq J x₀).symm).trans (Finset.card_le_card hsub)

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
      ext x
      cases f x <;> cases b <;> simp
    rw [hne] at h
    simpa [Fintype.card_fun] using h
  have hdiv : (1 : ℝ) / 2 ^ k ≤ (#{x : BitString n | f x = !b} : ℝ) / 2 ^ n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    by_cases hkn : k ≤ n
    · have hpow : (2 : ℕ) ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hnat : 2 ^ n ≤ #{x : BitString n | f x = !b} * 2 ^ k := by
        rw [hpow]
        exact Nat.mul_le_mul_right _ hnot
      exact_mod_cast hnat
    · have hpos : 1 ≤ #{x : BitString n | f x = !b} := Nat.one_le_two_pow.trans hnot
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
  have hsubEq : (#{x : BitString n | f x = b} : ℝ) / 2 ^ n =
      1 - (#{x : BitString n | f x = !b} : ℝ) / 2 ^ n := by
    field_simp
    linarith
  linarith

/-- Union bound for the uniform `PMF` outer measure coerced to `ℝ`. -/
theorem uniform_toReal_union_le {α : Type*} [Fintype α] [Nonempty α] (A B : Set α) :
    ((PMF.uniformOfFintype α).toOuterMeasure (A ∪ B)).toReal ≤
      ((PMF.uniformOfFintype α).toOuterMeasure A).toReal +
        ((PMF.uniformOfFintype α).toOuterMeasure B).toReal :=
  (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
    (MeasureTheory.measure_union_le A B)).trans_eq
    (ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _))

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
      ext x
      simp [sampleSystem, constTest]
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
      · exact Or.inl fun j => Fin.cases h0 (fun j' => (hrest j').trans h0) j
      · exact Or.inr fun j => Fin.cases h0 (fun j' => (hrest j').trans h0) j
    · exact absurd rfl hx
  have hbound (b : Bool) :
      ((PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure
        {x | ∀ j : Fin m₀, f (x j) = b}).toReal ≤ Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
    have hset : {x : Fin m₀ → BitString n | ∀ j : Fin m₀, f (x j) = b} =
        {x | ∀ j : Fin m₀, x j ∈ {y : BitString n | f y = b}} := rfl
    rw [hset, ← PMF.iid_uniformOfFintype, PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow]
    have h1 := uniform_eq_le_one_sub_two_pow_of_nonconst_isJunta hf hnc b
    have hexp : 1 - 1 / (2 : ℝ) ^ k ≤ Real.exp (-(1 / (2 : ℝ) ^ k)) := by
      have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ k))
      linarith
    calc _ ≤ (Real.exp (-(1 / (2 : ℝ) ^ k))) ^ m₀ :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg (h1.trans hexp) m₀
      _ = Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono
      (μ := (PMF.uniformOfFintype (Fin m₀ → BitString n)).toOuterMeasure) hsub)
  have hu := uniform_toReal_union_le
    {x : Fin m₀ → BitString n | ∀ j : Fin m₀, f (x j) = false}
    {x : Fin m₀ → BitString n | ∀ j : Fin m₀, f (x j) = true}
  linarith [hmono, hu, hbound false, hbound true]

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
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpow]
    linarith
  calc 2 * Real.exp (-(m₀ : ℝ) / (2 : ℝ) ^ k)
      ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    _ = 2 * (δ / 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ = δ := by ring

end ConstTest

/-! ### Section 3: Exercise 6.31(b) — Subcube restriction sampling -/

section RestrictionSampler

/-- A single `(coord, val)` bit assignment along a decision-tree path. -/
structure PathEntry where
  /-- Coordinate index fixed along the path. -/
  coord : ℕ
  /-- Boolean value assigned to `coord`. -/
  val : Bool
  deriving DecidableEq

/-- A list of coordinate assignments along a decision-tree path. -/
abbrev PathConstraint := List PathEntry

/-- Test whether a bit-list `x` matches every assignment in `ρ`. -/
@[expose] def matchesPath (ρ : PathConstraint) (x : List Bool) : Bool :=
  ρ.all fun p => x.getD p.coord false == p.val

/-- Coordinates in `{0, ..., n - 1}` not assigned by `ρ`, in increasing order. -/
@[expose] def freeIndices (n : ℕ) (ρ : PathConstraint) : List ℕ :=
  (List.range n).filter fun i => !(ρ.any fun p => p.coord == i)

/-- Project a bit-list `x` onto the free coordinates `freeIndices n ρ`. -/
@[expose] def dropByPath (n : ℕ) (ρ : PathConstraint) (x : List Bool) : List Bool :=
  (freeIndices n ρ).map fun i => x.getD i false

/-- Filter a batch of labeled rows to those matching `ρ` and project each input onto
`freeIndices n ρ` [O'Donnell, Exercise 6.31(b)][ODonnell2014]. -/
@[expose] def filterRestriction (n : ℕ) (ρ : PathConstraint) (rows : Dense.System) :
    Dense.System :=
  rows.flatMap fun r =>
    if matchesPath ρ r.coeffs then [⟨dropByPath n ρ r.coeffs, r.rhs⟩] else []

/-- Predicate stating that a path constraint `ρ` encodes the exact subcube `(P, z)`. -/
@[expose] def PathRepresents {n : ℕ} (ρ : PathConstraint) (P : Finset (Fin n))
    (z : BitString n) : Prop :=
  (∀ p ∈ ρ, ∃ h : p.coord < n, ⟨p.coord, h⟩ ∈ P ∧ p.val = z ⟨p.coord, h⟩) ∧
  (∀ i ∈ P, PathEntry.mk i.val (z i) ∈ ρ)

/-- The empty path represents the full hypercube (`P = ∅`). -/
theorem pathRepresents_nil {n : ℕ} (z : BitString n) :
    PathRepresents ([] : PathConstraint) ∅ z :=
  ⟨by simp, by simp⟩

/-- Prepending `(i, b)` extends `PathRepresents ρ P z` to `(insert i P, update z i b)`. -/
theorem pathRepresents_cons {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) {i : Fin n} (hi : i ∉ P) (b : Bool) :
    PathRepresents (⟨i.val, b⟩ :: ρ) (insert i P) (Function.update z i b) := by
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨i.isLt, Finset.mem_insert_self .., by simp⟩
    · obtain ⟨h, hP, hb⟩ := hρ.1 p hmem
      have hne : (⟨p.coord, h⟩ : Fin n) ≠ i := fun he => hi (he ▸ hP)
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
    have := h ⟨i.val, z i⟩ hmem
    simpa [List.getD_eq_getElem?_getD, i.isLt] using this
  · intro hx p hp
    obtain ⟨h, hP, hb⟩ := hρ.1 p hp
    simpa [List.getD_eq_getElem?_getD, h, hb] using hx ⟨p.coord, h⟩ hP

private theorem eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact hp.symm.nil_eq.symm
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

/-- `freeIndices n ρ` lists the coordinates of `Pᶜ` in ascending order matching `freeIdxEquiv`. -/
theorem freeIndices_eq_ofFn_freeIdxEquiv {n : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) :
    freeIndices n ρ = List.ofFn fun j : Fin (n - #P) => (freeIdxEquiv P j).val.val := by
  have hsorted₁ : (freeIndices n ρ).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hsorted₂ :
      (List.ofFn fun j : Fin (n - #P) => (freeIdxEquiv P j).val.val).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn, freeIdxEquiv]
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
    have hnotP : (⟨m, hm⟩ : Fin n) ∉ P := fun hP => hnot ⟨m, z ⟨m, hm⟩⟩ (hρ.2 _ hP) rfl
    refine ⟨(freeIdxEquiv P).symm ⟨⟨m, hm⟩, hnotP⟩, ?_⟩
    simp
  · rintro ⟨j, rfl⟩
    refine ⟨(freeIdxEquiv P j).val.isLt, fun p hp hpeq => ?_⟩
    obtain ⟨h, hP, _⟩ := hρ.1 p hp
    have heq : (⟨p.coord, h⟩ : Fin n) = (freeIdxEquiv P j).val := Fin.ext hpeq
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

/-- Filtering the sample system of `examples f x` along `ρ` yields the projected hits of
`subcubeRestrict P z f`. -/
theorem filterRestriction_sampleSystem {n N : ℕ} {ρ : PathConstraint} {P : Finset (Fin n)}
    {z : BitString n} (hρ : PathRepresents ρ P z) (f : BitString n → Bool)
    (x : Fin N → BitString n) :
    filterRestriction n ρ (sampleSystem (examples f x)).rows =
      (hitsList P z x).map fun y => ⟨List.ofFn y, subcubeRestrict P z f y⟩ := by
  have hofFn : (sampleSystem (examples f x)).rows =
      (List.finRange N).map fun t => Dense.Row.mk (List.ofFn (x t)) (f (x t)) := by
    simp only [sampleSystem, List.ofFn_eq_map]
    rfl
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
        rw [Bool.eq_false_iff]
        intro h
        exact hmatch ((matchesPath_ofFn_iff hρ (x t)).mp h)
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

private def hitSet {n N : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (x : Fin N → BitString n) : Finset (Fin N) :=
  Finset.univ.filter fun t => ∀ i ∈ P, x t i = z i

private theorem length_hitsList_eq_card {n N : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (x : Fin N → BitString n) :
    (hitsList P z x).length = #(hitSet P z x) := by
  have hf : (List.finRange N).filter (fun t => decide (∀ i ∈ P, x t i = z i)) =
      (List.finRange N).filter (fun t => decide (t ∈ hitSet P z x)) := by
    apply List.filter_congr
    intro t _
    simp [hitSet]
  rw [hitsList, List.length_map, hf, filter_finRange_eq_orderEmb, List.length_ofFn]

private def hitIdx {N M : ℕ} (I : Finset (Fin N)) (hIM : M ≤ #I) : Fin M ↪ Fin N :=
  ⟨fun j => I.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt hIM⟩,
   fun a b hab => Fin.ext (by
     have := (I.orderEmbOfFin rfl).injective hab
     simpa using congrArg Fin.val this)⟩

private abbrev hitRem {N M : ℕ} (I : Finset (Fin N)) (hIM : M ≤ #I) : Finset (Fin N) :=
  I \ Finset.univ.image (hitIdx I hIM)

open scoped Classical in
private noncomputable def hitSliceEquiv {n N M : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (I : Finset (Fin N)) (hIM : M ≤ #I) :
    {x : Fin N → BitString n // hitSet P z x = I} ≃
      (Fin M → BitString (n - #P)) ×
        (↥(hitRem I hIM) → BitString (n - #P)) ×
        (↥(Iᶜ) → {u : BitString n // ¬∀ i ∈ P, u i = z i}) :=
  { toFun := fun ⟨x, hx⟩ =>
      (fun j => dropCoords P (x (hitIdx I hIM j)),
       fun b => dropCoords P (x b.val),
       fun c => ⟨x c.val, by
         have hnot : c.val ∉ hitSet P z x := by
           rw [hx]
           exact Finset.mem_compl.mp c.property
         simpa [hitSet] using hnot⟩)
    invFun := fun ⟨yA, yB, yC⟩ =>
      ⟨fun t =>
        if ht : t ∈ I then
          if hA : ∃ j : Fin M, hitIdx I hIM j = t then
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
      apply Subtype.ext
      funext t
      by_cases ht : t ∈ I
      · have hxt : ∀ i ∈ P, x t i = z i := by
          have : t ∈ hitSet P z x := hx.symm ▸ ht
          simpa [hitSet] using this
        simp only [ht, ↓reduceDIte]
        split_ifs with hA
        · rw [hA.choose_spec, liftCoords_dropCoords hxt]
        · rw [liftCoords_dropCoords hxt]
      · simp [ht]
    right_inv := fun ⟨yA, yB, yC⟩ => by
      refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun b => ?_) (funext fun c => ?_))
      · have hmemI : hitIdx I hIM j ∈ I := I.orderEmbOfFin_mem rfl _
        have hA : ∃ j' : Fin M, hitIdx I hIM j' = hitIdx I hIM j := ⟨j, rfl⟩
        have hch : hA.choose = j := (hitIdx I hIM).injective hA.choose_spec
        simp only [hmemI, ↓reduceDIte, hA, hch, dropCoords_liftCoords]
      · have hmemI : b.val ∈ I := (Finset.mem_sdiff.mp b.property).1
        have hnotA : ¬∃ j : Fin M, hitIdx I hIM j = b.val := by
          rintro ⟨j, hj⟩
          exact (Finset.mem_sdiff.mp b.property).2
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp only [hmemI, ↓reduceDIte, hnotA, dropCoords_liftCoords]
      · have hnotI : c.val ∉ I := Finset.mem_compl.mp c.property
        simp only [hnotI, ↓reduceDIte, Subtype.coe_eta] }

private theorem card_hits_slice_eq {n N M : ℕ} (P : Finset (Fin n)) (z : BitString n)
    (E : Set (Fin M → BitString (n - #P))) [DecidablePred (· ∈ E)]
    (I : Finset (Fin N)) (hIM : M ≤ #I) :
    let Sbad : Finset (Fin N → BitString n) := Finset.univ.filter fun x =>
      ∃ h : M ≤ (hitsList P z x).length,
        (fun j : Fin M => (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ E
    #(Sbad.filter fun x => hitSet P z x = I) * Fintype.card (Fin M → BitString (n - #P)) =
      #(Finset.univ.filter fun x : Fin N → BitString n => hitSet P z x = I) *
        #(Finset.univ.filter (· ∈ E)) := by
  classical
  intro Sbad
  let Efin : Finset (Fin M → BitString (n - #P)) := Finset.univ.filter (· ∈ E)
  let Rest := (↥(hitRem I hIM) → BitString (n - #P)) ×
    (↥(Iᶜ) → {u : BitString n // ¬∀ i ∈ P, u i = z i})
  let splitEquiv := hitSliceEquiv P z I hIM
  have hfirst (x : Fin N → BitString n) (hx : hitSet P z x = I) (j : Fin M) :
      (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt (by
        rw [length_hitsList_eq_card, hx]
        exact hIM)) =
        (splitEquiv ⟨x, hx⟩).1 j := by
    have hf : (List.finRange N).filter (fun t => decide (∀ i ∈ P, x t i = z i)) =
        (List.finRange N).filter (fun t => decide (t ∈ I)) := by
      apply List.filter_congr
      intro t _
      have : t ∈ I ↔ ∀ i ∈ P, x t i = z i := by
        rw [← hx]
        simp [hitSet]
      simp [this]
    simp only [hitsList, List.getElem_map, splitEquiv, hitSliceEquiv, Equiv.coe_fn_mk]
    congr 1
    simp only [hf, filter_finRange_eq_orderEmb, List.getElem_ofFn]
    rfl
  have hcard_all :
      #(Finset.univ.filter fun x : Fin N → BitString n => hitSet P z x = I) =
        Fintype.card (Fin M → BitString (n - #P)) * Fintype.card Rest := by
    rw [← Fintype.card_subtype, Fintype.card_congr splitEquiv, Fintype.card_prod]
  let subEquiv : {x : Fin N → BitString n // x ∈ Sbad.filter fun x => hitSet P z x = I} ≃
      {y : Fin M → BitString (n - #P) // y ∈ Efin} × Rest :=
    { toFun := fun ⟨x, hx⟩ =>
        let hI : hitSet P z x = I := (Finset.mem_filter.mp hx).2
        let hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        (⟨(splitEquiv ⟨x, hI⟩).1, by
          obtain ⟨hM, hE⟩ := hS
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          convert hE using 1
          funext j
          exact (hfirst x hI j).symm⟩,
         (splitEquiv ⟨x, hI⟩).2)
      invFun := fun ⟨⟨yA, hyA⟩, yBC⟩ =>
        ⟨(splitEquiv.symm (yA, yBC)).val,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hx := (splitEquiv.symm (yA, yBC)).property
            have hM : M ≤ (hitsList P z (splitEquiv.symm (yA, yBC)).val).length := by
              rw [length_hitsList_eq_card, hx]
              exact hIM
            refine ⟨hM, ?_⟩
            have heq : (fun j : Fin M =>
                (hitsList P z (splitEquiv.symm (yA, yBC)).val)[j.val]'(lt_of_lt_of_le j.isLt hM)) =
                yA := by
              funext j
              rw [hfirst _ hx j]
              exact congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply (yA, yBC))) j
            rw [heq]
            exact (Finset.mem_filter.mp hyA).2⟩,
            (splitEquiv.symm (yA, yBC)).property⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hI : hitSet P z x = I := (Finset.mem_filter.mp hx).2
        dsimp only
        exact congrArg Subtype.val (splitEquiv.symm_apply_apply ⟨x, hI⟩)
      right_inv := fun ⟨⟨yA, _⟩, yBC⟩ => by
        have h := splitEquiv.apply_symm_apply (yA, yBC)
        dsimp only
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (congrArg (Prod.snd : (Fin M → BitString (n - #P)) × Rest → Rest) h) }
  have hcard_bad : #(Sbad.filter fun x => hitSet P z x = I) = #Efin * Fintype.card Rest := by
    rw [← Fintype.card_coe, Fintype.card_congr subEquiv, Fintype.card_prod, Fintype.card_coe]
  rw [hcard_all, hcard_bad]
  ring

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
  let Sbad : Finset (Fin N → BitString n) :=
    Finset.univ.filter fun x =>
      ∃ h : M ≤ (hitsList P z x).length,
        (fun j : Fin M => (hitsList P z x)[j.val]'(lt_of_lt_of_le j.isLt h)) ∈ E
  let Efin : Finset (Fin M → BitString (n - #P)) := Finset.univ.filter (· ∈ E)
  let GoodI : Finset (Finset (Fin N)) := Finset.univ.filter fun I => M ≤ #I
  have hpart_bad : Sbad = GoodI.biUnion (fun I => Sbad.filter fun x => hitSet P z x = I) := by
    ext x
    simp only [GoodI, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨hitSet P z x, ?_, hx, rfl⟩
      obtain ⟨hM, _⟩ := (Finset.mem_filter.mp hx).2
      rwa [length_hitsList_eq_card] at hM
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj (T : Finset (Fin N → BitString n)) :
      Set.PairwiseDisjoint (GoodI : Set (Finset (Fin N)))
        (fun I => T.filter fun x => hitSet P z x = I) := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hnat : #Sbad * Fintype.card (Fin M → BitString (n - #P)) ≤
      #Efin * Fintype.card (Fin N → BitString n) := by
    rw [mul_comm #Efin]
    calc #Sbad * Fintype.card (Fin M → BitString (n - #P))
        = (∑ I ∈ GoodI, #(Sbad.filter fun x => hitSet P z x = I)) *
            Fintype.card (Fin M → BitString (n - #P)) := by
          conv_lhs => rw [hpart_bad, Finset.card_biUnion (hdisj Sbad)]
      _ = ∑ I ∈ GoodI, #(Sbad.filter fun x => hitSet P z x = I) *
            Fintype.card (Fin M → BitString (n - #P)) := Finset.sum_mul ..
      _ = ∑ I ∈ GoodI, #(Finset.univ.filter fun x : Fin N → BitString n => hitSet P z x = I) *
            #Efin :=
          Finset.sum_congr rfl fun I hI => card_hits_slice_eq P z E I (Finset.mem_filter.mp hI).2
      _ = #(GoodI.biUnion fun I =>
            Finset.univ.filter fun x : Fin N → BitString n => hitSet P z x = I) * #Efin := by
          rw [← Finset.sum_mul, ← Finset.card_biUnion (hdisj Finset.univ)]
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
  have hmean : (∑ u : BitString n, g ⟨0, hNpos⟩ u) / Fintype.card (BitString n) =
      1 / (2 : ℝ) ^ #P := by
    have hsum : (∑ u : BitString n, g ⟨0, hNpos⟩ u) = (2 : ℝ) ^ (n - #P) := by
      simp only [g, Finset.sum_boole, card_subcube_eq, Nat.cast_pow, Nat.cast_ofNat]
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
  have hhoeff := hoeffding_pi_uniform_avg_le (ι := Fin N) (Ω := BitString n) g
    (a := 0) (b := 1) (by norm_num)
    (fun _ u => by
      dsimp only [g]
      split_ifs <;> simp)
    (by positivity : 0 ≤ ε)
  rw [PMF.pi_uniformOfFintype, hexp_eq, Fintype.card_fin] at hhoeff
  have hsub : {x : Fin N → BitString n | (hitsList P z x).length < M} ⊆
      {x : Fin N → BitString n | (∑ t : Fin N, g t (x t)) / (N : ℝ) ≤ 1 / (2 : ℝ) ^ #P - ε} := by
    intro x hx
    change (hitsList P z x).length < M at hx
    change (∑ t : Fin N, g t (x t)) / (N : ℝ) ≤ 1 / (2 : ℝ) ^ #P - ε
    have hsum : (∑ t : Fin N, g t (x t)) = ((hitsList P z x).length : ℝ) := by
      simp only [g, Finset.sum_boole, length_hitsList_eq_card, hitSet]
    rw [hsum]
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hNM' : (M : ℝ) / N ≤ 1 / (2 * (2 : ℝ) ^ k) := by
      rw [div_le_div_iff₀ hNposR (by positivity), one_mul]
      have : (2 : ℝ) * (2 : ℝ) ^ k * M ≤ N := by exact_mod_cast hNM
      linarith
    have hdivP : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ #P :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hP)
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
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4]
  field_simp
  ring

end RestrictionSampler

end Cslib.MachineLearning.UniformLearning
