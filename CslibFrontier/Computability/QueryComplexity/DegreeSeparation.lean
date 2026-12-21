/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.HemiIcosahedron
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow

/-!
# Query complexity versus real polynomial degree separation

This file formalizes the Kushilevitz (1994) / Nisan–Wigderson (1995) superlinear separation
between deterministic decision tree complexity `DecisionTree.complexity` and real polynomial
degree `QueryComplexity.degree` ([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)).

## Construction

The base function `kushilevitz6 : BitString 6 → Bool` is the `{0, 1}`-valued degree-`3` Boolean
function induced by the 6-vertex, 15-edge, 10-face triangulation of the real projective plane
`ℝℙ²` (the hemi-icosahedron):

`p₆(x) = ∑ᵢ xᵢ - ∑ᵢ<ⱼ xᵢ xⱼ + ∑_{T ∈ F} ∏ᵢ∈T xᵢ`.

On all `64` Boolean inputs `x ∈ {0, 1}⁶`, `p₆(x) ∈ {0, 1}`, with `kushilevitz6 (0⁶) = false` and
`kushilevitz6 (eⱼ) = true` for every `j : Fin 6`, while fixing `x₃ = x₄ = x₅ = false` restricts
`kushilevitz6` to `x₀ ∨ x₁ ∨ x₂`, giving `degree kushilevitz6 = 3` (`degree_kushilevitz6`).

Iterating `kushilevitz6` `t` times on `6 ^ t` variables yields `kushilevitzIter t` with:

* **Full sensitivity at `0`:** `kushilevitzIter t (0) = false` and flipping any single bit yields
  `true` (`kushilevitzIter_false`, `kushilevitzIter_update_true`), so
  `DecisionTree.complexity (kushilevitzIter t) = 6 ^ t` (`complexity_kushilevitzIter`).
* **Exact real degree `3 ^ t`:** composition preserves the degree factor `3` per iteration, while
  restricting to `{0, 1, 2}^t` yields `threshold (3 ^ t) 1` (`OR_{3 ^ t}`), whose degree is `3 ^ t`
  by `QueryComplexity.degree_threshold_one_right`, giving exact equality
  `degree (kushilevitzIter t) = 3 ^ t` (`degree_kushilevitzIter`).
* **Exact `log₃ 6 ≈ 1.6309` power separation:**
  `(DecisionTree.complexity (kushilevitzIter t) : ℝ) = (degree (kushilevitzIter t) : ℝ) ^ log₃ 6`
  (`complexity_eq_degree_rpow_kushilevitzIter`).

## Main definitions

* `Cslib.QueryComplexity.kushilevitz6`: Kushilevitz's 6-variable hemi-icosahedron Boolean
  function.
* `Cslib.QueryComplexity.kushilevitzIter`: `t`-fold iterated composition of `kushilevitz6` on
  `6 ^ t` variables.

## Main results

* `Cslib.QueryComplexity.kushilevitz6_false`, `Cslib.QueryComplexity.kushilevitz6_update_true`:
  full sensitivity of `kushilevitz6` at `0⁶`.
* `Cslib.QueryComplexity.degree_kushilevitz6`: `kushilevitz6` has exact real degree `3`.
* `Cslib.QueryComplexity.kushilevitzIter_false`,
  `Cslib.QueryComplexity.kushilevitzIter_update_true`: full sensitivity of `kushilevitzIter t`
  at `0`.
* `Cslib.QueryComplexity.complexity_kushilevitzIter`: `D(kushilevitzIter t) = 6 ^ t`.
* `Cslib.QueryComplexity.degree_kushilevitzIter`: exact real degree `3 ^ t`.
* `Cslib.QueryComplexity.complexity_eq_degree_rpow_kushilevitzIter`: exact `log₃ 6`
  separation `D(f) = (deg f) ^ (log₃ 6)`.

## References

* [N. Nisan, A. Wigderson, *On rank vs. communication complexity*][NisanWigderson1995]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)
-/

public section

namespace Cslib.QueryComplexity

open Cslib.BitString Cslib.DecisionTree Finset

/-! ### Kushilevitz's 6-variable hemi-icosahedron function -/

/-- Kushilevitz's 6-variable Boolean function ([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)): `Cslib.BitString.hemiIcosahedron`
reindexed by swapping coordinates `3` and `5`. -/
@[expose] def kushilevitz6 (x : BitString 6) : Bool :=
  hemiIcosahedron (x ∘ Equiv.swap (3 : Fin 6) 5)

/-- `kushilevitz6` evaluates to `false` on the all-`false` string. -/
@[simp] theorem kushilevitz6_false : kushilevitz6 (fun _ => false) = false := by
  simp [kushilevitz6]

/-- Flipping any single bit of `0⁶` turns `kushilevitz6` to `true`. -/
theorem kushilevitz6_update_true (j : Fin 6) :
    kushilevitz6 (Function.update (fun _ => false) j true) = true := by
  have hcomp :
      (Function.update (fun _ : Fin 6 => false) j true ∘ Equiv.swap (3 : Fin 6) 5) =
        Function.update (fun _ : Fin 6 => false) (Equiv.swap (3 : Fin 6) 5 j) true := by
    funext i
    by_cases h : Equiv.swap (3 : Fin 6) 5 i = j
    · have hi : i = Equiv.swap (3 : Fin 6) 5 j := by
        simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap (3 : Fin 6) 5) h
      simp [hi]
    · have hi : i ≠ Equiv.swap (3 : Fin 6) 5 j := fun hi => h (by simp [hi])
      simp [h, hi]
  simpa [kushilevitz6, hcomp] using hemiIcosahedron_update_true (Equiv.swap (3 : Fin 6) 5 j)

/-- Fixing `x₃ = x₄ = x₅ = false` restricts `kushilevitz6` to `x₀ ∨ x₁ ∨ x₂`. -/
private theorem kushilevitz6_restrict_three {x : BitString 6}
    (h3 : x 3 = false) (h4 : x 4 = false) (h5 : x 5 = false) :
    kushilevitz6 x = (x 0 || x 1 || x 2) := by
  have h0 : Equiv.swap (3 : Fin 6) 5 0 = 0 := by decide
  have h1 : Equiv.swap (3 : Fin 6) 5 1 = 1 := by decide
  have h2 : Equiv.swap (3 : Fin 6) 5 2 = 2 := by decide
  have h4' : Equiv.swap (3 : Fin 6) 5 4 = 4 := by decide
  simpa [kushilevitz6, h0, h1, h2] using
    hemiIcosahedron_restrict_three (x := x ∘ Equiv.swap (3 : Fin 6) 5)
      (by simpa using h5) (by simpa [h4'] using h4) (by simpa using h3)

/-! ### Iterated composition `kushilevitzIter t` on `6 ^ t` variables -/

/-- The `t`-fold iterated composition of `kushilevitz6` on `6 ^ t` variables
([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)). -/
def kushilevitzIter : (t : ℕ) → BitString (6 ^ t) → Bool
  | 0, x => x ⟨0, Nat.one_pos⟩
  | t + 1, x =>
    kushilevitz6 fun j : Fin 6 =>
      kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j))

/-- Base case: `kushilevitzIter 0` reads its single bit. -/
@[simp] theorem kushilevitzIter_zero (x : BitString (6 ^ 0)) :
    kushilevitzIter 0 x = x ⟨0, Nat.one_pos⟩ := by
  rfl

/-- Recursive unfolding of `kushilevitzIter (t + 1)`. -/
@[simp] theorem kushilevitzIter_succ (t : ℕ) (x : BitString (6 ^ (t + 1))) :
    kushilevitzIter (t + 1) x =
      kushilevitz6 fun j : Fin 6 =>
        kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)) := by
  rfl

/-- `kushilevitzIter t` evaluates to `false` on the all-`false` string. -/
@[simp] theorem kushilevitzIter_false (t : ℕ) :
    kushilevitzIter t (fun _ => false) = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [kushilevitzIter_succ]
    simp only [ih, kushilevitz6_false]

/-- Flipping any single bit of the all-`false` input turns `kushilevitzIter t` to `true`. -/
theorem kushilevitzIter_update_true (t : ℕ) (k : Fin (6 ^ t)) :
    kushilevitzIter t (Function.update (fun _ => false) k true) = true := by
  induction t with
  | zero =>
    have hk : k = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
    subst hk
    simp only [kushilevitzIter_zero, Function.update_self]
  | succ t ih =>
    rw [kushilevitzIter_succ]
    obtain ⟨⟨i₀, j₀⟩, hk⟩ := finProdFinEquiv.surjective (k : Fin (6 ^ t * 6))
    have hk' : finProdFinEquiv (i₀, j₀) = k := hk
    subst hk'
    have hblock : (fun j : Fin 6 => kushilevitzIter t fun i : Fin (6 ^ t) =>
        Function.update (fun _ : Fin (6 ^ t * 6) => false)
          (finProdFinEquiv (i₀, j₀)) true (finProdFinEquiv (i, j))) =
        Function.update (fun _ : Fin 6 => false) j₀ true := by
      funext j
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self]
        have hsub : (fun i : Fin (6 ^ t) =>
            Function.update (fun _ : Fin (6 ^ t * 6) => false)
              (finProdFinEquiv (i₀, j)) true (finProdFinEquiv (i, j))) =
            Function.update (fun _ : Fin (6 ^ t) => false) i₀ true := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Function.update_self]
          · have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j) := fun h =>
              hi (congrArg Prod.fst (finProdFinEquiv.injective h))
            simp only [Function.update_of_ne hne, Function.update_of_ne hi]
        rw [hsub, ih i₀]
      · rw [Function.update_of_ne hj]
        have hsub : (fun i : Fin (6 ^ t) =>
            Function.update (fun _ : Fin (6 ^ t * 6) => false)
              (finProdFinEquiv (i₀, j₀)) true (finProdFinEquiv (i, j))) =
            fun _ => false := by
          funext i
          have hne : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i₀, j₀) := fun h =>
            hj (congrArg Prod.snd (finProdFinEquiv.injective h))
          simp only [Function.update_of_ne hne]
        rw [hsub, kushilevitzIter_false]
    exact (congrArg kushilevitz6 hblock).trans (kushilevitz6_update_true j₀)

/-- **Full evasiveness**: `DecisionTree.complexity (kushilevitzIter t) = 6 ^ t`. -/
theorem complexity_kushilevitzIter (t : ℕ) :
    DecisionTree.complexity (kushilevitzIter t) = 6 ^ t := by
  have h := complexity_eq_card_of_forall_update_ne (f := kushilevitzIter t) (x := fun _ => false)
    fun k => by
      simp only [Bool.not_false, kushilevitzIter_false, kushilevitzIter_update_true]
      decide
  simpa only [Fintype.card_fin] using h

/-- `kushilevitzIter t`, read as `0`/`1` in `ℝ`, has real polynomial degree at most `3 ^ t`. -/
private theorem kushilevitzIter_mem_lowDegree (t : ℕ) :
    (fun x : BitString (6 ^ t) => bitVal ℝ (kushilevitzIter t x)) ∈
      lowDegree ℝ (Fin (6 ^ t)) (3 ^ t) := by
  induction t with
  | zero =>
    simpa only [pow_zero, kushilevitzIter_zero] using
      bitVal_mem_lowDegree (R := ℝ) (⟨0, Nat.one_pos⟩ : Fin (6 ^ 0))
  | succ t ih =>
    have hcomp (j : Fin 6) :
        (fun x : BitString (6 ^ (t + 1)) =>
          bitVal ℝ (kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)))) ∈
          lowDegree ℝ (Fin (6 ^ (t + 1))) (3 ^ t) :=
      comp_mem_lowDegree (φ := fun x i => x (finProdFinEquiv (i, j)))
        (fun i => bitVal_mem_lowDegree (finProdFinEquiv (i, j))) ih
    have heq : (fun x : BitString (6 ^ (t + 1)) => bitVal ℝ (kushilevitzIter (t + 1) x)) =
        fun x => hemiIcosahedronPoly (fun j =>
          bitVal ℝ (kushilevitzIter t fun i =>
            x (finProdFinEquiv (i, Equiv.swap (3 : Fin 6) 5 j)))) := by
      funext x
      rw [kushilevitzIter_succ, kushilevitz6, bitVal_hemiIcosahedron]
      rfl
    rw [heq, show 3 ^ (t + 1) = 3 * 3 ^ t from pow_succ' 3 t]
    exact hemiIcosahedronPoly_mem_lowDegree fun j => hcomp (Equiv.swap (3 : Fin 6) 5 j)

/-! ### Exact real degree `3 ^ t` via `OR_{3 ^ t}` restriction -/

/-- Extend `y : BitString (3 ^ t)` to `BitString (6 ^ t)` by setting coordinates outside the
`{0, 1, 2}^t` subcube to `false`. -/
private def extendThree : (t : ℕ) → BitString (3 ^ t) → BitString (6 ^ t)
  | 0, y => fun _ => y ⟨0, Nat.one_pos⟩
  | t + 1, y => fun k =>
    let p := finProdFinEquiv.symm k
    if h : p.2.val < 3 then
      extendThree t (fun i => y (finProdFinEquiv (i, (⟨p.2.val, h⟩ : Fin 3)))) p.1
    else false

private theorem extendThree_bitVal_mem_lowDegree (t : ℕ) (k : Fin (6 ^ t)) :
    (fun y : BitString (3 ^ t) => bitVal ℝ (extendThree t y k)) ∈
      lowDegree ℝ (Fin (3 ^ t)) 1 := by
  induction t with
  | zero => exact bitVal_mem_lowDegree (⟨0, Nat.one_pos⟩ : Fin (3 ^ 0))
  | succ t ih =>
    dsimp only [extendThree]
    split_ifs with h
    · exact comp_mem_lowDegree
        (φ := fun y i => y (finProdFinEquiv (i, (⟨(finProdFinEquiv.symm k).2.val, h⟩ : Fin 3))))
        (fun i => bitVal_mem_lowDegree _) (ih (finProdFinEquiv.symm k).1)
    · simpa only [bitVal_false] using const_mem_lowDegree (R := ℝ) (ι := Fin (3 ^ (t + 1))) 1 0

private theorem kushilevitzIter_extendThree (t : ℕ) (y : BitString (3 ^ t)) :
    kushilevitzIter t (extendThree t y) = threshold (3 ^ t) 1 y := by
  rw [threshold_one_right]
  induction t with
  | zero =>
    rw [kushilevitzIter_zero, extendThree]
    cases hy : y ⟨0, Nat.one_pos⟩ with
    | false =>
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨i, hi⟩
      have h0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      rw [h0, hy] at hi
      cases hi
    | true =>
      symm
      exact decide_eq_true ⟨⟨0, Nat.one_pos⟩, hy⟩
  | succ t ih =>
    rw [kushilevitzIter_succ]
    have hhi (j : Fin 6) (hj : ¬ j.val < 3) :
        kushilevitzIter t (fun i : Fin (6 ^ t) => extendThree (t + 1) y (finProdFinEquiv (i, j))) =
          false := by
      have hfun : (fun i : Fin (6 ^ t) => extendThree (t + 1) y (finProdFinEquiv (i, j))) =
          fun _ => false := by
        funext i
        simp only [extendThree, Equiv.symm_apply_apply, hj, ↓reduceDIte]
      rw [hfun, kushilevitzIter_false]
    have hlo (j : Fin 6) (hj : j.val < 3) :
        kushilevitzIter t (fun i : Fin (6 ^ t) => extendThree (t + 1) y (finProdFinEquiv (i, j))) =
          decide (∃ i : Fin (3 ^ t), y (finProdFinEquiv (i, ⟨j.val, hj⟩)) = true) := by
      have hfun : (fun i : Fin (6 ^ t) => extendThree (t + 1) y (finProdFinEquiv (i, j))) =
          extendThree t fun i => y (finProdFinEquiv (i, ⟨j.val, hj⟩)) := by
        funext i
        simp only [extendThree, Equiv.symm_apply_apply, hj, ↓reduceDIte]
      rw [hfun, ih]
    rw [kushilevitz6_restrict_three (hhi 3 (by decide)) (hhi 4 (by decide)) (hhi 5 (by decide)),
      hlo 0 (by decide), hlo 1 (by decide), hlo 2 (by decide)]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩)
      · exact ⟨finProdFinEquiv (i, 0), hi⟩
      · exact ⟨finProdFinEquiv (i, 1), hi⟩
      · exact ⟨finProdFinEquiv (i, 2), hi⟩
    · rintro ⟨k, hk⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      fin_cases j
      · exact Or.inl (Or.inl ⟨i, hk⟩)
      · exact Or.inl (Or.inr ⟨i, hk⟩)
      · exact Or.inr ⟨i, hk⟩

/-- **Exact real degree**: `degree (kushilevitzIter t) = 3 ^ t`. -/
theorem degree_kushilevitzIter (t : ℕ) :
    degree (kushilevitzIter t) = 3 ^ t := by
  refine le_antisymm (degree_le_iff_mem_lowDegree.2 (kushilevitzIter_mem_lowDegree t)) ?_
  have hmem := degree_le_iff_mem_lowDegree.1 (le_refl (degree (kushilevitzIter t)))
  have hcomp := comp_mem_lowDegree (φ := extendThree t) (extendThree_bitVal_mem_lowDegree t) hmem
  have heq : (fun y : BitString (3 ^ t) => bitVal ℝ (kushilevitzIter t (extendThree t y))) =
      fun y : BitString (3 ^ t) => bitVal ℝ (threshold (3 ^ t) 1 y) := by
    funext y
    rw [kushilevitzIter_extendThree]
  rw [heq] at hcomp
  simpa only [degree_threshold_one_right] using degree_le_iff_mem_lowDegree.2 hcomp

/-- `kushilevitz6` has exact real polynomial degree `3`. -/
theorem degree_kushilevitz6 : degree kushilevitz6 = 3 := by
  rw [degree_eq_totalDegree_signVal, ← totalDegree_signVal_hemiIcosahedron]
  let e : Equiv.Perm (Fin 6) := Equiv.swap 3 5
  have hcoeff (S : Finset (Fin 6)) :
      fourierCoeff (fun x => signVal (kushilevitz6 x)) S =
        fourierCoeff (fun x => signVal (hemiIcosahedron x)) (S.map e.toEmbedding) := by
    simpa [kushilevitz6, e, Equiv.symm_swap, Function.comp_def] using
      fourierCoeff_comp_arrowCongr e (fun x => signVal (hemiIcosahedron x)) S
  refine le_antisymm ?_ ?_
  · rw [totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [hcoeff]
    exact totalDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl _
      (by simpa only [Finset.card_map] using hS)
  · rw [totalDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    have hS' : S = (S.map e.toEmbedding).map e.toEmbedding := by
      ext i
      simp [e]
    rw [hS', ← hcoeff]
    exact totalDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl _
      (by simpa only [Finset.card_map] using hS)

/-- **Nisan–Wigderson / Kushilevitz exact `log₃ 6 ≈ 1.6309` query-vs-degree separation**:
for every `t : ℕ`, `DecisionTree.complexity (kushilevitzIter t) = (degree (kushilevitzIter t)) ^
log₃ 6` ([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)). -/
theorem complexity_eq_degree_rpow_kushilevitzIter (t : ℕ) :
    (DecisionTree.complexity (kushilevitzIter t) : ℝ) =
      (degree (kushilevitzIter t) : ℝ) ^ Real.logb 3 6 := by
  rw [complexity_kushilevitzIter, degree_kushilevitzIter]
  push_cast
  exact (Real.pow_rpow_logb (by norm_num) (by norm_num) (by norm_num) t).symm

end Cslib.QueryComplexity
