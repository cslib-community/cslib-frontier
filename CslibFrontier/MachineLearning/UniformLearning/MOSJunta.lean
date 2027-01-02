/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.DenseSolve
public import CslibFrontier.Foundations.BooleanAnalysis.CorrelationImmunity
public import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
public import CslibFrontier.MachineLearning.UniformLearning.ExactMasks
public import CslibFrontier.MachineLearning.UniformLearning.JuntaReduction
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.MachineLearning.UniformLearning.LowDegreeF2Examples
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Mossel–O'Donnell–Servedio exact `k`-junta learning algorithm

Formalizes the statistical and algebraic core of the Mossel–O'Donnell–Servedio algorithm for
learning `k`-juntas from uniform random examples [O'Donnell, Theorem 6.36, p. 156][ODonnell2014]
(native multi-tape Turing machine running-time bounds are in
`CslibFrontier.MachineLearning.UniformLearning.MOSJuntaTime`):

1. **Branch 1 (low-degree Fourier search, `d = ⌈3k/4⌉ = k - ⌊k/4⌋`)**: estimate all nonempty
   Fourier coefficients of degree at most `d` to accuracy `< 2⁻ᵏ` using `coefficientTally` on
   `exactMasks n d`. Since every nonzero Fourier coefficient of a `k`-junta has magnitude at least
   `2^(1-k)`, any set whose empirical coefficient exceeds `2⁻ᵏ` in magnitude has nonzero true
   Fourier coefficient, so every coordinate in it has nonzero influence.
2. **Branch 2 (`𝔽₂`-polynomial learning, `ℓ = ⌊k/4⌋`)**: if all nonempty Fourier coefficients of
   degree at most `d` vanish, then `f` is `d`th-order correlation immune on its `≤ k` relevant
   coordinates, so by Siegenthaler's Theorem `deg_{𝔽₂}(f) ≤ k - d = ℓ`. Solving the `𝔽₂`-linear
   system over `exactMasks n ℓ` via `XORSAT.Dense.solve` recovers the exact `𝔽₂`-polynomial of `f`,
   and any coordinate appearing in a nonempty monomial has nonzero influence.
3. **Reduction to exact learning**: plugging `mosRelevantFinder` into `juntaTreeLearner_learns`
   (Lemma 6.37 / Exercise 6.31) yields exact (zero-error) learning of `juntaClass n k`.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.mosDegree`: Fourier threshold `k - k / 4 = ⌈3k/4⌉`.
* `Cslib.MachineLearning.UniformLearning.mosF2Degree`: `𝔽₂`-degree threshold `k / 4 = ⌊k/4⌋`.
* `Cslib.MachineLearning.UniformLearning.mosFourierFind`: Branch 1 empirical Fourier finder.
* `Cslib.MachineLearning.UniformLearning.mosF2Find`: Branch 2 `𝔽₂`-polynomial solver finder.
* `Cslib.MachineLearning.UniformLearning.mosRelevantFinder`: combined relevant-coordinate finder.
* `Cslib.MachineLearning.UniformLearning.mosJuntaLearner`: exact `k`-junta learner.

## Main results

* `Cslib.MachineLearning.UniformLearning.mosRelevantFinder_failure_le`: failure probability at most
  `δ'` on any nonconstant `k'`-junta (`1 ≤ k' ≤ k`, `n' ≤ n`).
* `Cslib.MachineLearning.UniformLearning.mosJuntaLearner_learns`: exact learning of
  `juntaClass n k` with uniform error `0` and confidence `1 - δ`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, Theorem 6.36, p. 156][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

/-! ### Section 1: Junta Fourier granularity and Siegenthaler `𝔽₂`-degree -/

section JuntaAlgebra

/-- Every `k`-junta has real Fourier degree at most `k`. -/
theorem isJunta_mem_lowDegree_signVal {n k : ℕ} {f : BitString n → Bool} (hf : IsJunta k f) :
    (fun x => signVal (f x)) ∈ lowDegree ℝ (Fin n) k := by
  obtain ⟨J, hJk, hdep⟩ := hf
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro S hSk
  have hnot : ¬ S ⊆ J := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.mp hnot
  refine fourierCoeff_eq_zero_of_update_eq (fun x c => ?_) hiS
  congr 1
  exact hdep fun j hj =>
    Function.update_of_ne (fun he : j = i => hiJ (he ▸ hj)) c x

/-- Every nonzero Fourier coefficient of a `k`-junta has magnitude at least `2^(1 - k)`. -/
theorem abs_fourierCoeff_ge_of_isJunta {n k : ℕ} {f : BitString n → Bool} (hf : IsJunta k f)
    {S : Finset (Fin n)} (hS : fourierCoeff (fun x => signVal (f x)) S ≠ 0) :
    (1 : ℝ) / (2 : ℝ) ^ (k - 1) ≤ |fourierCoeff (fun x => signVal (f x)) S| := by
  obtain ⟨z, hz⟩ := exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree
    f (isJunta_mem_lowDegree_signVal hf) S
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div] at hz
    exact hS hz
  have habs : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast this
  rw [hz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1))]
  exact div_le_div_of_nonneg_right habs (by positivity)

/-- Every coordinate appearing in a nonzero Fourier support of `f` has nonzero influence. -/
theorem influence_ne_zero_of_fourierCoeff_ne_zero {n : ℕ} {f : BitString n → Bool}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (hS : fourierCoeff (fun x => signVal (f x)) S ≠ 0) :
    influence i (fun x => signVal (f x)) ≠ 0 := by
  rw [influence_signVal_ne_zero_iff]
  obtain ⟨x, hx⟩ := (exists_mem_fourierCoeff_ne_zero_iff (fun y => signVal (f y)) i).mp ⟨S, hi, hS⟩
  exact ⟨x, fun he => hx (congrArg signVal he)⟩

/-- A `d`th-order correlation immune `k`-junta has `𝔽₂`-degree at most `k - d` (Siegenthaler's
Theorem applied on the `≤ k` relevant coordinates). -/
theorem mem_lowDegree_bitVal_of_isJunta_correlationImmune {n k d : ℕ} {f : BitString n → Bool}
    (hf : IsJunta k f) (hci : IsCorrelationImmune d f) :
    (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) (k - d) := by
  classical
  obtain ⟨J, hJk, hdep⟩ := hf
  let g : (J → Bool) → Bool := fun y => f fun i => if h : i ∈ J then y ⟨i, h⟩ else false
  have hfg (x : BitString n) : f x = g (fun j => x j.val) :=
    hdep fun i hi => by
      have hi' : i ∈ J := Finset.mem_coe.mp hi
      simp [hi']
  have hgci : IsCorrelationImmune d g := by
    intro S hSne hSd
    let S' : Finset (Fin n) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'ne : S'.Nonempty := hSne.map
    have hS'd : #S' ≤ d := by simpa [S'] using hSd
    have heq : fourierCoeff (fun y => signVal (g y)) S =
        fourierCoeff (fun x => signVal (f x)) S' := by
      let C : Finset (Fin n) := Jᶜ
      let combine (yJ : J → Bool) (yC : C → Bool) : BitString n :=
        fun i => if hi : i ∈ J then yJ ⟨i, hi⟩ else yC ⟨i, Finset.mem_compl.mpr hi⟩
      let splitEquiv : BitString n ≃ (J → Bool) × (C → Bool) :=
        { toFun := fun x => (fun j => x j.val, fun c => x c.val)
          invFun := fun p => combine p.1 p.2
          left_inv := fun x => funext fun i => by
            by_cases hi : i ∈ J <;> simp [combine, hi]
          right_inv := fun ⟨yJ, yC⟩ => Prod.ext
            (funext fun j => by simp [combine, j.property])
            (funext fun c => by simp [combine, Finset.mem_compl.mp c.property]) }
      have hchi (x : BitString n) : chi ℝ S' x = chi ℝ S (fun j => x j.val) := by
        simp [S', chi]
      have hsum : (∑ x : BitString n, signVal (f x) * chi ℝ S' x) =
          (Fintype.card (C → Bool) : ℝ) * ∑ yJ : J → Bool, signVal (g yJ) * chi ℝ S yJ := by
        calc ∑ x : BitString n, signVal (f x) * chi ℝ S' x
            = ∑ p : (J → Bool) × (C → Bool),
                signVal (f (combine p.1 p.2)) * chi ℝ S' (combine p.1 p.2) :=
              Fintype.sum_equiv splitEquiv _ _ fun x => by
                dsimp only [splitEquiv, Equiv.coe_fn_mk]
                rw [show combine (fun j : J => x j.val) (fun c : C => x c.val) = x from
                  splitEquiv.symm_apply_apply x]
          _ = ∑ yJ : J → Bool, ∑ yC : C → Bool,
                signVal (f (combine yJ yC)) * chi ℝ S' (combine yJ yC) := Fintype.sum_prod_type _
          _ = ∑ yJ : J → Bool, ∑ _yC : C → Bool, signVal (g yJ) * chi ℝ S yJ := by
              refine Finset.sum_congr rfl fun yJ _ => Finset.sum_congr rfl fun yC _ => ?_
              have hproj : (fun j : J => combine yJ yC j.val) = yJ :=
                funext fun j => by simp [combine, j.property]
              rw [hfg, hchi, hproj]
          _ = (Fintype.card (C → Bool) : ℝ) * ∑ yJ : J → Bool, signVal (g yJ) * chi ℝ S yJ := by
              simp [Finset.mul_sum]
      have hcardAll : Fintype.card (BitString n) =
          Fintype.card (J → Bool) * Fintype.card (C → Bool) := by
        rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
      simp only [fourierCoeff, expect, Finset.card_univ, NNRat.smul_def, NNRat.cast_inv,
        NNRat.cast_natCast]
      rw [hsum, hcardAll]
      push_cast
      have hCne : (Fintype.card (C → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hCne]
    rw [heq]
    exact hci S' hS'ne hS'd
  have hdeg := hgci.totalDegree_le_card_sub (R := ZMod 2)
  rw [Fintype.card_coe] at hdeg
  have hmem : (fun y => bitVal (ZMod 2) (g y)) ∈ lowDegree (ZMod 2) J (k - d) :=
    totalDegree_le_iff_mem_lowDegree.mp (hdeg.trans (Nat.sub_le_sub_right hJk d))
  have hpull : (fun x : BitString n => bitVal (ZMod 2) (g (fun j : J => x j.val))) ∈
      lowDegree (ZMod 2) (Fin n) (k - d) :=
    comp_mem_lowDegree (φ := fun (x : BitString n) (j : J) => x j.val)
      (fun j => bitVal_mem_lowDegree j.val) hmem
  convert hpull using 1
  funext x
  rw [hfg]

/-- Every coordinate in a nonzero monomial of the `𝔽₂`-polynomial of `f` has nonzero influence. -/
theorem influence_ne_zero_of_subsetMobius_ne_zero {n : ℕ} {f : BitString n → Bool}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (hS : subsetMobius (fun T => bitVal (ZMod 2) (f fun j => decide (j ∈ T))) S ≠ 0) :
    influence i (fun x => signVal (f x)) ≠ 0 := by
  rw [influence_signVal_ne_zero_iff]
  by_contra hnot
  have hindep : ∀ x : BitString n, f (Function.update x i (!x i)) = f x := by
    intro x
    by_contra hne
    exact hnot ⟨x, hne⟩
  apply hS
  rw [subsetMobius_eq_sum_of_charTwo (fun x => bitVal (ZMod 2) (f x)) S]
  let A : Finset (BitString n) := Finset.univ.filter fun x => ∀ j ∈ Sᶜ, x j = false
  let A0 : Finset (BitString n) := A.filter fun x => x i = false
  let A1 : Finset (BitString n) := A.filter fun x => x i = true
  have hpart : A = A0 ∪ A1 := by
    ext x
    simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    cases x i <;> simp
  have hdisj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2
    have := (Finset.mem_filter.mp h1).2
    simp_all
  have hbij : ∑ x ∈ A1, bitVal (ZMod 2) (f x) = ∑ x ∈ A0, bitVal (ZMod 2) (f x) := by
    refine Finset.sum_nbij (fun x => Function.update x i false) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxA, hxi⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
      · have hji : j ≠ i := fun he => (Finset.mem_compl.mp hj) (he ▸ hi)
        rw [Function.update_of_ne hji]
        exact (Finset.mem_filter.mp hxA).2 j hj
      · simp
    · intro x hx y hy hxy
      have hxi := (Finset.mem_filter.mp hx).2
      have hyi := (Finset.mem_filter.mp hy).2
      funext j
      by_cases hji : j = i
      · subst hji
        exact hxi.trans hyi.symm
      · have := congrFun hxy j
        simpa [Function.update_of_ne hji] using this
    · intro y hy
      obtain ⟨hyA, hyi⟩ := Finset.mem_filter.mp hy
      refine ⟨Function.update y i true, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, by simp⟩, ?_⟩
      · have hji : j ≠ i := fun he => (Finset.mem_compl.mp hj) (he ▸ hi)
        rw [Function.update_of_ne hji]
        exact (Finset.mem_filter.mp hyA).2 j hj
      · funext j
        by_cases hji : j = i
        · subst hji
          simp [hyi]
        · simp [Function.update_of_ne hji]
    · intro x hx
      have hxi := (Finset.mem_filter.mp hx).2
      have hupd : Function.update x i false = Function.update x i (!x i) := by simp [hxi]
      rw [hupd, hindep]
  refine (Finset.sum_congr (s₂ := A) (by
    ext x
    simp [A]) fun _ _ => rfl).trans ?_
  rw [hpart, Finset.sum_union hdisj, hbij, CharTwo.add_self_eq_zero]

end JuntaAlgebra

/-! ### Section 2: MOS relevant-coordinate finder -/

section MOSFinder

/-- Fourier degree threshold `d = k - ⌊k/4⌋ = ⌈3k/4⌉` in Theorem 6.36. -/
@[expose] def mosDegree (k : ℕ) : ℕ := k - k / 4

/-- `𝔽₂`-polynomial degree threshold `ℓ = ⌊k/4⌋` in Theorem 6.36. -/
@[expose] def mosF2Degree (k : ℕ) : ℕ := k / 4

/-- The Fourier and `𝔽₂`-polynomial degree thresholds sum to `k`. -/
theorem mosDegree_add_mosF2Degree (k : ℕ) : mosDegree k + mosF2Degree k = k := by
  unfold mosDegree mosF2Degree
  omega

/-- `mosDegree` is monotone in `k`. -/
theorem mosDegree_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : mosDegree k₁ ≤ mosDegree k₂ := by
  unfold mosDegree
  omega

/-- `mosF2Degree` is monotone in `k`. -/
theorem mosF2Degree_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : mosF2Degree k₁ ≤ mosF2Degree k₂ := by
  unfold mosF2Degree
  omega

/-- Integer-arithmetic check that `w` is a nonempty mask whose empirical Fourier coefficient on
`rows` has magnitude at least `2⁻ᵏ`:
`|(m - 2r) / m| ≥ 2⁻ᵏ ↔ 2ᵏ · |m - 2r| ≥ m` (for `m > 0`). -/
@[expose] def mosFourierHit (k : ℕ) (rows : Dense.System) (w : List Bool) : Bool :=
  let m := rows.length
  let r := coefficientTally (w, rows.map fun e => (e.coeffs, e.rhs))
  w.contains true && decide (0 < m) && decide (m ≤ 2 ^ k * ((m : ℤ) - 2 * (r : ℤ)).natAbs)

/-- List of coordinates found by Branch 1 across all masks of degree at most `mosDegree k`. -/
@[expose] def mosFourierHits (n k : ℕ) (rows : Dense.System) : List ℕ :=
  (exactMasks n (mosDegree k)).flatMap fun w =>
    if mosFourierHit k rows w then [w.idxOf true] else []

/-- Branch 1 of the MOS relevant-coordinate finder: scan `exactMasks n (mosDegree k)` for a
nonempty mask whose empirical Fourier coefficient exceeds `2⁻ᵏ` in magnitude. -/
@[expose] def mosFourierFind (n k : ℕ) (rows : Dense.System) : Option ℕ :=
  (mosFourierHits n k rows).head?

/-- Evaluate the Boolean monomial `∏_{i ∈ w} x_i` on bit lists `w` and `x`. -/
@[expose] def listAllMask (w x : List Bool) : Bool :=
  (List.zipWith (fun a b => !a || b) w x).all id

/-- Build the `𝔽₂`-linear system whose rows are the evaluations of `masks` on each row of `rows`. -/
@[expose] def f2MonomialSystem (masks : List (List Bool)) (rows : Dense.System) : Dense.System :=
  rows.map fun r => ⟨masks.map fun w => listAllMask w r.coeffs, r.rhs⟩

/-- Extract the first coordinate of a nonempty mask whose coefficient in `sol` is `true`. -/
@[expose] def firstRelevantMask (masks : List (List Bool)) (sol : List Bool) : Option ℕ :=
  ((masks.zip sol).flatMap fun p =>
    if p.2 && p.1.contains true then [p.1.idxOf true] else []).head?

/-- Branch 2 of the MOS relevant-coordinate finder: solve the degree-`≤ mosF2Degree k`
`𝔽₂`-polynomial linear system via `XORSAT.Dense.solve` and return a coordinate from a nonempty
monomial with nonzero coefficient. -/
@[expose] def mosF2Find (n k : ℕ) (rows : Dense.System) : Option ℕ :=
  let masks := exactMasks n (mosF2Degree k)
  match Dense.solve ⟨masks.length, f2MonomialSystem masks rows⟩ with
  | none => none
  | some sol => firstRelevantMask masks sol

/-- Combined Mossel–O'Donnell–Servedio relevant-coordinate finder for `juntaTreeLearner`:
uses the first `q.param` rows for Branch 1 (low-degree Fourier search) and the remaining rows for
Branch 2 (`𝔽₂`-polynomial solving). -/
@[expose] def mosRelevantFinder (q : FindInput ℕ) : Option ℕ :=
  match mosFourierFind q.dim q.juntaSize (q.rows.take q.param) with
  | some j => some j
  | none => mosF2Find q.dim q.juntaSize (q.rows.drop q.param)

private theorem length_of_mem_exactMasks {n d : ℕ} {w : List Bool} (hw : w ∈ exactMasks n d) :
    w.length = n ∧ #(supportOfList n w) ≤ d := by
  have hmem := (exactMasks_perm n d).mem_iff.mp hw
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hmem
  have hSd : #S ≤ d := (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2
  exact ⟨by simp [indicatorList], by simpa [supportOfList_indicatorList] using hSd⟩

private theorem idxOf_true_lt_and_mem {n : ℕ} {w : List Bool} (hlen : w.length = n)
    (hcont : w.contains true = true) :
    ∃ hj : w.idxOf true < n, ⟨w.idxOf true, hj⟩ ∈ supportOfList n w := by
  have hmem : true ∈ w := List.contains_iff_mem.mp hcont
  have hlt : w.idxOf true < n := hlen ▸ List.idxOf_lt_length_of_mem hmem
  refine ⟨hlt, ?_⟩
  rw [mem_supportOfList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hlen.symm ▸ hlt), Option.getD_some]
  exact List.getElem_idxOf (hlen.symm ▸ hlt)

/-- Any coordinate index returned by `mosRelevantFinder` is strictly less than `q.dim`. -/
theorem mosRelevantFinder_lt (q : FindInput ℕ) (j : ℕ)
    (hj : mosRelevantFinder q = some j) : j < q.dim := by
  rcases q with ⟨m₁, n, k, rows⟩
  dsimp only [mosRelevantFinder] at hj
  cases h1 : mosFourierFind n k (rows.take m₁) with
  | some j₁ =>
    rw [h1] at hj
    have heq : j₁ = j := Option.some.inj hj
    subst heq
    have hmem : j₁ ∈ mosFourierHits n k (rows.take m₁) := List.mem_of_head? h1
    obtain ⟨w, hw, hhit⟩ := List.mem_flatMap.mp hmem
    split_ifs at hhit with hcond
    · have hjw : j₁ = w.idxOf true := by simpa using hhit
      have hcont : w.contains true = true := by
        simp only [mosFourierHit, Bool.and_eq_true] at hcond
        exact hcond.1.1
      rw [hjw]
      exact (idxOf_true_lt_and_mem (length_of_mem_exactMasks hw).1 hcont).1
    · simp at hhit
  | none =>
    rw [h1] at hj
    dsimp only [mosF2Find] at hj
    cases hsol : Dense.solve ⟨(exactMasks n (mosF2Degree k)).length,
        f2MonomialSystem (exactMasks n (mosF2Degree k)) (rows.drop m₁)⟩ with
    | none => simp [hsol] at hj
    | some sol =>
      rw [hsol] at hj
      have hmem := List.mem_of_head? hj
      obtain ⟨p, hp, hhit⟩ := List.mem_flatMap.mp hmem
      split_ifs at hhit with hcond
      · have hjp : j = p.1.idxOf true := by simpa using hhit
        have hp1 : p.1 ∈ exactMasks n (mosF2Degree k) := (List.of_mem_zip hp).1
        have hcont : p.1.contains true = true := (Bool.and_eq_true _ _ |>.mp hcond).2
        rw [hjp]
        exact (idxOf_true_lt_and_mem (length_of_mem_exactMasks hp1).1 hcont).1
      · simp at hhit

private theorem mosFourierHit_iff_empiricalCoeff {n k m : ℕ} (hm : 0 < m)
    (e : LabeledSample (BitString n) Bool m) (S : Finset (Fin n)) :
    mosFourierHit k (sampleSystem e).rows (indicatorList S) = true ↔
      S.Nonempty ∧ (1 : ℝ) / (2 : ℝ) ^ k ≤ |empiricalCoeff e S| := by
  have htally : coefficientTally (indicatorList S,
      (sampleSystem e).rows.map fun r => (r.coeffs, r.rhs)) =
      coefficientTally (coefficientBatch S e) := by
    simp [coefficientBatch, sampleSystem, List.map_ofFn, Function.comp_def]
  have hmean := tallyMean_coefficientTally S e
  have hlen : (sampleSystem e).rows.length = m := by simp [sampleSystem]
  have hcont : (indicatorList S).contains true = true ↔ S.Nonempty := by
    rw [List.contains_iff_mem]
    simp only [indicatorList, List.mem_ofFn, decide_eq_true_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩
  simp only [mosFourierHit, hlen, htally, Bool.and_eq_true, decide_eq_true_eq, hm, and_true, hcont]
  refine and_congr_right fun _ => ?_
  rw [← hmean, tallyMean, abs_div, abs_of_pos (a := (m : ℝ)) (Nat.cast_pos.mpr hm)]
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hm), one_mul]
  have hnatAbs : (((m : ℤ) - 2 * (coefficientTally (coefficientBatch S e) : ℤ)).natAbs : ℝ) =
      |(m : ℝ) - 2 * (coefficientTally (coefficientBatch S e) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast
    rfl
  rw [mul_comm, ← hnatAbs]
  exact_mod_cast Iff.rfl

private theorem listAllMask_indicatorList_ofFn {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    bitVal (ZMod 2) (listAllMask (indicatorList S) (List.ofFn x)) = monomial (ZMod 2) S x := by
  have hall : listAllMask (indicatorList S) (List.ofFn x) = true ↔ ∀ i ∈ S, x i = true := by
    unfold listAllMask
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      have hzip : (!decide (i ∈ S) || x i) ∈
          List.zipWith (fun a b => !a || b) (indicatorList S) (List.ofFn x) := by
        have hi' : i.val < (List.zipWith (fun a b => !a || b) (indicatorList S)
            (List.ofFn x)).length := by simp [indicatorList]
        have hget := List.getElem_mem hi'
        simpa [indicatorList] using hget
      have hval := h _ hzip
      simpa [hi] using hval
    · intro h b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have hjn : j < n := by
        simp only [List.length_zipWith, indicatorList, List.length_ofFn, min_self] at hj
        exact hj
      simp only [List.getElem_zipWith, indicatorList, List.getElem_ofFn, id_eq]
      by_cases hmem : (⟨j, hjn⟩ : Fin n) ∈ S
      · simp [hmem, h ⟨j, hjn⟩ hmem]
      · simp [hmem]
  rw [monomial_apply]
  cases hb : listAllMask (indicatorList S) (List.ofFn x) <;> split_ifs <;> simp_all [bitVal]

private theorem listDot_eq_sum_bitVal {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length) :
    bitVal (ZMod 2) (listDot l₁ l₂) =
      ∑ j : Fin l₁.length,
        bitVal (ZMod 2) l₁[j.val] * bitVal (ZMod 2) (l₂[j.val]'(hl ▸ j.isLt)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hl
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b l₂ =>
      have hl' : l₁.length = l₂.length := by simpa using hl
      have hsum :
          (∑ j : Fin (a :: l₁).length,
            bitVal (ZMod 2) (a :: l₁)[j.val] * bitVal (ZMod 2) ((b :: l₂)[j.val]'(hl ▸ j.isLt))) =
          bitVal (ZMod 2) a * bitVal (ZMod 2) b +
            ∑ j : Fin l₁.length,
              bitVal (ZMod 2) l₁[j.val] * bitVal (ZMod 2) (l₂[j.val]'(hl' ▸ j.isLt)) := by
        simpa using Fin.sum_univ_succ (fun j : Fin (l₁.length + 1) =>
          bitVal (ZMod 2) (a :: l₁)[j.val] * bitVal (ZMod 2) ((b :: l₂)[j.val]'(hl ▸ j.isLt)))
      rw [listDot_cons, hsum, ← ih hl']
      cases a <;> cases b <;> cases listDot l₁ l₂ <;> decide

private theorem eval_f2MonomialSystem_holds {n d m : ℕ} (f : BitString n → Bool)
    (x : Fin m → BitString n) (sol : List Bool) (hsol : sol.length = (exactMasks n d).length) :
    let masks := exactMasks n d
    let q : BitString n → ZMod 2 := fun v =>
      ∑ j : Fin masks.length,
        bitVal (ZMod 2) (sol[j.val]'(hsol.symm ▸ j.isLt)) *
          monomial (ZMod 2) (supportOfList n masks[j.val]) v
    Dense.Holds (f2MonomialSystem masks (sampleSystem (examples f x)).rows) sol ↔
      ∀ r : Fin m, q (x r) = bitVal (ZMod 2) (f (x r)) := by
  intro masks q
  have hbit_inj : ∀ a b : Bool, bitVal (ZMod 2) a = bitVal (ZMod 2) b ↔ a = b := by decide
  constructor
  · intro hH r
    have hmem : ⟨masks.map fun w => listAllMask w (List.ofFn (x r)), f (x r)⟩ ∈
        f2MonomialSystem masks (sampleSystem (examples f x)).rows := by
      unfold f2MonomialSystem
      refine List.mem_map.mpr ⟨⟨List.ofFn (x r), f (x r)⟩, ?_, rfl⟩
      simp only [sampleSystem, List.mem_ofFn]
      exact ⟨r, rfl⟩
    have hr := hH _ hmem
    have hlen : (masks.map fun w => listAllMask w (List.ofFn (x r))).length = sol.length := by
      simp [masks, hsol]
    have hdot := listDot_eq_sum_bitVal hlen
    dsimp only at hr
    rw [hr] at hdot
    rw [hdot]
    let e : Fin (masks.map fun w => listAllMask w (List.ofFn (x r))).length ≃ Fin masks.length :=
      finCongr (List.length_map _)
    refine Fintype.sum_equiv e.symm
      (fun j : Fin masks.length =>
        bitVal (ZMod 2) (sol[j.val]'(hsol.symm ▸ j.isLt)) *
          monomial (ZMod 2) (supportOfList n masks[j.val]) (x r))
      (fun j : Fin (masks.map fun w => listAllMask w (List.ofFn (x r))).length =>
        bitVal (ZMod 2) (masks.map fun w => listAllMask w (List.ofFn (x r)))[j.val] *
          bitVal (ZMod 2) (sol[j.val]'(hlen ▸ j.isLt))) fun j => ?_
    simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, List.getElem_map]
    have hwlen : masks[j.val].length = n := (length_of_mem_exactMasks (List.getElem_mem j.isLt)).1
    have hind : masks[j.val] = indicatorList (supportOfList n masks[j.val]) :=
      (indicatorList_supportOfList hwlen).symm
    conv_rhs => rw [hind, listAllMask_indicatorList_ofFn]
    rw [mul_comm]
  · intro hall row hrow
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
    simp only [sampleSystem, List.mem_ofFn] at he
    obtain ⟨r, rfl⟩ := he
    dsimp only [examples_apply]
    rw [← hbit_inj]
    have hlen : (masks.map fun w => listAllMask w (List.ofFn (x r))).length = sol.length := by
      simp [masks, hsol]
    rw [listDot_eq_sum_bitVal hlen, ← hall r]
    let e : Fin (masks.map fun w => listAllMask w (List.ofFn (x r))).length ≃ Fin masks.length :=
      finCongr (List.length_map _)
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp only [e, finCongr_apply, Fin.val_cast, List.getElem_map]
    have hwlen : masks[j.val].length = n :=
      (length_of_mem_exactMasks (List.getElem_mem (by simpa using j.isLt))).1
    have hind : masks[j.val] = indicatorList (supportOfList n masks[j.val]) :=
      (indicatorList_supportOfList hwlen).symm
    conv_lhs => rw [hind, listAllMask_indicatorList_ofFn]
    rw [mul_comm]

private theorem nodup_exactMasks (n d : ℕ) : (exactMasks n d).Nodup := by
  have hinj : Function.Injective (indicatorList (n := n)) := indicatorList_injective
  exact (exactMasks_perm n d).nodup_iff.mpr ((Finset.nodup_toList _).map hinj)

private theorem mosFourierFind_of_accurate {n k m : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    {f : BitString n → Bool} (hf : IsJunta k f) (x : Fin m → BitString n)
    (hacc : ∀ S : Finset (Fin n), #S ≤ mosDegree k →
      |empiricalCoeff (examples f x) S - fourierCoeff (fun y => signVal (f y)) S| <
        1 / (2 : ℝ) ^ k) :
    (∀ j, mosFourierFind n k (sampleSystem (examples f x)).rows = some j →
      ∃ hj : j < n, influence ⟨j, hj⟩ (fun y => signVal (f y)) ≠ 0) ∧
    (¬ IsCorrelationImmune (mosDegree k) f →
      ∃ j, mosFourierFind n k (sampleSystem (examples f x)).rows = some j) := by
  have hsound : ∀ j ∈ mosFourierHits n k (sampleSystem (examples f x)).rows,
      ∃ hj : j < n, influence ⟨j, hj⟩ (fun y => signVal (f y)) ≠ 0 := by
    intro j hj
    obtain ⟨w, hw, hhit⟩ := List.mem_flatMap.mp hj
    split_ifs at hhit with hcond
    · have hjw : j = w.idxOf true := by simpa using hhit
      subst hjw
      obtain ⟨hwlen, hwd⟩ := length_of_mem_exactMasks hw
      have hind : w = indicatorList (supportOfList n w) := (indicatorList_supportOfList hwlen).symm
      rw [hind] at hcond
      have hge := ((mosFourierHit_iff_empiricalCoeff hm (examples f x)
        (supportOfList n w)).mp hcond).2
      have hne : fourierCoeff (fun y => signVal (f y)) (supportOfList n w) ≠ 0 := by
        intro h0
        have hlt := hacc (supportOfList n w) hwd
        rw [h0, sub_zero] at hlt
        linarith
      have hcont : w.contains true = true := by
        rw [← hind] at hcond
        simp only [mosFourierHit, Bool.and_eq_true] at hcond
        exact hcond.1.1
      obtain ⟨hlt, hmem⟩ := idxOf_true_lt_and_mem hwlen hcont
      exact ⟨hlt, influence_ne_zero_of_fourierCoeff_ne_zero hmem hne⟩
    · simp at hhit
  refine ⟨fun j hj => hsound j (List.mem_of_head? hj), fun hnotci => ?_⟩
  simp only [IsCorrelationImmune, not_forall] at hnotci
  obtain ⟨S, hSne, hSd, hSf⟩ := hnotci
  have hw : indicatorList S ∈ exactMasks n (mosDegree k) :=
    (exactMasks_perm n (mosDegree k)).mem_iff.mpr
      (List.mem_map.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSd⟩),
        rfl⟩)
  have hlow : (2 : ℝ) / (2 : ℝ) ^ k ≤ |fourierCoeff (fun y => signVal (f y)) S| := by
    have h1 := abs_fourierCoeff_ge_of_isJunta hf hSf
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ, mul_comm]
    rw [hpow, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    exact h1
  have hlt := hacc S hSd
  have hemp : (1 : ℝ) / (2 : ℝ) ^ k ≤ |empiricalCoeff (examples f x) S| := by
    have htri := abs_sub_abs_le_abs_sub (fourierCoeff (fun y => signVal (f y)) S)
      (empiricalCoeff (examples f x) S)
    rw [abs_sub_comm] at htri
    have h2 : (2 : ℝ) / (2 : ℝ) ^ k = 2 * ((1 : ℝ) / (2 : ℝ) ^ k) := by ring
    linarith
  have hhit : mosFourierHit k (sampleSystem (examples f x)).rows (indicatorList S) = true :=
    (mosFourierHit_iff_empiricalCoeff hm (examples f x) S).mpr ⟨hSne, hemp⟩
  have hne_hits : mosFourierHits n k (sampleSystem (examples f x)).rows ≠ [] := by
    intro hemp_list
    have hmem : (indicatorList S).idxOf true ∈
        mosFourierHits n k (sampleSystem (examples f x)).rows :=
      List.mem_flatMap.mpr ⟨indicatorList S, hw, by simp [hhit]⟩
    rw [hemp_list] at hmem
    simp at hmem
  cases hhd : mosFourierHits n k (sampleSystem (examples f x)).rows with
  | nil => exact (hne_hits hhd).elim
  | cons j _ => exact ⟨j, by simp [mosFourierFind, hhd]⟩

private theorem f2MonomialSystem_solve_eq {n ℓ m : ℕ} {f : BitString n → Bool}
    (hf_mem : (fun y => bitVal (ZMod 2) (f y)) ∈ lowDegree (ZMod 2) (Fin n) ℓ)
    (x : Fin m → BitString n)
    (huniq : ∀ q ∈ lowDegree (ZMod 2) (Fin n) ℓ,
      (∀ r : Fin m, q (x r) = bitVal (ZMod 2) (f (x r))) →
      q = fun y => bitVal (ZMod 2) (f y)) :
    let masks := exactMasks n ℓ
    let c : Finset (Fin n) → ZMod 2 :=
      subsetMobius (fun T => bitVal (ZMod 2) (f fun i => decide (i ∈ T)))
    Dense.solve ⟨masks.length, f2MonomialSystem masks (sampleSystem (examples f x)).rows⟩ =
      some (masks.map fun w => decide (c (supportOfList n w) = 1)) := by
  intro masks c
  let sol_f : List Bool := masks.map fun w => decide (c (supportOfList n w) = 1)
  have hsol_len : sol_f.length = masks.length := List.length_map _
  have hbit_c (S : Finset (Fin n)) : bitVal (ZMod 2) (decide (c S = 1)) = c S :=
    (by decide : ∀ z : ZMod 2, bitVal (ZMod 2) (decide (z = 1)) = z) (c S)
  have hsum_eq (v : BitString n) :
      ∑ j : Fin masks.length,
        bitVal (ZMod 2) (sol_f[j.val]'(hsol_len.symm ▸ j.isLt)) *
          monomial (ZMod 2) (supportOfList n masks[j.val]) v =
        bitVal (ZMod 2) (f v) := by
    let L₀ := (Finset.univ.filter fun S : Finset (Fin n) => #S ≤ ℓ).toList
    have hlhs : (∑ j : Fin masks.length,
          bitVal (ZMod 2) (sol_f[j.val]'(hsol_len.symm ▸ j.isLt)) *
            monomial (ZMod 2) (supportOfList n masks[j.val]) v) =
        (masks.map fun w =>
          c (supportOfList n w) * monomial (ZMod 2) (supportOfList n w) v).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro j _ _
      simp only [List.getElem_ofFn, List.getElem_map, sol_f, hbit_c]
    rw [hlhs, ((exactMasks_perm n ℓ).map _).sum_eq]
    simp only [List.map_map, Function.comp_def, supportOfList_indicatorList]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
    have htoFin : L₀.toFinset = Finset.univ.filter fun S : Finset (Fin n) => #S ≤ ℓ := by
      ext S
      simp [L₀]
    rw [htoFin]
    have hexp := congrFun (eq_sum_subsetMobius_smul_monomial (fun y => bitVal (ZMod 2) (f y))) v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
    rw [hexp]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
    have hgt : ℓ < #S := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    dsimp only [c]
    rw [subsetMobius_eq_zero_of_mem_lowDegree hf_mem hgt, zero_mul]
  have hH_f : Dense.Holds (f2MonomialSystem masks (sampleSystem (examples f x)).rows) sol_f :=
    (eval_f2MonomialSystem_holds f x sol_f hsol_len).mpr fun r => hsum_eq (x r)
  have hW :
      Dense.Width masks.length (f2MonomialSystem masks (sampleSystem (examples f x)).rows) := by
    intro row hrow
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hrow
    simp
  have huniq_sol : ∀ b : List Bool, b.length = masks.length →
      Dense.Holds (f2MonomialSystem masks (sampleSystem (examples f x)).rows) b → b = sol_f := by
    intro b hblen hbH
    let qb : BitString n → ZMod 2 := fun v =>
      ∑ j : Fin masks.length,
        bitVal (ZMod 2) (b[j.val]'(hblen.symm ▸ j.isLt)) *
          monomial (ZMod 2) (supportOfList n masks[j.val]) v
    have hqb_mem : qb ∈ lowDegree (ZMod 2) (Fin n) ℓ := by
      have hqb_def : qb = ∑ j : Fin masks.length,
          (bitVal (ZMod 2) (b[j.val]'(hblen.symm ▸ j.isLt))) •
            monomial (ZMod 2) (supportOfList n masks[j.val]) := by
        funext v
        simp [qb]
      rw [hqb_def]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (monomial_mem_lowDegree (length_of_mem_exactMasks (List.getElem_mem j.isLt)).2)
    have hqb_eq := huniq qb hqb_mem ((eval_f2MonomialSystem_holds f x b hblen).mp hbH)
    have hcoeff_eq (j : Fin masks.length) :
        bitVal (ZMod 2) (b[j.val]'(hblen.symm ▸ j.isLt)) = c (supportOfList n masks[j.val]) := by
      have hmob := congrArg (fun g : BitString n → ZMod 2 =>
        subsetMobius (fun T => g fun i => decide (i ∈ T)) (supportOfList n masks[j.val])) hqb_eq
      dsimp only [c]
      rw [← hmob]
      have hlin : subsetMobius (fun T => qb fun i => decide (i ∈ T))
            (supportOfList n masks[j.val]) =
          ∑ l : Fin masks.length, bitVal (ZMod 2) (b[l.val]'(hblen.symm ▸ l.isLt)) *
            subsetMobius (fun T => monomial (ZMod 2) (supportOfList n masks[l.val])
              fun i => decide (i ∈ T)) (supportOfList n masks[j.val]) := by
        simp only [subsetMobius, qb, Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun U _ => ?_
        rw [zsmul_eq_mul, zsmul_eq_mul]
        ring
      rw [hlin, Finset.sum_eq_single j]
      · rw [subsetMobius_monomial]
        simp
      · intro l _ hlj
        have hne_S : supportOfList n masks[l.val] ≠ supportOfList n masks[j.val] := fun hS => by
          have hwl := (length_of_mem_exactMasks (List.getElem_mem l.isLt)).1
          have hwj := (length_of_mem_exactMasks (List.getElem_mem j.isLt)).1
          exact hlj (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_exactMasks n ℓ)).mp
            (supportOfList_injective_of_length hwl hwj hS)))
        rw [subsetMobius_monomial]
        simp [hne_S]
      · intro h
        exact absurd (Finset.mem_univ j) h
    apply List.ext_getElem (by omega)
    intro j hj1 _
    have h1 := hcoeff_eq ⟨j, hblen ▸ hj1⟩
    simp only [sol_f, List.getElem_map]
    rw [← hbit_c] at h1
    cases hb : b[j] <;> cases hc : decide (c (supportOfList n masks[j]) = 1) <;> simp_all
  exact (Dense.solve_eq_some_iff _ sol_f).mpr ⟨hW, hsol_len, hH_f, huniq_sol⟩

private theorem exists_nonempty_subsetMobius_ne_zero {n ℓ : ℕ} {f : BitString n → Bool}
    (hf_mem : (fun y => bitVal (ZMod 2) (f y)) ∈ lowDegree (ZMod 2) (Fin n) ℓ)
    (hnc : ∃ a b, f a ≠ f b) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ #S ≤ ℓ ∧
      subsetMobius (fun T => bitVal (ZMod 2) (f fun i => decide (i ∈ T))) S ≠ 0 := by
  by_contra hall
  push Not at hall
  have hconst : ∀ y : BitString n, bitVal (ZMod 2) (f y) =
      subsetMobius (fun T => bitVal (ZMod 2) (f fun i => decide (i ∈ T))) ∅ := by
    intro y
    have hexp := congrFun (eq_sum_subsetMobius_smul_monomial (fun z => bitVal (ZMod 2) (f z))) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
    rw [hexp, Finset.sum_eq_single ∅]
    · simp [monomial_apply]
    · intro S _ hSne
      by_cases hSℓ : #S ≤ ℓ
      · rw [hall S (Finset.ne_empty_iff_nonempty.mp hSne) hSℓ, zero_mul]
      · rw [subsetMobius_eq_zero_of_mem_lowDegree hf_mem (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨a, b, hab⟩ := hnc
  have hba := (hconst a).trans (hconst b).symm
  cases ha : f a <;> cases hb : f b <;> simp [ha, hb, bitVal] at hba hab

private theorem mosF2Find_of_unique_lowDegree {n k m : ℕ}
    {f : BitString n → Bool} (hf : IsJunta k f) (hnc : ∃ a b, f a ≠ f b)
    (hci : IsCorrelationImmune (mosDegree k) f) (x : Fin m → BitString n)
    (huniq : ∀ q ∈ lowDegree (ZMod 2) (Fin n) (mosF2Degree k),
      (∀ r : Fin m, q (x r) = bitVal (ZMod 2) (f (x r))) →
      q = fun y => bitVal (ZMod 2) (f y)) :
    ∃ j, mosF2Find n k (sampleSystem (examples f x)).rows = some j ∧
      ∃ hj : j < n, influence ⟨j, hj⟩ (fun y => signVal (f y)) ≠ 0 := by
  let ℓ := mosF2Degree k
  let masks := exactMasks n ℓ
  have hf_mem : (fun y => bitVal (ZMod 2) (f y)) ∈ lowDegree (ZMod 2) (Fin n) ℓ := by
    have hsub : k - mosDegree k = ℓ := by
      have := mosDegree_add_mosF2Degree k
      omega
    simpa [hsub] using mem_lowDegree_bitVal_of_isJunta_correlationImmune hf hci
  let c : Finset (Fin n) → ZMod 2 :=
    subsetMobius (fun T => bitVal (ZMod 2) (f fun i => decide (i ∈ T)))
  let sol_f : List Bool := masks.map fun w => decide (c (supportOfList n w) = 1)
  have hsol_len : sol_f.length = masks.length := List.length_map _
  have hsolve := f2MonomialSystem_solve_eq hf_mem x huniq
  obtain ⟨S₀, hS₀ne, hS₀ℓ, hS₀c⟩ := exists_nonempty_subsetMobius_ne_zero hf_mem hnc
  have hmem_S₀ : indicatorList S₀ ∈ masks :=
    (exactMasks_perm n ℓ).mem_iff.mpr
      (List.mem_map.mpr ⟨S₀,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀ℓ⟩), rfl⟩)
  obtain ⟨j₀, hj₀, hget₀⟩ := List.mem_iff_getElem.mp hmem_S₀
  have hne_hits : ((masks.zip sol_f).flatMap fun p =>
      if p.2 && p.1.contains true then [p.1.idxOf true] else []) ≠ [] := by
    intro hemp
    have hpair : (masks[j₀], sol_f[j₀]'(hsol_len.symm ▸ hj₀)) ∈ masks.zip sol_f := by
      have hlen : j₀ < (masks.zip sol_f).length := by simp [hsol_len, hj₀]
      simpa using List.getElem_mem hlen
    have hc1 : decide (c (supportOfList n masks[j₀]) = 1) = true := by
      rw [hget₀, supportOfList_indicatorList, decide_eq_true_eq]
      exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (c S₀) hS₀c
    have hcont : masks[j₀].contains true = true := by
      rw [hget₀, List.contains_iff_mem]
      obtain ⟨i₀, hi₀⟩ := hS₀ne
      simp only [indicatorList, List.mem_ofFn, decide_eq_true_eq]
      exact ⟨i₀, hi₀⟩
    have hcond : (sol_f[j₀]'(hsol_len.symm ▸ hj₀) && masks[j₀].contains true) = true := by
      have hs : sol_f[j₀]'(hsol_len.symm ▸ hj₀) = true := by simp [sol_f, hc1]
      rw [hs, hcont]
      rfl
    have hmem : masks[j₀].idxOf true ∈
        ((masks.zip sol_f).flatMap fun p =>
          if p.2 && p.1.contains true then [p.1.idxOf true] else []) :=
      List.mem_flatMap.mpr ⟨(masks[j₀], sol_f[j₀]'(hsol_len.symm ▸ hj₀)), hpair,
        by simp only [hcond, ↓reduceIte, List.mem_singleton]⟩
    rw [hemp] at hmem
    simp at hmem
  cases hhd : ((masks.zip sol_f).flatMap fun p =>
      if p.2 && p.1.contains true then [p.1.idxOf true] else []) with
  | nil => exact (hne_hits hhd).elim
  | cons j _ =>
    refine ⟨j, ?_, ?_⟩
    · dsimp only [mosF2Find, firstRelevantMask]
      change (match Dense.solve ⟨masks.length,
        f2MonomialSystem masks (sampleSystem (examples f x)).rows⟩ with
        | none => none
        | some sol => ((masks.zip sol).flatMap fun p =>
            if p.2 && p.1.contains true then [p.1.idxOf true] else []).head?) = some j
      rw [hsolve]
      dsimp only
      rw [hhd]
      rfl
    · have hmem : j ∈ ((masks.zip sol_f).flatMap fun p =>
          if p.2 && p.1.contains true then [p.1.idxOf true] else []) := by
        rw [hhd]
        exact List.mem_cons_self
      obtain ⟨p, hp, hhit⟩ := List.mem_flatMap.mp hmem
      split_ifs at hhit with hcond
      · have hjp : j = p.1.idxOf true := by simpa using hhit
        subst hjp
        obtain ⟨hpb, hpcont⟩ := Bool.and_eq_true _ _ |>.mp hcond
        obtain ⟨idx, hidx, hp_eq⟩ := List.mem_iff_getElem.mp hp
        simp only [List.length_zip, hsol_len, min_self] at hidx
        have hp1 : p.1 = masks[idx] := by
          have := congrArg Prod.fst hp_eq
          simpa using this.symm
        have hp2 : p.2 = decide (c (supportOfList n masks[idx]) = 1) := by
          have := congrArg Prod.snd hp_eq
          simpa [sol_f] using this.symm
        have hcne : c (supportOfList n p.1) ≠ 0 := by
          rw [hp1]
          rw [hp2, decide_eq_true_eq] at hpb
          rw [hpb]
          decide
        have hwlen := (length_of_mem_exactMasks (hp1 ▸ List.getElem_mem hidx)).1
        obtain ⟨hlt, hsupp⟩ := idxOf_true_lt_and_mem hwlen hpcont
        exact ⟨hlt, influence_ne_zero_of_subsetMobius_ne_zero hsupp hcne⟩
      · simp at hhit

private theorem mosFourier_bad_event_le {n k m₁ n' k' : ℕ} {δ' : ℝ} (hδ' : 0 < δ')
    (hm₁_pos : 1 ≤ m₁)
    (hm₁ : 2 * (4 : ℝ) ^ k * ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (4 / δ')) ≤ m₁)
    (hn' : n' ≤ n) (hk' : k' ≤ k) (g : BitString n' → Bool) :
    let T : Finset (Finset (Fin n')) := Finset.univ.filter fun S => #S ≤ mosDegree k'
    ((PMF.uniformOfFintype (Fin m₁ → BitString n')).toOuterMeasure
      {x | ∃ S ∈ T, (1 : ℝ) / (2 : ℝ) ^ k' ≤
        |empiricalCoeff (examples g x) S - fourierCoeff (fun z => signVal (g z)) S|}).toReal ≤
      δ' / 2 := by
  intro T
  have hcardT : #T ≤ (n' + 1) ^ mosDegree k' := by
    rw [show #T = ∑ j ∈ Finset.range (mosDegree k' + 1), n'.choose j by
      simpa [T, Fintype.card_fin] using
        Finset.card_filter_card_le_eq_sum_choose (α := Fin n') (mosDegree k')]
    calc ∑ j ∈ Finset.range (mosDegree k' + 1), n'.choose j
        ≤ ∑ j ∈ Finset.range (mosDegree k' + 1),
            n' ^ j * 1 ^ (mosDegree k' - j) * (mosDegree k').choose j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hle : j ≤ mosDegree k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch : n'.choose j ≤ n' ^ j := by
            rw [Nat.choose_eq_descFactorial_div_factorial]
            exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n' j)
          simpa using hch.trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos hle))
      _ = (n' + 1) ^ mosDegree k' := (add_pow n' 1 (mosDegree k')).symm
  have htail := uniform_exists_abs_empiricalCoeff_sub_ge_le (by omega : 0 < m₁) g T
    (γ := 1 / (2 : ℝ) ^ k') (by positivity)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have harg : (mosDegree k' : ℝ) * Real.log (n' + 1 : ℝ) + Real.log (4 / δ') ≤
      (m₁ : ℝ) * (1 / (2 : ℝ) ^ k') ^ 2 / 2 := by
    have hpow4 : (4 : ℝ) ^ k' ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk'
    have hd_le : (mosDegree k' : ℝ) ≤ (mosDegree k : ℝ) := Nat.cast_le.mpr (mosDegree_mono hk')
    have hlog_nn : 0 ≤ Real.log (n' + 1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n')
    have hlog_le : Real.log (n' + 1 : ℝ) ≤ Real.log (n + 1 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hn' 1)
    have hstep1 : (mosDegree k' : ℝ) * Real.log (n' + 1 : ℝ) + Real.log (4 / δ') ≤
        (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (4 / δ') := by
      have := mul_le_mul hd_le hlog_le hlog_nn (Nat.cast_nonneg _)
      linarith
    have h4sq : ((1 : ℝ) / (2 : ℝ) ^ k') ^ 2 = 1 / (4 : ℝ) ^ k' := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4sq]
    have hdiv : (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (4 / δ') ≤
        (m₁ : ℝ) / (2 * (4 : ℝ) ^ k) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hdiv2 : (m₁ : ℝ) / (2 * (4 : ℝ) ^ k) ≤ (m₁ : ℝ) * (1 / (4 : ℝ) ^ k') / 2 := by
      have : (m₁ : ℝ) * (1 / (4 : ℝ) ^ k') / 2 = (m₁ : ℝ) / (2 * (4 : ℝ) ^ k') := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    linarith
  have hexp : Real.exp (-((m₁ : ℝ) * (1 / (2 : ℝ) ^ k') ^ 2) / 2) ≤
      ((n' + 1 : ℝ) ^ mosDegree k')⁻¹ * (δ' / 4) := by
    have hneg : -((m₁ : ℝ) * (1 / (2 : ℝ) ^ k') ^ 2) / 2 ≤
        -((mosDegree k' : ℝ) * Real.log (n' + 1 : ℝ) + Real.log (4 / δ')) := by linarith
    calc Real.exp (-((m₁ : ℝ) * (1 / (2 : ℝ) ^ k') ^ 2) / 2)
        ≤ Real.exp (-((mosDegree k' : ℝ) * Real.log (n' + 1 : ℝ) + Real.log (4 / δ'))) :=
          Real.exp_le_exp.mpr hneg
      _ = Real.exp (-((mosDegree k' : ℝ) * Real.log (n' + 1 : ℝ))) *
            Real.exp (-Real.log (4 / δ')) := by rw [neg_add, Real.exp_add]
      _ = ((n' + 1 : ℝ) ^ mosDegree k')⁻¹ * (δ' / 4) := by
          rw [Real.exp_neg, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by positivity),
            Real.exp_log (by positivity), inv_div]
  calc (#T : ℝ) * (2 * Real.exp (-((m₁ : ℝ) * (1 / (2 : ℝ) ^ k') ^ 2) / 2))
      ≤ ((n' + 1 : ℝ) ^ mosDegree k') * (2 * (((n' + 1 : ℝ) ^ mosDegree k')⁻¹ * (δ' / 4))) :=
        mul_le_mul (by exact_mod_cast hcardT)
          (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity) (by positivity)
    _ = δ' / 2 := by
        have hne : ((n' + 1 : ℝ) ^ mosDegree k') ≠ 0 := by positivity
        field_simp [hne]
        ring

private theorem mosF2_bad_event_le {n k m₂ n' k' : ℕ} {δ' : ℝ} (hδ' : 0 < δ')
    (hm₂ : 2 * (2 : ℝ) ^ mosF2Degree k * ((n : ℝ) ^ mosF2Degree k + Real.log (2 / δ')) ≤ m₂)
    (hn' : n' ≤ n) (hk' : k' ≤ k) {g : BitString n' → Bool} (hg : IsJunta k' g)
    (hnc : ∃ a b, g a ≠ g b) (hci : IsCorrelationImmune (mosDegree k') g) :
    ((PMF.uniformOfFintype (Fin m₂ → BitString n')).toOuterMeasure
      {x | ∃ q ∈ lowDegree (ZMod 2) (Fin n') (mosF2Degree k'),
        q ≠ (fun z => bitVal (ZMod 2) (g z)) ∧ ∀ r, q (x r) = bitVal (ZMod 2) (g (x r))}).toReal ≤
      δ' / 2 := by
  have hf_mem : (fun z => bitVal (ZMod 2) (g z)) ∈
      lowDegree (ZMod 2) (Fin n') (mosF2Degree k') := by
    have hsub : k' - mosDegree k' = mosF2Degree k' := by
      have := mosDegree_add_mosF2Degree k'
      omega
    simpa [hsub] using mem_lowDegree_bitVal_of_isJunta_correlationImmune hg hci
  have hm₂' : 2 * (2 : ℝ) ^ mosF2Degree k' *
      ((n' : ℝ) ^ mosF2Degree k' + Real.log (1 / (δ' / 2))) ≤ m₂ := by
    have hℓ : mosF2Degree k' ≤ mosF2Degree k := mosF2Degree_mono hk'
    have h2p : (2 : ℝ) ^ mosF2Degree k' ≤ (2 : ℝ) ^ mosF2Degree k :=
      pow_le_pow_right₀ (by norm_num) hℓ
    have hnp : (n' : ℝ) ^ mosF2Degree k' ≤ (n : ℝ) ^ mosF2Degree k := by
      by_cases hn0 : n = 0
      · have hn'0 : n' = 0 := by omega
        subst hn0 hn'0
        by_cases hℓ' : mosF2Degree k' = 0
        · by_cases hℓk : mosF2Degree k = 0
          · simp [hℓ', hℓk]
          · obtain ⟨a, b, hab⟩ := hnc
            exact (hab (congrArg g (Subsingleton.elim a b))).elim
        · simp [zero_pow hℓ']
      · calc (n' : ℝ) ^ mosF2Degree k'
            ≤ (n : ℝ) ^ mosF2Degree k' :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn') _
          _ ≤ (n : ℝ) ^ mosF2Degree k :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hℓ
    have hlog_eq : (1 : ℝ) / (δ' / 2) = 2 / δ' := by field_simp
    rw [hlog_eq]
    by_cases hnn : 0 ≤ (n' : ℝ) ^ mosF2Degree k' + Real.log (2 / δ')
    · exact (mul_le_mul (mul_le_mul_of_nonneg_left h2p (by norm_num))
        (add_le_add hnp le_rfl) hnn
        (by positivity : 0 ≤ 2 * (2 : ℝ) ^ mosF2Degree k)).trans hm₂
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnn)).trans
        (Nat.cast_nonneg _)
  have htail := uniform_exists_ne_forall_eq_le_of_sample_bound
    (δ := δ' / 2) (by positivity) hf_mem hm₂'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

/-- **Failure probability of `mosRelevantFinder`**: on `m₁ + m₂` uniform random examples of any
nonconstant `k'`-junta (`1 ≤ k' ≤ k`, `n' ≤ n`), `mosRelevantFinder` fails to return a coordinate
of nonzero influence with probability at most `δ'`. -/
theorem mosRelevantFinder_failure_le {n k m₁ m₂ : ℕ} {δ' : ℝ} (hδ' : 0 < δ')
    (hm₁ : 2 * (4 : ℝ) ^ k * ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (4 / δ')) ≤ m₁)
    (hm₂ : 2 * (2 : ℝ) ^ mosF2Degree k *
      ((n : ℝ) ^ mosF2Degree k + Real.log (2 / δ')) ≤ m₂)
    {n' k' : ℕ} (hn' : n' ≤ n) (hk'1 : 1 ≤ k') (hk' : k' ≤ k)
    (g : BitString n' → Bool) (hg : IsJunta k' g) (hnc : ∃ a b, g a ≠ g b) :
    ((PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n')).toOuterMeasure
      {y | match mosRelevantFinder ⟨m₁, n', k', (sampleSystem (examples g y)).rows⟩ with
           | some j => ¬∃ hj : j < n', influence ⟨j, hj⟩ (fun z => signVal (g z)) ≠ 0
           | none => True}).toReal ≤ δ' := by
  classical
  by_cases hδ1 : 1 ≤ δ'
  · rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
    exact (div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _)
      (Nat.cast_nonneg _)).trans hδ1
  have hδlt : δ' < 1 := lt_of_not_ge hδ1
  have hm₁_pos : 1 ≤ m₁ := by
    have hlog1 : (1 : ℝ) ≤ Real.log (4 / δ') := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by
        rw [le_div_iff₀ hδ']
        nlinarith [Real.exp_one_lt_d9])
    have hlogn : 0 ≤ (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n))
    have hpow4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hmR : (1 : ℝ) ≤ m₁ := by nlinarith
    exact_mod_cast hmR
  let emb₁ : Fin m₁ ↪ Fin (m₁ + m₂) :=
    ⟨fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m₁ m₂)⟩,
     fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb₂ : Fin m₂ ↪ Fin (m₁ + m₂) :=
    ⟨fun j => ⟨m₁ + j.val, Nat.add_lt_add_left j.isLt m₁⟩,
     fun a b h => Fin.ext (by
       have := congrArg Fin.val h
       dsimp only at this
       omega)⟩
  have htake (y : Fin (m₁ + m₂) → BitString n') :
      (sampleSystem (examples g y)).rows.take m₁ =
        (sampleSystem (examples g (fun j => y (emb₁ j)))).rows := by
    apply List.ext_getElem (by simp [sampleSystem])
    intro j _ _
    simp only [List.getElem_take, sampleSystem, List.getElem_ofFn, examples_apply, emb₁]
    rfl
  have hdrop (y : Fin (m₁ + m₂) → BitString n') :
      (sampleSystem (examples g y)).rows.drop m₁ =
        (sampleSystem (examples g (fun j => y (emb₂ j)))).rows := by
    apply List.ext_getElem (by simp [sampleSystem])
    intro j _ _
    simp only [List.getElem_drop, sampleSystem, List.getElem_ofFn, examples_apply, emb₂]
    rfl
  let T : Finset (Finset (Fin n')) := Finset.univ.filter fun S => #S ≤ mosDegree k'
  let Bad₁ : Set (Fin m₁ → BitString n') :=
    {x | ∃ S ∈ T, (1 : ℝ) / (2 : ℝ) ^ k' ≤
      |empiricalCoeff (examples g x) S - fourierCoeff (fun z => signVal (g z)) S|}
  let Bad₂ : Set (Fin m₂ → BitString n') :=
    {x | ∃ q ∈ lowDegree (ZMod 2) (Fin n') (mosF2Degree k'),
      q ≠ (fun z => bitVal (ZMod 2) (g z)) ∧ ∀ r, q (x r) = bitVal (ZMod 2) (g (x r))}
  have hBad₁_le := mosFourier_bad_event_le hδ' hm₁_pos hm₁ hn' hk' g
  let μ := (PMF.uniformOfFintype (Fin (m₁ + m₂) → BitString n')).toOuterMeasure
  have hacc_of_notMem {y : Fin (m₁ + m₂) → BitString n'}
      (h1 : (fun j => y (emb₁ j)) ∉ Bad₁) :
      ∀ S : Finset (Fin n'), #S ≤ mosDegree k' →
        |empiricalCoeff (examples g (fun j => y (emb₁ j))) S -
          fourierCoeff (fun z => signVal (g z)) S| < 1 / (2 : ℝ) ^ k' := fun S hS => by
    by_contra hge
    exact h1 ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, not_lt.mp hge⟩
  by_cases hci : IsCorrelationImmune (mosDegree k') g
  · have hsub : {y : Fin (m₁ + m₂) → BitString n' |
          match mosRelevantFinder ⟨m₁, n', k', (sampleSystem (examples g y)).rows⟩ with
          | some j => ¬∃ hj : j < n', influence ⟨j, hj⟩ (fun z => signVal (g z)) ≠ 0
          | none => True} ⊆
        {y | (fun j => y (emb₁ j)) ∈ Bad₁} ∪ {y | (fun j => y (emb₂ j)) ∈ Bad₂} := by
      intro y hy
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
      have huniq : ∀ q ∈ lowDegree (ZMod 2) (Fin n') (mosF2Degree k'),
          (∀ r, q (y (emb₂ r)) = bitVal (ZMod 2) (g (y (emb₂ r)))) →
          q = fun z => bitVal (ZMod 2) (g z) := fun q hq hall => by
        by_contra hne
        exact hnot.2 ⟨q, hq, hne, hall⟩
      have hB1 := (mosFourierFind_of_accurate (by omega) hk'1 hg _ (hacc_of_notMem hnot.1)).1
      have hB2 := mosF2Find_of_unique_lowDegree hg hnc hci _ huniq
      dsimp only [Set.mem_ofPred_eq, mosRelevantFinder] at hy
      rw [htake y, hdrop y] at hy
      cases hf1 : mosFourierFind n' k' (sampleSystem (examples g (fun j => y (emb₁ j)))).rows with
      | some j =>
        rw [hf1] at hy
        exact hy (hB1 j hf1)
      | none =>
        rw [hf1] at hy
        obtain ⟨j, hj_eq, hj_rel⟩ := hB2
        rw [hj_eq] at hy
        exact hy hj_rel
    have hBad₂_le := mosF2_bad_event_le hδ' hm₂ hn' hk' hg hnc hci
    have hm := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := μ) hsub)
    have hunion := uniform_toReal_union_le
      {y : Fin (m₁ + m₂) → BitString n' | (fun j => y (emb₁ j)) ∈ Bad₁}
      {y : Fin (m₁ + m₂) → BitString n' | (fun j => y (emb₂ j)) ∈ Bad₂}
    have hm₁_eq := uniform_restrict_block_eq emb₁ Bad₁
    have hm₂_eq := uniform_restrict_block_eq emb₂ Bad₂
    change (μ {y | (fun j => y (emb₁ j)) ∈ Bad₁}).toReal = _ at hm₁_eq
    change (μ {y | (fun j => y (emb₂ j)) ∈ Bad₂}).toReal = _ at hm₂_eq
    linarith
  · have hsub : {y : Fin (m₁ + m₂) → BitString n' |
          match mosRelevantFinder ⟨m₁, n', k', (sampleSystem (examples g y)).rows⟩ with
          | some j => ¬∃ hj : j < n', influence ⟨j, hj⟩ (fun z => signVal (g z)) ≠ 0
          | none => True} ⊆
        {y | (fun j => y (emb₁ j)) ∈ Bad₁} := by
      intro y hy
      by_contra h1
      have hB1 := mosFourierFind_of_accurate (by omega) hk'1 hg _ (hacc_of_notMem h1)
      obtain ⟨j, hj_eq⟩ := hB1.2 hci
      dsimp only [Set.mem_ofPred_eq, mosRelevantFinder] at hy
      rw [htake y, hj_eq] at hy
      exact hy (hB1.1 j hj_eq)
    have hm := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := μ) hsub)
    have hm₁_eq := uniform_restrict_block_eq emb₁ Bad₁
    change (μ {y | (fun j => y (emb₁ j)) ∈ Bad₁}).toReal = _ at hm₁_eq
    linarith

end MOSFinder

/-! ### Section 3: Exact `k`-junta learning (O'Donnell Theorem 6.36) -/

section MOSLearner

/-- The Mossel–O'Donnell–Servedio exact `k`-junta learner: instantiates `juntaTreeLearner` with
`mosRelevantFinder`. -/
@[expose] def mosJuntaLearner (n k m₀ m₁ m₂ N_node : ℕ) :
    Learner (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node) :=
  juntaTreeLearner mosRelevantFinder m₁ n k m₀ (m₁ + m₂) N_node

/-- **Mossel–O'Donnell–Servedio Exact `k`-Junta Learning**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]: with sample parameters
* `m₀ ≥ 2 ^ k * log (6 * 2 ^ (k + 1) / δ)`,
* `m₁ ≥ 2 * 4 ^ k * (⌈3k/4⌉ * log (n + 1) + log (12 * 2 ^ (k + 1) / δ))`,
* `m₂ ≥ 2 * 2 ^ ⌊k/4⌋ * (n ^ ⌊k/4⌋ + log (6 * 2 ^ (k + 1) / δ))`,
* `N_node ≥ max (2 * 2 ^ k * (m₀ + m₁ + m₂)) (2 * 4 ^ k * log (3 * 2 ^ (k + 1) / δ))`,
`mosJuntaLearner` learns `juntaClass n k` **exactly** (uniform error `0`) with confidence `1 - δ`.
The companion module `MOSJuntaTime` computes valid budgets on-machine and certifies native
multi-tape Turing machine time `O(n ^ ((3/4) * k) * poly(n, log (1 / δ)))` whenever `2 ^ k ≤ n ^ c`
(`k ≤ O(log n)`). -/
theorem mosJuntaLearner_learns {n k m₀ m₁ m₂ N_node : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm₀_const : (2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ m₀)
    (hm₁ : 2 * (4 : ℝ) ^ k *
      ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) +
        Real.log (12 * (2 : ℝ) ^ (k + 1) / δ)) ≤ m₁)
    (hm₂ : 2 * (2 : ℝ) ^ mosF2Degree k *
      ((n : ℝ) ^ mosF2Degree k + Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)) ≤ m₂)
    (hN_hits : 2 * 2 ^ k * (m₀ + (m₁ + m₂)) ≤ N_node)
    (hN_tail : 2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) ≤ N_node) :
    Learns (mosJuntaLearner n k m₀ m₁ m₂ N_node) (juntaClass n k) 0 δ := by
  refine juntaTreeLearner_learns mosRelevantFinder m₁ hδ hm₀_const hN_hits hN_tail
    fun {n' k'} hn' hk'1 hk' g hg hnc => ?_
  have h4 : (4 : ℝ) / (δ / (3 * (2 : ℝ) ^ (k + 1))) = 12 * (2 : ℝ) ^ (k + 1) / δ := by
    field_simp
    ring
  have h2 : (2 : ℝ) / (δ / (3 * (2 : ℝ) ^ (k + 1))) = 6 * (2 : ℝ) ^ (k + 1) / δ := by
    field_simp
    ring
  exact mosRelevantFinder_failure_le (δ' := δ / (3 * (2 : ℝ) ^ (k + 1))) (by positivity)
    (by rwa [h4]) (by rwa [h2]) hn' hk'1 hk' g hg hnc

end MOSLearner

end Cslib.MachineLearning.UniformLearning
