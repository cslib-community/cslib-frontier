/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.MonotoneBlockSensitivity
public import CslibFrontier.Computability.QueryComplexity.Sparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds on fractional monotone block sensitivity from sparsity

This module formalizes Sam McGuire's `O(log² spar(f))` and `O(log² spar̃_{1/3}(f))` upper bounds
on fractional monotone block sensitivity ([McGuire2026], Section 5, Theorems 3 and 4), improving
the `O(log⁴ spar(f))` bound of [KnopLovettMcGuireYuan2021b] and answering Open Question 4 of
[ByramjiJhaKayalMittal2025].

## Proof overview

Let `Y` and `μ` witness `b = FMBS(f)`, so `μ` is `b⁻¹`-smooth with respect to coordinates and
supported on `𝒲(f, Y)`. Draw `m = ⌊b / 4⌋` independent blocks `B₁, …, B_m ~ μ`, and consider the
Boolean function `g(z) = f(Y ∪ ⋃_{zⱼ = 1} Bⱼ)` on `{0, 1}^m`, which has sensitivity at least `m`
at `0^m`. For any family `𝓢` of `s ≥ 1` subsets of `[n]`, each coverage predicate
`C_S(z) = 1[S ⊆ Y ∪ ⋃_{zⱼ = 1} Bⱼ]` has a greedy ordinary decision tree (`coverTree`) that queries
blocks containing the least uncovered element of `S`. Any proposed path of length `t` occurs with
probability at most `b⁻ᵗ`, so a union bound over all at most `(2m)ᵗ` paths and `s` sets yields a
deterministic choice of blocks `B₁, …, B_m ∈ supp(μ)` for which every `C_S` (`S ∈ 𝓢`) has
decision-tree depth at most `⌊log₂ s⌋` (`exists_coverTree_depth_le`).

Taking `𝓢 = 𝓜(f̃)` for an optimal `ε`-approximator `f̃` of `f` (`2ε < 1`) produces an
`ε`-approximator `g̃(z) = f̃(Y ∪ ⋃_{zⱼ = 1} Bⱼ)` of `g` of degree at most `⌊log₂ spar̃_ε(f)⌋`.
The approximate version of the Nisan–Szegedy bound ([McGuire2026], Section 5, pp. 8–9)
(`one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree`) gives
`(1 - 2ε) · FMBS(f) ≤ 8 ⌊log₂ spar̃_ε(f)⌋² + 4(1 - 2ε)`
(`one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity`). Setting `ε = 0`
yields Theorem 3 (`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`) and setting `ε = 1 / 3` yields Theorem 4
(`FMBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4`).

For exact sparsity, the iterated Kushilevitz function gives the lower bound
`FMBS(f) = Ω((log₂ spar(f)) ^ log₃ 6)` ([McGuire2026], Section 2.2, p. 4).
For approximate sparsity, `OR_n` shows that the exponent 2 in Theorem 4 is optimal.
Indeed, `FMBS(OR_n) = n` and `log₂ spar̃_{1/3}(OR_n) ≤ (⌊√(2n)⌋ + 1) log₂(n + 1)`.

## Main results

* `Cslib.QueryComplexity.one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity`:
  general `ε`-approximate sparsity bound for all `2ε < 1`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_le_log_sq_sparsity`: [McGuire2026],
  Theorem 3 (`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`), answering [ByramjiJhaKayalMittal2025,
  Open Question 4].
* `Cslib.QueryComplexity.monotoneBlockSensitivity_le_log_sq_sparsity`: corollary for `MBS(f)`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_le_log_sq_approxSparsity`:
  [McGuire2026], Theorem 4 (`FMBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4`).
* `Cslib.QueryComplexity.monotoneBlockSensitivity_le_log_sq_approxSparsity`: corollary for `MBS(f)`.
* `Cslib.QueryComplexity.kushilevitzIter_log_sparsity_rpow_le_fmbs`: Kushilevitz lower bound
  `FMBS(kushilevitzIter t) ≥ (log₂ spar / 6) ^ log₃ 6` ([McGuire2026], Section 2.2).
* `Cslib.QueryComplexity.logb_approxSparsity_threshold_one_right_le`: `OR_n` sharpness bound for
  Theorem 4 ([McGuire2026], Section 2.2).

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [N. Nisan, A. Wigderson, *On rank vs. communication complexity*][NisanWigderson1995]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
* [F. Byramji, V. Jha, C. Kayal, R. Mittal, *Relations between monotone complexity measures based
  on decision tree complexity*][ByramjiJhaKayalMittal2025]
* [A. Chattopadhyay, Y. Dahiya, S. Lovett, *Restriction trees for sparsity and
  applications*][ChattopadhyayDahiyaLovett2026]
-/

public section

open scoped NNReal

namespace Cslib.QueryComplexity

open BitString Finset

section GreedyCoverTree

variable {n m : ℕ}

/-- The greedy ordinary decision tree computing `z ↦ 1[S ⊆ U ∪ ⋃_{i ∈ avail, z i = true} B i]`
([McGuire2026], Section 5): at each step pick the least uncovered coordinate `v ∈ S \ U` and query
the first available block containing `v`. -/
private def coverTree (S : Finset (Fin n)) (B : Fin m → Block n)
    (U : Finset (Fin n)) (avail : Finset (Fin m)) : DecisionTree (Fin m) Bool :=
  if hSU : S ⊆ U then
    .leaf true
  else
    let hne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr hSU
    let v := (S \ U).min' hne
    let cands := avail.filter fun i => v ∈ B i
    if hc : cands.Nonempty then
      let i := cands.min' hc
      have hi : i ∈ avail := (Finset.mem_filter.mp (Finset.min'_mem cands hc)).1
      have _ : #(avail.erase i) < #avail := Finset.card_erase_lt_of_mem hi
      .node i (coverTree S B U (avail.erase i)) (coverTree S B (U ∪ B i) (avail.erase i))
    else
      .leaf false
termination_by #avail

/-- Correctness of `coverTree`: it evaluates to `true` iff `S` is covered by `U` together with the
available blocks selected by `z`. -/
private theorem eval_coverTree (S : Finset (Fin n)) (B : Fin m → Block n)
    (U : Finset (Fin n)) (avail : Finset (Fin m)) (z : BitString m) :
    (coverTree S B U avail).eval z =
      decide (S ⊆ U ∪ avail.biUnion fun i => if z i then B i else ∅) := by
  unfold coverTree
  by_cases hSU : S ⊆ U
  · rw [dite_eq_left hSU]
    simp [hSU.trans Finset.subset_union_left]
  · rw [dite_eq_right hSU]
    dsimp only
    set hne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr hSU
    set v := (S \ U).min' hne
    set cands := avail.filter fun i => v ∈ B i
    by_cases hc : cands.Nonempty
    · rw [dite_eq_left hc]
      set i := cands.min' hc
      have hi : i ∈ avail := (Finset.mem_filter.mp (Finset.min'_mem cands hc)).1
      have _ : #(avail.erase i) < #avail := Finset.card_erase_lt_of_mem hi
      have hbi : avail.biUnion (fun j => if z j then B j else ∅) =
          (if z i then B i else ∅) ∪
            (avail.erase i).biUnion (fun j => if z j then B j else ∅) := by
        conv_lhs => rw [← Finset.insert_erase hi]
        rw [Finset.biUnion_insert]
      cases hzi : z i
      · simp only [DecisionTree.eval_node, hzi, Bool.cond_false]
        rw [eval_coverTree S B U (avail.erase i) z, hbi, hzi]
        simp
      · simp only [DecisionTree.eval_node, hzi, Bool.cond_true]
        rw [eval_coverTree S B (U ∪ B i) (avail.erase i) z, hbi, hzi]
        simp [Finset.union_assoc]
    · rw [dite_eq_right hc]
      simp only [DecisionTree.eval_leaf, Bool.false_eq, decide_eq_false_iff_not]
      intro hcov
      have hv : v ∈ S \ U := Finset.min'_mem (S \ U) hne
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
      have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
      rcases Finset.mem_union.mp (hcov hvS) with h1 | h2
      · exact hvU h1
      · obtain ⟨i, hi_avail, hvi⟩ := Finset.mem_biUnion.mp h2
        have hvi' : v ∈ B i := by
          split_ifs at hvi
          · exact hvi
          · exact (Finset.notMem_empty v hvi).elim
        exact hc ⟨i, Finset.mem_filter.mpr ⟨hi_avail, hvi'⟩⟩
termination_by #avail

/-- Event `E_t` of [McGuire2026], Section 5 for a proposed sequence of blocks `C : Fin t → Block n`
and query answers `a : Fin t → Bool`: at each step `j`, `S \ U_j` is nonempty and its least element
lies in `C j`. -/
private def PathWitness (S : Finset (Fin n)) :
    ∀ {t : ℕ}, Finset (Fin n) → (Fin t → Bool) → (Fin t → Block n) → Prop
  | 0, _, _, _ => True
  | _ + 1, U, a, C =>
    ∃ h : (S \ U).Nonempty,
      (S \ U).min' h ∈ C 0 ∧
      PathWitness S (if a 0 then U ∪ C 0 else U) (fun k => a k.succ) (fun k => C k.succ)

/-- If `coverTree S B U avail` has depth at least `t`, then some injection `idx : Fin t ↪ Fin m`
into `avail` and answer sequence `a : Fin t → Bool` satisfy `PathWitness`. -/
private theorem exists_pathWitness_of_le_depth (S : Finset (Fin n)) (B : Fin m → Block n) :
    ∀ (t : ℕ) (U : Finset (Fin n)) (avail : Finset (Fin m)),
      t ≤ (coverTree S B U avail).depth →
      ∃ (idx : Fin t ↪ Fin m) (a : Fin t → Bool),
        (∀ k, idx k ∈ avail) ∧ PathWitness S U a (fun k => B (idx k)) := by
  intro t
  induction t with
  | zero =>
    intro U avail _
    exact ⟨⟨Fin.elim0, fun i => i.elim0⟩, Fin.elim0, fun i => i.elim0, trivial⟩
  | succ t ih =>
    intro U avail hdepth
    unfold coverTree at hdepth
    by_cases hSU : S ⊆ U
    · rw [dite_eq_left hSU] at hdepth
      simp at hdepth
    · rw [dite_eq_right hSU] at hdepth
      dsimp only at hdepth
      set hne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr hSU
      set v := (S \ U).min' hne
      set cands := avail.filter fun i => v ∈ B i
      by_cases hc : cands.Nonempty
      · rw [dite_eq_left hc] at hdepth
        set i := cands.min' hc
        have hi_mem : i ∈ cands := Finset.min'_mem cands hc
        have hi : i ∈ avail := (Finset.mem_filter.mp hi_mem).1
        have hvi : v ∈ B i := (Finset.mem_filter.mp hi_mem).2
        rw [DecisionTree.depth_node] at hdepth
        have hmax : t ≤ max (coverTree S B U (avail.erase i)).depth
            (coverTree S B (U ∪ B i) (avail.erase i)).depth := by omega
        let mkIdx (idx' : Fin t ↪ Fin m) (havail' : ∀ k, idx' k ∈ avail.erase i) :
            Fin (t + 1) ↪ Fin m :=
          ⟨Fin.cons i idx', fun x y hxy => by
            cases x using Fin.cases <;> cases y using Fin.cases
            · rfl
            · exfalso
              rename_i y'
              have hmem := havail' y'
              simp only [Fin.cons_zero, Fin.cons_succ] at hxy
              exact (Finset.notMem_erase i avail) (hxy ▸ hmem)
            · exfalso
              rename_i x'
              have hmem := havail' x'
              simp only [Fin.cons_zero, Fin.cons_succ] at hxy
              exact (Finset.notMem_erase i avail) (hxy.symm ▸ hmem)
            · simp only [Fin.cons_succ] at hxy
              exact congrArg Fin.succ (idx'.injective hxy)⟩
        rcases le_max_iff.mp hmax with h0 | h1
        · obtain ⟨idx', a', havail', hpw'⟩ := ih U (avail.erase i) h0
          refine ⟨mkIdx idx' havail', Fin.cons false a', fun k => ?_, ?_⟩
          · exact Fin.cases hi (fun k' => Finset.mem_of_mem_erase (havail' k')) k
          · exact ⟨hne, hvi, hpw'⟩
        · obtain ⟨idx', a', havail', hpw'⟩ := ih (U ∪ B i) (avail.erase i) h1
          refine ⟨mkIdx idx' havail', Fin.cons true a', fun k => ?_, ?_⟩
          · exact Fin.cases hi (fun k' => Finset.mem_of_mem_erase (havail' k')) k
          · exact ⟨hne, hvi, hpw'⟩
      · rw [dite_eq_right hc] at hdepth
        simp at hdepth

/-- Pulling an i.i.d. product distribution back along an injection `e : Fin t ↪ Fin m` yields the
i.i.d. product distribution on `Fin t`. -/
private theorem pi_map_comp_embedding {α : Type*} [Finite α] {t m : ℕ}
    (e : Fin t ↪ Fin m) (μ : PMF α) :
    (Probability.PMF.pi fun _ : Fin m => μ).map (fun B k => B (e k)) =
      Probability.PMF.pi fun _ : Fin t => μ := by
  classical
  have := Fintype.ofFinite α
  ext C
  rw [PMF.map_apply, tsum_fintype, Probability.PMF.pi_apply]
  let S : Finset (Fin m) := Finset.univ.image e
  let eS : Fin t ≃ {j : Fin m // j ∈ S} :=
    Equiv.ofBijective (fun k => ⟨e k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
      ⟨fun _ _ h => e.injective (congrArg Subtype.val h), fun ⟨j, hj⟩ => by
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hj
        exact ⟨k, Subtype.ext hk⟩⟩
  let split : (Fin m → α) ≃ (Fin t → α) × ({j : Fin m // j ∉ S} → α) :=
    { toFun := fun B => (fun k => B (e k), fun j => B j.val)
      invFun := fun p j => if hj : j ∈ S then p.1 (eS.symm ⟨j, hj⟩) else p.2 ⟨j, hj⟩
      left_inv := fun B => by
        funext j
        by_cases hj : j ∈ S
        · simp only [dite_eq_left hj]
          have heq : e (eS.symm ⟨j, hj⟩) = j :=
            congrArg Subtype.val (eS.apply_symm_apply ⟨j, hj⟩)
          rw [heq]
        · simp [hj]
      right_inv := fun p => by
        ext k
        · have hk : e k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          simp only [dite_eq_left hk]
          have : eS.symm ⟨e k, hk⟩ = k := by
            apply eS.injective
            rw [eS.apply_symm_apply]
            rfl
          rw [this]
        · simp [k.property] }
  rw [Fintype.sum_equiv split _ (fun p : (Fin t → α) × ({j : Fin m // j ∉ S} → α) =>
    if C = p.1 then (∏ k : Fin t, μ (p.1 k)) * (∏ j : {j : Fin m // j ∉ S}, μ (p.2 j)) else 0)
    (fun B => by
      simp only [split, Equiv.coe_fn_mk, Probability.PMF.pi_apply]
      split_ifs with h
      · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
        congr 1
        · refine Finset.prod_bij (fun k _ => e k)
            (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
            (fun _ _ _ _ h => e.injective h)
            (fun j hj => by
              obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
              exact ⟨k, Finset.mem_univ k, rfl⟩)
            (fun _ _ => rfl) |>.symm
        · refine Finset.prod_bij (fun j _ => j.val)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl) |>.symm
      · rfl)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single C]
  · simp only [↓reduceIte]
    rw [← Finset.mul_sum]
    have h1 : ∑ B' : {j : Fin m // j ∉ S} → α, ∏ j : {j : Fin m // j ∉ S}, μ (B' j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {j : Fin m // j ∉ S}) (a : α) => μ a)]
      refine Finset.prod_eq_one fun _ _ => ?_
      simpa only [tsum_fintype] using μ.tsum_coe
    rw [h1, mul_one]
  · intro C' _ hne
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hne)
  · intro hC
    exact absurd (Finset.mem_univ C) hC

/-- Probability bound for a fixed proposed path ([McGuire2026], Section 5): under `t` independent
draws from a `p`-smooth distribution `μ`, `Pr[PathWitness S U a C] ≤ p ^ t`. -/
private theorem prob_pathWitness_le (S : Finset (Fin n)) {p : ℝ} (hp : 0 ≤ p)
    {μ : PMF (Block n)} (hsmooth : IsCoordSmooth p μ) :
    ∀ (t : ℕ) (U : Finset (Fin n)) (a : Fin t → Bool),
      ((Probability.PMF.pi fun _ : Fin t => μ).toOuterMeasure
        {C | PathWitness S U a C}).toReal ≤ p ^ t := by
  classical
  intro t
  induction t with
  | zero =>
    intro U a
    rw [pow_zero]
    exact (ENNReal.toReal_mono (by simp) (Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq
      ENNReal.toReal_one
  | succ t ih =>
    intro U a
    by_cases hne : (S \ U).Nonempty
    · set v := (S \ U).min' hne
      rw [Probability.PMF.toOuterMeasure_apply_toReal]
      let e : Block n × (Fin t → Block n) ≃ (Fin (t + 1) → Block n) :=
        Fin.consEquiv fun _ : Fin (t + 1) => Block n
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hfactor (C₀ : Block n) (C' : Fin t → Block n) :
          (Probability.PMF.pi (fun _ : Fin (t + 1) => μ) (e (C₀, C'))).toReal =
            (μ C₀).toReal * (Probability.PMF.pi (fun _ : Fin t => μ) C').toReal := by
        simp only [e, Fin.consEquiv_apply, Probability.PMF.pi_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
      calc ∑ C₀ : Block n, ∑ C' : Fin t → Block n,
              (if e (C₀, C') ∈ {C | PathWitness S U a C} then
                (Probability.PMF.pi (fun _ : Fin (t + 1) => μ) (e (C₀, C'))).toReal else 0)
          = ∑ C₀ : Block n, (μ C₀).toReal *
              if v ∈ C₀ then
                ((Probability.PMF.pi fun _ : Fin t => μ).toOuterMeasure
                  {C' | PathWitness S (if a 0 then U ∪ C₀ else U)
                    (fun k => a k.succ) C'}).toReal
              else 0 := by
            refine Finset.sum_congr rfl fun C₀ _ => ?_
            by_cases hv : v ∈ C₀
            · rw [ite_eq_left hv, Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun C' _ => ?_
              have hiff : e (C₀, C') ∈ {C | PathWitness S U a C} ↔
                  C' ∈ {C' | PathWitness S (if a 0 then U ∪ C₀ else U)
                    (fun k => a k.succ) C'} := by
                simp only [Set.mem_ofPred_eq, PathWitness, e, Fin.consEquiv_apply, Fin.cons_zero,
                  Fin.cons_succ]
                exact ⟨fun ⟨_, _, hpw⟩ => hpw, fun hpw => ⟨hne, hv, hpw⟩⟩
              by_cases hC' : C' ∈ {C' | PathWitness S (if a 0 then U ∪ C₀ else U)
                  (fun k => a k.succ) C'}
              · rw [ite_eq_left (hiff.mpr hC'), ite_eq_left hC', hfactor]
              · rw [ite_eq_right (mt hiff.mp hC'), ite_eq_right hC', mul_zero]
            · rw [ite_eq_right hv, mul_zero]
              refine Finset.sum_eq_zero fun C' _ => ?_
              refine ite_eq_right fun hmem => hv ?_
              rcases hmem with ⟨_, hv', _⟩
              simpa [e, v] using hv'
        _ ≤ ∑ C₀ : Block n, (μ C₀).toReal * (if v ∈ C₀ then p ^ t else 0) := by
            refine Finset.sum_le_sum fun C₀ _ =>
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            by_cases hv : v ∈ C₀
            · rw [ite_eq_left hv, ite_eq_left hv]
              exact ih _ _
            · rw [ite_eq_right hv, ite_eq_right hv]
        _ = (μ.toOuterMeasure {C₀ : Block n | v ∈ C₀}).toReal * p ^ t := by
            rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
            refine Finset.sum_congr rfl fun C₀ _ => ?_
            simp only [Set.mem_ofPred_eq]
            split_ifs <;> ring
        _ ≤ p * p ^ t := mul_le_mul_of_nonneg_right (hsmooth v) (pow_nonneg hp t)
        _ = p ^ (t + 1) := (pow_succ' p t).symm
    · have hempty : {C : Fin (t + 1) → Block n | PathWitness S U a C} = ∅ := by
        ext C
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, _, _⟩
        exact hne h
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact pow_nonneg hp (t + 1)

/-- **Probabilistic decision-tree coverage lemma** ([McGuire2026], Section 5): given a `b⁻¹`-smooth
distribution `μ` on blocks (`b > 0`), `m ≤ b / 4`, and a nonempty family `𝓢` of `s` subsets of
`Fin n`, there exist `m` blocks `B : Fin m → Block n` in `supp(μ)` such that for every `S ∈ 𝓢`,
`z ↦ 1[S ⊆ Y ∪ ⋃_{z j = true} B j]` is computed by an ordinary decision tree of depth at most
`Nat.log 2 s`. -/
private theorem exists_coverTree_depth_le {b : ℝ} (hb : 0 < b) {m : ℕ}
    (hm : (m : ℝ) ≤ b / 4) (Y : Finset (Fin n)) {μ : PMF (Block n)}
    (hsmooth : IsCoordSmooth b⁻¹ μ) (𝓢 : Finset (Finset (Fin n))) :
    ∃ B : Fin m → Block n,
      (∀ j, B j ∈ μ.support) ∧
      ∀ S ∈ 𝓢, (coverTree S B Y Finset.univ).depth ≤ Nat.log 2 #𝓢 := by
  classical
  set t := Nat.log 2 #𝓢 + 1
  set π := Probability.PMF.pi fun _ : Fin m => μ
  have hsingle (S : Finset (Fin n)) :
      (π.toOuterMeasure {B | t ≤ (coverTree S B Y Finset.univ).depth}).toReal ≤
        ((2 : ℝ)⁻¹) ^ t := by
    let I := Finset.univ (α := (Fin t ↪ Fin m) × (Fin t → Bool))
    have hcov : ∀ B ∈ {B | t ≤ (coverTree S B Y Finset.univ).depth},
        ∃ p ∈ I, B ∈ {B | PathWitness S Y p.2 (fun k => B (p.1 k))} := by
      intro B hB
      obtain ⟨idx, a, -, hpw⟩ := exists_pathWitness_of_le_depth S B t Y Finset.univ hB
      exact ⟨(idx, a), Finset.mem_univ _, hpw⟩
    have hbound : ∀ p ∈ I,
        (π.toOuterMeasure {B | PathWitness S Y p.2 (fun k => B (p.1 k))}).toReal ≤ (b⁻¹) ^ t := by
      intro p _
      have hev : {B : Fin m → Block n | PathWitness S Y p.2 (fun k => B (p.1 k))} =
          (fun B k => B (p.1 k)) ⁻¹' {C | PathWitness S Y p.2 C} := rfl
      rw [hev, ← _root_.PMF.toOuterMeasure_map_apply, pi_map_comp_embedding p.1 μ]
      exact prob_pathWitness_le S (inv_nonneg.mpr hb.le) hsmooth t Y p.2
    have hcard : (#I : ℝ) ≤ (2 * (m : ℝ)) ^ t := by
      have hle_emb : Fintype.card (Fin t ↪ Fin m) ≤ m ^ t := by
        simpa [Fintype.card_fun, Fintype.card_fin] using
          Fintype.card_le_of_injective (fun e : Fin t ↪ Fin m => (e : Fin t → Fin m))
            DFunLike.coe_injective
      have hcard_nat : #I ≤ (2 * m) ^ t := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, mul_pow, mul_comm (2 ^ t)]
        exact Nat.mul_le_mul_right _ hle_emb
      exact_mod_cast hcard_nat
    calc (π.toOuterMeasure {B | t ≤ (coverTree S B Y Finset.univ).depth}).toReal
        ≤ (#I : ℝ) * (b⁻¹) ^ t :=
          Probability.PMF.toOuterMeasure_toReal_le_card_mul π I _ hcov hbound
      _ ≤ (2 * (m : ℝ)) ^ t * (b⁻¹) ^ t :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg (inv_nonneg.mpr hb.le) t)
      _ = (2 * (m : ℝ) * b⁻¹) ^ t := (mul_pow _ _ t).symm
      _ ≤ ((2 : ℝ)⁻¹) ^ t := by
          refine pow_le_pow_left₀ (by positivity) ?_ t
          rw [mul_inv_le_iff₀ hb]
          linarith
  have hbad : (π.toOuterMeasure {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}).toReal <
      1 := by
    have hle := Probability.PMF.toOuterMeasure_toReal_le_card_mul π 𝓢
      (E := {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth})
      (fun S => {B | t ≤ (coverTree S B Y Finset.univ).depth})
      (fun B hB => hB) (fun S _ => hsingle S)
    have hlt : (#𝓢 : ℝ) < (2 : ℝ) ^ t := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) #𝓢
    have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    calc (π.toOuterMeasure {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}).toReal
        ≤ (#𝓢 : ℝ) * ((2 : ℝ)⁻¹) ^ t := hle
      _ = (#𝓢 : ℝ) / (2 : ℝ) ^ t := by rw [inv_pow, div_eq_mul_inv]
      _ < 1 := (div_lt_one hpos).mpr hlt
  have hgood_pos :
      0 < (π.toOuterMeasure {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}ᶜ).toReal := by
    have hadd := Probability.PMF.toOuterMeasure_toReal_add_compl π
      {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}
    linarith
  obtain ⟨B, hBgood, hBsupp⟩ := (Probability.PMF.toOuterMeasure_toReal_pos_iff π _).mp hgood_pos
  have hBsupp' : ∀ j, B j ∈ μ.support := (Probability.PMF.mem_support_pi_iff _ B).mp hBsupp
  refine ⟨B, hBsupp', fun S hS => ?_⟩
  have hlt : (coverTree S B Y Finset.univ).depth < t := by
    by_contra hge
    exact hBgood ⟨S, hS, not_lt.mp hge⟩
  omega

end GreedyCoverTree

section MainBounds

variable {n : ℕ}

/-- **General `ε`-approximate sparsity bound on fractional monotone block sensitivity**
([McGuire2026], Section 5, Theorems 3 and 4): for any `0 ≤ ε < 1 / 2` and any Boolean function
`f : BooleanFunction n`,
`(1 - 2ε) · FMBS(f) ≤ 8 ⌊log₂ spar̃_ε(f)⌋² + 4(1 - 2ε)`. -/
theorem one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity
    {ε : ℝ≥0} (hε : 2 * (ε : ℝ) < 1) (f : BooleanFunction n) :
    (1 - 2 * (ε : ℝ)) * fractionalMonotoneBlockSensitivity f ≤
      8 * (Nat.log 2 (approxSparsity ε f) : ℝ) ^ 2 + 4 * (1 - 2 * (ε : ℝ)) := by
  have h12ε : 0 < 1 - 2 * (ε : ℝ) := by linarith
  by_cases hconst : ∀ x y : BitString n, f x = f y
  · rw [(fractionalMonotoneBlockSensitivity_eq_zero_iff f).mpr hconst, mul_zero]
    positivity
  · push Not at hconst
    set b := fractionalMonotoneBlockSensitivity f
    have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hconst
    have hbpos : 0 < b := by linarith
    set m := Nat.floor (b / 4)
    have hmb : (m : ℝ) ≤ b / 4 := Nat.floor_le (by positivity)
    have hbm : b < 4 * ((m : ℝ) + 1) := by
      have hlt : b / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one (b / 4)
      linarith
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hb4 : b < 4 := by simpa [hm0] using hbm
      have : (1 - 2 * (ε : ℝ)) * b < 4 * (1 - 2 * (ε : ℝ)) := by nlinarith
      nlinarith [sq_nonneg (Nat.log 2 (approxSparsity ε f) : ℝ)]
    · obtain ⟨Y, hYeq⟩ := exists_at_eq_fractionalMonotoneBlockSensitivity f
      have hYpos : 0 < fractionalMonotoneBlockSensitivityAt f Y := by rw [hYeq]; exact hbpos
      obtain ⟨μ, hμsupp, hμsmooth⟩ := exists_isCoordSmooth_of_pos hYpos
      rw [hYeq] at hμsmooth
      obtain ⟨g', hsg', happrox⟩ := exists_approxSparsity ε f
      obtain ⟨B, hBsupp, hBdepth⟩ := exists_coverTree_depth_le hbpos hmb (supportEquiv Y)
        hμsmooth (nonemptyMonomialSupport g')
      have hBsens (j : Fin m) : IsMonotoneSensitiveBlock f Y (B j) := hμsupp (B j) (hBsupp j)
      let Xset (z : BitString m) : Finset (Fin n) :=
        supportEquiv Y ∪ Finset.univ.biUnion fun j : Fin m => if z j then B j else ∅
      let X (z : BitString m) : BitString n := fun i => decide (i ∈ Xset z)
      let g : BooleanFunction m := fun z => f (X z)
      let gApprox : BitString m → ℝ := fun z => g' (X z)
      have hX0 : X (fun _ => false) = Y := by
        have : Xset (fun _ => false) = supportEquiv Y := by simp [Xset]
        funext i
        rw [show X (fun _ => false) i = decide (i ∈ Xset (fun _ => false)) from rfl, this]
        exact congrFun (supportEquiv.left_inv Y) i
      have hXunit (j : Fin m) :
          X (Function.update (fun _ => false) j true) = flipBlock (B j) Y := by
        have hset : Xset (Function.update (fun _ => false) j true) = supportEquiv Y ∪ B j := by
          simp only [Xset]
          congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk⟩
            by_cases hkj : k = j
            · subst hkj; simpa using hk
            · simp [hkj] at hk
          · intro hi
            exact ⟨j, by simp [hi]⟩
        funext i
        rw [show X (Function.update (fun _ => false) j true) i =
          decide (i ∈ Xset (Function.update (fun _ => false) j true)) from rfl, hset,
          flipBlock_eq_or_of_forall_false (hBsens j).1]
        by_cases hYi : Y i = true <;> by_cases hBi : i ∈ B j <;> simp [hYi, hBi]
      have hsens_m : m ≤ blockSensitivity g := by
        have hsensAt : m ≤ sensitivityAt g (fun _ => false) := by
          have hall : ∀ j ∈ (Finset.univ : Finset (Fin m)),
              IsSensitiveCoord g (fun _ => false) j := fun j _ => by
            rw [IsSensitiveCoord, Bool.not_false]
            change f (X (Function.update (fun _ => false) j true)) ≠ f (X (fun _ => false))
            rw [hXunit j, hX0]
            exact (hBsens j).2
          simpa using card_le_sensitivityAt hall
        exact hsensAt.trans ((sensitivityAt_le_sensitivity g _).trans
          (sensitivity_le_blockSensitivity g))
      have hdeg : gApprox ∈ lowDegree ℝ (Fin m) (Nat.log 2 (approxSparsity ε f)) := by
        have hexp : gApprox = (fun _ => g' (fun _ => false)) +
            ∑ S ∈ nonemptyMonomialSupport g',
              monomialCoeff g' S •
                fun z => bitVal ℝ ((coverTree S B (supportEquiv Y) Finset.univ).eval z) := by
          funext z
          simp only [gApprox, X, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [apply_indicator_eq_const_add_sum_induced g' (Xset z)]
          congr 1
          have hsum_eq :
              ∑ S ∈ inducedFamily (nonemptyMonomialSupport g') (Xset z), monomialCoeff g' S =
              ∑ S ∈ nonemptyMonomialSupport g',
                monomialCoeff g' S *
                  bitVal ℝ (decide (S ⊆ Xset z)) := by
            rw [inducedFamily, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hS : S ⊆ Xset z <;> simp [hS]
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [eval_coverTree S B (supportEquiv Y) Finset.univ z]
        rw [hexp]
        refine Submodule.add_mem _ (const_mem_lowDegree _ _) (Submodule.sum_mem _ fun S hS => ?_)
        refine Submodule.smul_mem _ _ (lowDegree_mono ?_ (DecisionTree.comp_eval_mem_lowDegree _ _))
        have hle := hBdepth S hS
        rwa [show #(nonemptyMonomialSupport g') = approxSparsity ε f from hsg'] at hle
      have hns := one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree (f := g) hdeg
        (fun z => happrox (X z))
      have hm_le : (m : ℝ) ≤ (blockSensitivity g : ℝ) := by exact_mod_cast hsens_m
      have h1 : (1 - 2 * (ε : ℝ)) * (m : ℝ) ≤ 2 * (Nat.log 2 (approxSparsity ε f) : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left hm_le h12ε.le).trans hns
      nlinarith

/-- **McGuire Theorem 3** ([McGuire2026], Theorem 3, answering [ByramjiJhaKayalMittal2025,
Open Question 4]): for every Boolean function `f : BooleanFunction n`,
`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_log_sq_sparsity (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ 8 * (Nat.log 2 (sparsity f) : ℝ) ^ 2 + 4 := by
  have h := one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity
    (ε := 0) (by norm_num) f
  simpa [approxSparsity_zero] using h

/-- Corollary of [McGuire2026], Theorem 3 for monotone block sensitivity:
`MBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4` (recovering the `O(log² spar(f))` bound of
[KnopLovettMcGuireYuan2021b]). -/
theorem monotoneBlockSensitivity_le_log_sq_sparsity (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤ 8 * (Nat.log 2 (sparsity f) : ℝ) ^ 2 + 4 :=
  (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f).trans
    (fractionalMonotoneBlockSensitivity_le_log_sq_sparsity f)

/-- **McGuire Theorem 4** ([McGuire2026], Theorem 4): for every Boolean function
`f : BooleanFunction n`,
`FMBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_log_sq_approxSparsity (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤
      24 * (Nat.log 2 (approxSparsity (1 / 3) f) : ℝ) ^ 2 + 4 := by
  have h := one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity
    (ε := (1 / 3 : ℝ≥0)) (by norm_num) f
  norm_num at h
  linarith

/-- Corollary of [McGuire2026], Theorem 4 for monotone block sensitivity:
`MBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4` (recovering the `O(log² spar̃_{1/3}(f))` bound of
[ChattopadhyayDahiyaLovett2026]). -/
theorem monotoneBlockSensitivity_le_log_sq_approxSparsity (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤
      24 * (Nat.log 2 (approxSparsity (1 / 3) f) : ℝ) ^ 2 + 4 :=
  (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f).trans
    (fractionalMonotoneBlockSensitivity_le_log_sq_approxSparsity f)

/-! ### Lower bounds for the exponents ([McGuire2026], Section 2.2) -/

/-- **Kushilevitz lower bound on `FMBS` versus sparsity** ([McGuire2026], Section 2.2;
[NisanWigderson1995]; [ByramjiJhaKayalMittal2025]): the `t`-fold iterated Kushilevitz function
satisfies `(log₂(spar(kushilevitzIter t)) / 6) ^ (log₃ 6) ≤ FMBS(kushilevitzIter t)`. -/
theorem kushilevitzIter_log_sparsity_rpow_le_fmbs (t : ℕ) :
    (Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6) ^ Real.logb 3 6 ≤
      fractionalMonotoneBlockSensitivity (kushilevitzIter t) := by
  rw [fractionalMonotoneBlockSensitivity_kushilevitzIter]
  have h3pow : ((3 : ℝ) ^ t) ^ Real.logb 3 6 = ((6 ^ t : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by norm_num),
      mul_comm (t : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast, Nat.cast_pow,
      Nat.cast_ofNat]
  have hspar : sparsity (kushilevitzIter t) ≤ 2 ^ (6 * 3 ^ t) := by
    calc sparsity (kushilevitzIter t)
        ≤ 42 ^ (3 ^ t) := sparsity_kushilevitzIter_le t
      _ ≤ (2 ^ 6) ^ (3 ^ t) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (6 * 3 ^ t) := (pow_mul 2 6 (3 ^ t)).symm
  have hlog : Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6 ≤ (3 : ℝ) ^ t := by
    rcases Nat.eq_zero_or_pos (sparsity (kushilevitzIter t)) with h0 | hpos
    · simp only [h0, Nat.cast_zero, Real.logb_zero, zero_div]
      positivity
    · have hle : Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) ≤ (6 * 3 ^ t : ℕ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity),
          Real.rpow_natCast]
        exact_mod_cast hspar
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hle
      linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6 := by
    rcases Nat.eq_zero_or_pos (sparsity (kushilevitzIter t)) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ sparsity (kushilevitzIter t) := by exact_mod_cast hpos
      exact div_nonneg (Real.logb_nonneg (by norm_num) h1) (by norm_num)
  have hexp_nonneg : 0 ≤ Real.logb 3 6 := Real.logb_nonneg (by norm_num) (by norm_num)
  calc (Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6) ^ Real.logb 3 6
      ≤ ((3 : ℝ) ^ t) ^ Real.logb 3 6 := Real.rpow_le_rpow hlog_nonneg hlog hexp_nonneg
    _ = ((6 ^ t : ℕ) : ℝ) := h3pow

/-- **Sharpness of Theorem 4 on `OR_n`** ([McGuire2026], Section 2.2): `OR_n = threshold n 1` has
`FMBS(OR_n) = n` (`fractionalMonotoneBlockSensitivity_threshold_one_right`) while
`log₂(spar̃_{1/3}(OR_n)) ≤ (⌊√(2n)⌋ + 1) · log₂(n + 1)`. -/
theorem logb_approxSparsity_threshold_one_right_le (n : ℕ) :
    Real.logb 2 (approxSparsity (1 / 3) (threshold n 1) : ℝ) ≤
      (Nat.sqrt (2 * n) + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ) := by
  rcases Nat.eq_zero_or_pos (approxSparsity (1 / 3) (threshold n 1)) with h0 | hpos
  · simp only [h0, Nat.cast_zero, Real.logb_zero]
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by linarith))
  · have hbound : ((approxSparsity (1 / 3) (threshold n 1) : ℕ) : ℝ) ≤
        ((n + 1 : ℝ)) ^ (Nat.sqrt (2 * n) + 1) := by
      exact_mod_cast approxSparsity_threshold_one_right_le n
    calc Real.logb 2 (approxSparsity (1 / 3) (threshold n 1) : ℝ)
        ≤ Real.logb 2 (((n + 1 : ℝ)) ^ (Nat.sqrt (2 * n) + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hbound
      _ = (Nat.sqrt (2 * n) + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ) := by
          rw [Real.logb_pow, Nat.cast_add, Nat.cast_one]

end MainBounds

end Cslib.QueryComplexity
