/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FarIndistinguishable
public import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PPT

/-!
# Concrete statistical indistinguishability, two-stage bounds, and sharp separations

This module provides original library infrastructure complementing
`CslibFrontier.Crypto.Game.StatisticalIndistinguishability` and
`CslibFrontier.Crypto.Computational.StatisticalIndistinguishability` with finite-resource
`Game.IndistinguishableWithin` and `Game.SuccWithin` transfers, two-stage hybrid composition,
concrete-to-asymptotic recovery bridges, and sharp computable, variational, and PRG separations
(contextualized by [BonehShoup2023], Section 3.11, and [Goldreich2007DraftR4], Section 8.2.3).

## Main definitions

* `Cslib.Crypto.likelihoodTest`: variational unbounded Boolean test witnessing `CloseTo` tightness.
* `Cslib.Crypto.headTrueDist`: computable PPT distinguisher inspecting `word.headD false`.
* `Cslib.Crypto.constRepEnsemble`: constant `(n + 1)`-bit repetition ensemble `List.replicate`.
* `Cslib.Crypto.fixedPrefixEnsemble`: `k`-bit fixed zero prefix padded with `n` uniform bits.
* `Cslib.Crypto.fixedPrefixDist`: computable distinguisher testing whether `w.take k` is all false.

## Main results

* `Cslib.Crypto.advantage_distinguishingGame_le_of_closeTo`,
  `Cslib.Crypto.indistinguishableWithin_bind_of_closeTo`,
  `Cslib.Crypto.indistinguishableWithin_of_closeTo`,
  `Cslib.Crypto.indistinguishableWithin_bind_of_dist_le`,
  `Cslib.Crypto.succWithin_bind_of_closeTo`,
  `Cslib.Crypto.indistinguishableWithin_bind_twoStage_of_closeTo`: resource-polymorphic
  `{Resource} {Within}` transfers and two-stage composition from `CloseTo` and `dist`.
* `Cslib.Crypto.StatisticallyIndistinguishable.indistinguishableWithin`,
  `Cslib.Crypto.statisticallyIndistinguishable_of_indistinguishableWithin`,
  `Cslib.Crypto.computationallyIndistinguishable_of_closeTo`: concrete-to-asymptotic bridges.
* `Cslib.Crypto.closeTo_iff_advantage_likelihoodTest_le`,
  `Cslib.Crypto.advantage_headTrueDist_constRep_eq_one`,
  `Cslib.Crypto.not_computationallyIndistinguishable_constRep`,
  `Cslib.Crypto.closeTo_fixedPrefixEnsemble_uniformList`,
  `Cslib.Crypto.advantage_fixedPrefixDist_eq`,
  `Cslib.Crypto.one_half_le_of_closeTo_prg_uniform`,
  `Cslib.Crypto.one_half_le_advantage_prg_generatorImageDist`: sharp variational, computable,
  and PRG separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 3.11 (Theorem 3.10, p. 83; Theorem 3.11, p. 84; Definition 3.6 and Corollary 3.12,
  p. 85).
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft
  r4][Goldreich2007DraftR4], Section 8.2.3 and Exercise 8.7 (pp. 324–325, 371).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

section ConcreteBounds

/-! ### Resource-polymorphic concrete bounds from `CloseTo` and `dist` -/

/-- Any distinguisher has `distinguishingGame` advantage at most `ε` between `ε`-close word
distributions. -/
theorem advantage_distinguishingGame_le_of_closeTo {μ ν : PMF (List Bool)} {ε : ℝ≥0}
    (h : CloseTo μ ν ε) (adversary : List Bool → ProbComp Bool) :
    Game.advantage (distinguishingGame μ adversary) (distinguishingGame ν adversary) ≤ ε :=
  Game.advantage_bind_le_of_closeTo h fun word => ProbComp.eval (adversary word)

/-- `CloseTo` ensembles yield `Game.IndistinguishableWithin` for arbitrary test families,
adversary types, resource budgets, and admissibility predicates. -/
theorem indistinguishableWithin_bind_of_closeTo {α : ℕ → Type} {Adversary Resource : Type*}
    {X Y : ∀ n, PMF (α n)} (Within : ℕ → Resource → Adversary → Prop)
    (evalTest : Adversary → ∀ n, α n → Game) {ε : ℕ → ℝ≥0}
    (h : ∀ n, CloseTo (X n) (Y n) (ε n)) :
    Game.IndistinguishableWithin (fun adv n => (X n).bind (evalTest adv n))
      (fun adv n => (Y n).bind (evalTest adv n)) Within (fun n _ => ε n) :=
  fun n _ adv _ => Game.advantage_bind_le_of_closeTo (h n) (evalTest adv n)

/-- Word ensembles within `CloseTo (X n) (Y n) (ε n)` are concretely indistinguishable on
`distinguishingGame` for every resource predicate `Within`. -/
theorem indistinguishableWithin_of_closeTo {Resource : Type*} {X Y : ℕ → PMF (List Bool)}
    (Within : ℕ → Resource → Distinguisher → Prop) {ε : ℕ → ℝ≥0}
    (h : ∀ n, CloseTo (X n) (Y n) (ε n)) :
    Game.IndistinguishableWithin (fun D n => distinguishingGame (X n) (D n))
      (fun D n => distinguishingGame (Y n) (D n)) Within (fun n _ => ε n) :=
  fun n _ D _ => advantage_distinguishingGame_le_of_closeTo (h n) (D n)

/-- Finite-type concrete indistinguishability from a bound on `dist (X n) (Y n)`. -/
theorem indistinguishableWithin_bind_of_dist_le {α : ℕ → Type} [∀ n, Fintype (α n)]
    {Adversary Resource : Type*} {X Y : ∀ n, PMF (α n)}
    (Within : ℕ → Resource → Adversary → Prop)
    (evalTest : Adversary → ∀ n, α n → Game) {ε : ℕ → ℝ≥0}
    (h : ∀ n, dist (X n) (Y n) ≤ ε n) :
    Game.IndistinguishableWithin (fun adv n => (X n).bind (evalTest adv n))
      (fun adv n => (Y n).bind (evalTest adv n)) Within (fun n _ => ε n) :=
  indistinguishableWithin_bind_of_closeTo Within evalTest fun n => closeTo_of_dist_le (h n)

/-- One-sided concrete `Game.SuccWithin` transfer across `CloseTo` distributions. -/
theorem succWithin_bind_of_closeTo {α : ℕ → Type} {Adversary Resource : Type*}
    {X Y : ∀ n, PMF (α n)} {Within : ℕ → Resource → Adversary → Prop}
    {evalTest : Adversary → ∀ n, α n → Game} {ε : ℕ → ℝ≥0} {δ : ℕ → Resource → ℝ≥0}
    (hclose : ∀ n, CloseTo (X n) (Y n) (ε n))
    (hY : Game.SuccWithin (fun adv n => (Y n).bind (evalTest adv n)) Within δ) :
    Game.SuccWithin (fun adv n => (X n).bind (evalTest adv n)) Within
      (fun n r => δ n r + ε n) := by
  intro n r adv hw
  have hadv := Game.advantage_bind_le_of_closeTo (hclose n) (evalTest adv n)
  have hdiff : Game.succProbability ((X n).bind (evalTest adv n)) ≤
      Game.succProbability ((Y n).bind (evalTest adv n)) +
        Game.advantage ((X n).bind (evalTest adv n)) ((Y n).bind (evalTest adv n)) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_advantage]
    exact sub_le_iff_le_add'.mp (le_abs_self _)
  exact hdiff.trans (add_le_add (hY n r adv hw) hadv)

/-- Two-stage statistical composition: if `X n` and `Y n` are `ε₁ n`-close and continuations
`K₁ n a`, `K₂ n a` are `ε₂ n`-close on `(Y n).support`, then their binds are concretely
indistinguishable within `ε₁ n + ε₂ n`. -/
theorem indistinguishableWithin_bind_twoStage_of_closeTo {α β : ℕ → Type}
    {Adversary Resource : Type*} {X Y : ∀ n, PMF (α n)} {K₁ K₂ : ∀ n, α n → PMF (β n)}
    (Within : ℕ → Resource → Adversary → Prop)
    (evalTest : Adversary → ∀ n, β n → Game) {ε₁ ε₂ : ℕ → ℝ≥0}
    (h₁ : ∀ n, CloseTo (X n) (Y n) (ε₁ n))
    (h₂ : ∀ n a, a ∈ (Y n).support → CloseTo (K₁ n a) (K₂ n a) (ε₂ n)) :
    Game.IndistinguishableWithin (fun adv n => ((X n).bind (K₁ n)).bind (evalTest adv n))
      (fun adv n => ((Y n).bind (K₂ n)).bind (evalTest adv n)) Within
      (fun n _ => ε₁ n + ε₂ n) :=
  indistinguishableWithin_bind_of_closeTo Within evalTest fun n => by
    simpa only [ENNReal.coe_add] using (h₁ n).bind (h₂ n)

end ConcreteBounds

section AsymptoticBridges

/-! ### Bridges to `StatisticallyIndistinguishable` and `ComputationallyIndistinguishable` -/

/-- Any `StatisticallyIndistinguishable` pair enjoys uniform negligible `CloseTo` bounds across
every concrete `{Adversary Resource Within evalTest}` experiment. -/
theorem StatisticallyIndistinguishable.indistinguishableWithin {α : ℕ → Type}
    {X Y : ∀ n, PMF (α n)} (h : StatisticallyIndistinguishable X Y) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
        (evalTest : Adversary → ∀ n, α n → Game),
        Game.IndistinguishableWithin (fun adv n => (X n).bind (evalTest adv n))
          (fun adv n => (Y n).bind (evalTest adv n)) Within (fun n _ => ε n) := by
  obtain ⟨ε, hε, hclose⟩ := h
  exact ⟨ε, hε, fun Within evalTest =>
    indistinguishableWithin_bind_of_closeTo Within evalTest hclose⟩

/-- Concrete indistinguishability along a resource schedule `r : ℕ → Resource` that admits every
test family `∀ n, α n → Game`, with negligible error `n ↦ ε n (r n)`, recovers asymptotic
`StatisticallyIndistinguishable`. -/
theorem statisticallyIndistinguishable_of_indistinguishableWithin {α : ℕ → Type}
    {Resource : Type*} {X Y : ∀ n, PMF (α n)}
    {Within : ℕ → Resource → (∀ n, α n → Game) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : ℕ → Resource) (hw : ∀ n test, Within n (r n) test)
    (h : Game.IndistinguishableWithin (fun (test : ∀ n, α n → Game) n => (X n).bind (test n))
      (fun test n => (Y n).bind (test n)) Within ε)
    (hneg : Negligible fun n => ε n (r n)) :
    StatisticallyIndistinguishable X Y :=
  statisticallyIndistinguishable_iff_indistinguishable.mpr fun test _ =>
    negligible_of_le hneg fun n => h n (r n) test (hw n test)

/-- Pointwise `CloseTo` with a negligible bound directly yields `ComputationallyIndistinguishable`
on word ensembles. -/
theorem computationallyIndistinguishable_of_closeTo {X Y : ℕ → PMF (List Bool)}
    {ε : ℕ → ℝ≥0} (hneg : Negligible ε) (h : ∀ n, CloseTo (X n) (Y n) (ε n)) :
    ComputationallyIndistinguishable X Y :=
  StatisticallyIndistinguishable.computationallyIndistinguishable ⟨ε, hneg, h⟩

end AsymptoticBridges

section Separations

/-! ### Sharp statistical, computable, and PRG separations -/

/-- Variational likelihood test witnessing `CloseTo` tightness on arbitrary ensembles. -/
@[expose] noncomputable def likelihoodTest {α : ℕ → Type} (X Y : ∀ n, PMF (α n)) (n : ℕ)
    (a : α n) : Game :=
  PMF.pure (decide (Y n a < X n a))

/-- Variational characterization on `likelihoodTest`: `CloseTo (X n₀) (Y n₀) δ` holds if and
only if `likelihoodTest X Y n₀` has distinguishing advantage at most `δ`. -/
theorem closeTo_iff_advantage_likelihoodTest_le {α : ℕ → Type} {X Y : ∀ n, PMF (α n)}
    (n₀ : ℕ) (δ : ℝ≥0) :
    CloseTo (X n₀) (Y n₀) δ ↔
      Game.advantage ((X n₀).bind (likelihoodTest X Y n₀))
        ((Y n₀).bind (likelihoodTest X Y n₀)) ≤ δ :=
  ⟨fun h => Game.advantage_bind_le_of_closeTo h _, fun h =>
    (Game.closeTo_advantage_map_decide_lt (X n₀) (Y n₀)).mono (ENNReal.coe_le_coe.mpr h)⟩

/-- Computable distinguisher checking the head bit of a word (defaulting to `false` on `[]`). -/
@[expose] def headTrueDist : Distinguisher :=
  fun _ word => pure (word.headD false)

/-- Constant `(n + 1)`-bit repetition ensemble supported at `List.replicate (n + 1) b`. -/
@[expose] noncomputable def constRepEnsemble (b : Bool) (n : ℕ) : PMF (List Bool) :=
  PMF.pure (List.replicate (n + 1) b)

/-- `headTrueDist` achieves exact distinguishing advantage `1` between `constRepEnsemble true n`
and `constRepEnsemble false n` at every `n`. -/
theorem advantage_headTrueDist_constRep_eq_one (n : ℕ) :
    Game.advantage (distinguishingGame (constRepEnsemble true n) (headTrueDist n))
      (distinguishingGame (constRepEnsemble false n) (headTrueDist n)) = 1 := by
  simp only [constRepEnsemble, headTrueDist, distinguishingGame_eq_bind, List.replicate_succ,
    List.headD_cons, pmf_norm]
  exact Game.advantage_pure_of_ne (by decide)

/-- `headTrueDist` is a uniform strict PPT distinguisher (`IsPPT encBool`). -/
@[program_certificate]
theorem isPPT_headTrueDist : IsPPT encBool headTrueDist := by
  unfold headTrueDist
  ppt

/-- `constRepEnsemble true` and `constRepEnsemble false` are not computationally
indistinguishable, as witnessed by `headTrueDist`. -/
theorem not_computationallyIndistinguishable_constRep :
    ¬ ComputationallyIndistinguishable (constRepEnsemble true) (constRepEnsemble false) := by
  intro h
  exact not_negligible_const one_ne_zero <|
    negligible_of_le (h headTrueDist isPPT_headTrueDist) fun n =>
      (advantage_headTrueDist_constRep_eq_one n).ge

/-- Ensemble fixing a `k`-bit all-false prefix followed by `n` independent uniform bits. -/
@[expose] noncomputable def fixedPrefixEnsemble (k n : ℕ) : PMF (List Bool) :=
  (BitString.uniformList n).map (List.replicate k false ++ ·)

/-- Computable distinguisher checking whether the first `k` bits are all `false`. -/
@[expose] def fixedPrefixDist (k : ℕ) : Distinguisher :=
  fun _ word => pure (decide (word.take k = List.replicate k false))

private theorem uniformList_replicate_false_apply (k : ℕ) :
    BitString.uniformList k (List.replicate k false) = (1 : ℝ≥0∞) / 2 ^ k := by
  rw [BitString.uniformList]
  have hinj : Function.Injective (List.ofFn : (Fin k → Bool) → List Bool) := List.ofFn_injective
  have heq : List.ofFn (fun _ : Fin k => false) = List.replicate k false := by
    apply List.ext_getElem <;> simp
  rw [← heq, PMF.map_apply, tsum_eq_single (fun _ : Fin k => false)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_fin, one_div]
  · intro x hx
    exact ite_eq_right fun h => hx (hinj h).symm

/-- Exact `CloseTo` distance `1 - (2 : ℝ≥0)⁻¹ ^ k` between `fixedPrefixEnsemble k n` and the
full uniform distribution `BitString.uniformList (k + n)`. -/
theorem closeTo_fixedPrefixEnsemble_uniformList (k n : ℕ) :
    CloseTo (fixedPrefixEnsemble k n) (BitString.uniformList (k + n))
      ((1 - (2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
  have hpt : (1 : ℝ≥0∞) / 2 ^ k ≤
      (BitString.uniformList k).toOuterMeasure {List.replicate k false} := by
    rw [PMF.toOuterMeasure_apply_singleton, uniformList_replicate_false_apply]
  have hcompl : (BitString.uniformList k).toOuterMeasure {List.replicate k false}ᶜ ≤
      ((1 - (2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
    refine (Probability.PMF.toOuterMeasure_compl_le_one_sub (BitString.uniformList k)
      {List.replicate k false} hpt).trans_eq ?_
    simp [one_div, ENNReal.coe_sub, ENNReal.inv_pow]
  have hpure : CloseTo (BitString.uniformList k) (PMF.pure (List.replicate k false))
      ((1 - (2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := closeTo_pure_iff.mpr hcompl
  have hbind := hpure.symm.bind_left fun left => (BitString.uniformList n).map (left ++ ·)
  simpa only [fixedPrefixEnsemble, PMF.pure_bind, ← BitString.uniformList_add] using hbind

/-- `fixedPrefixDist k` achieves exact distinguishing advantage `1 - (2 : ℝ≥0)⁻¹ ^ k` between
`fixedPrefixEnsemble k n` and `BitString.uniformList (k + n)` for every `k` and `n`. -/
theorem advantage_fixedPrefixDist_eq (k n : ℕ) :
    Game.advantage (distinguishingGame (fixedPrefixEnsemble k n) (fixedPrefixDist k n))
      (distinguishingGame (BitString.uniformList (k + n)) (fixedPrefixDist k n)) =
      1 - (2 : ℝ≥0)⁻¹ ^ k := by
  have hreal :
      distinguishingGame (fixedPrefixEnsemble k n) (fixedPrefixDist k n) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, fixedPrefixEnsemble, fixedPrefixDist, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
    simp
  have hideal : Game.succProbability
      (distinguishingGame (BitString.uniformList (k + n)) (fixedPrefixDist k n)) =
      (2 : ℝ≥0)⁻¹ ^ k := by
    have hmap : distinguishingGame (BitString.uniformList (k + n)) (fixedPrefixDist k n) =
        (BitString.uniformList k).map fun left => decide (left = List.replicate k false) := by
      rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
      simp only [fixedPrefixDist, ProbComp.eval_pure]
      change ((BitString.uniformList (k + n)).map fun word =>
          decide (word.take k = List.replicate k false)) = _
      rw [← BitString.uniformList_take (Nat.le_add_right k n), PMF.map_comp, Function.comp_def]
    have htrue : (distinguishingGame (BitString.uniformList (k + n)) (fixedPrefixDist k n)) true =
        (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
      rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      have hpre : (fun left => decide (left = List.replicate k false)) ⁻¹' {true} =
          {List.replicate k false} := by
        ext x; simp
      rw [hpre, PMF.toOuterMeasure_apply_singleton, uniformList_replicate_false_apply, one_div]
      simp [ENNReal.inv_pow]
    exact Game.succProbability_eq_iff_apply_true_eq.mpr htrue
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

private theorem one_half_le_one_sub_two_pow_div_stretch {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (h : PseudorandomGenerator generator length) (n : ℕ) :
    (1 / 2 : ℝ≥0) ≤ 1 - (2 : ℝ≥0) ^ n / (2 : ℝ≥0) ^ length n := by
  have hpow : (2 : ℝ≥0) ^ (n + 1) ≤ (2 : ℝ≥0) ^ length n :=
    pow_le_pow_right₀ (by norm_num) (h.stretch n)
  rw [pow_succ] at hpow
  have hdiv : (2 : ℝ≥0) ^ n / (2 : ℝ≥0) ^ length n ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos (by norm_num) _), one_div]
    calc (2 : ℝ≥0) ^ n = 2⁻¹ * ((2 : ℝ≥0) ^ n * 2) := by
          rw [mul_comm, mul_assoc, mul_inv_cancel₀ two_ne_zero, mul_one]
      _ ≤ 2⁻¹ * (2 : ℝ≥0) ^ length n := mul_le_mul_of_nonneg_left hpow zero_le
  calc (1 / 2 : ℝ≥0) = 1 - 1 / 2 := eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))
    _ ≤ 1 - (2 : ℝ≥0) ^ n / (2 : ℝ≥0) ^ length n := tsub_le_tsub_left hdiv 1

/-- Any stretching `PseudorandomGenerator` stays at statistical distance at least `1 / 2` from
uniform at every seed length `n`. -/
theorem one_half_le_of_closeTo_prg_uniform {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (h : PseudorandomGenerator generator length) (n : ℕ) {ε : ℝ≥0∞}
    (hclose : CloseTo (generatorEnsemble generator n) (BitString.uniformList (length n)) ε) :
    1 / 2 ≤ ε := by
  have hhalf : (1 : ℝ≥0∞) / 2 ≤ 1 - 2 ^ n / 2 ^ length n := by
    simpa only [ENNReal.coe_sub, ENNReal.coe_div two_ne_zero,
      ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
      ENNReal.coe_one, ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr (one_half_le_one_sub_two_pow_div_stretch h n)
  exact hhalf.trans (one_sub_div_le_of_closeTo_generatorEnsemble generator n (length n) hclose)

/-- Concrete distinguishing advantage lower bound `1 / 2` for `generatorImageDist generator`
on any stretching `PseudorandomGenerator`. -/
theorem one_half_le_advantage_prg_generatorImageDist {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (h : PseudorandomGenerator generator length) (n : ℕ) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval (prgRealGame generator (generatorImageDist generator) n))
        (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) :=
  (one_half_le_one_sub_two_pow_div_stretch h n).trans
    (advantage_prg_generatorImageDist_ge generator length n)

end Separations

end Cslib.Crypto
