/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.StatisticalIndistinguishabilityConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.UniformMod

/-!
# Concrete tests for `StatisticalIndistinguishabilityConcrete`

Exercises the concrete transfer, composition, asymptotic-bridge, variational, and separation API
of `CslibFrontier.Crypto.Computational.StatisticalIndistinguishabilityConcrete` on non-trivial
resource predicates and concrete `< 1` parameters (`ZMod 3`, `Bool`, `constRepEnsemble`,
`fixedPrefixEnsemble`, `BitString.uniformList`, and `PseudorandomGenerator`) without exposing any
user test declarations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteStatisticalIndistinguishability

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

private noncomputable def zmod3Approx (n : ℕ) : PMF (ZMod 3) :=
  (PMF.uniformOfFintype (Fin (2 ^ n))).map fun x => (x.val : ZMod 3)

private noncomputable def zmod3Unif (_ : ℕ) : PMF (ZMod 3) :=
  PMF.uniformOfFintype (ZMod 3)

private theorem dist_zmod3Approx_le (n : ℕ) :
    dist (zmod3Approx n) (zmod3Unif n) ≤ ((3 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  simpa [zmod3Approx, zmod3Unif] using PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ n) 3

private theorem succProbability_zmod3Unif_point (a₀ : ZMod 3) :
    Game.succProbability ((zmod3Unif 0).bind fun z => PMF.pure (decide (z = a₀))) = 1 / 3 := by
  change Game.succProbability ((PMF.uniformOfFintype (ZMod 3)).map fun z => decide (z = a₀)) = _
  refine Game.succProbability_eq_iff_apply_true_eq.mpr ?_
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre : (fun z : ZMod 3 => decide (z = a₀)) ⁻¹' {true} = {a₀} := by
    ext z; simp
  rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
  simp [one_div]

-- 1. Concrete `CloseTo`, `dist`, `SuccWithin` (`1 / 3 + 3 / 8 = 17 / 24 < 1`), and two-stage
-- hybrid (`3 / 16 + 1 / 2 = 11 / 16 < 1`) transfers under non-trivial resource predicates.
example :
    Game.advantage (distinguishingGame (fixedPrefixEnsemble 1 2) (headTrueDist 2))
      (distinguishingGame (BitString.uniformList 3) (headTrueDist 2)) ≤ 1 / 2 :=
  advantage_distinguishingGame_le_of_closeTo
    (by simpa [show (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ ^ 1 = 1 / 2 from
      (eq_tsub_of_add_eq (by norm_num : (1 / 2 : ℝ≥0) + (2 : ℝ≥0)⁻¹ ^ 1 = 1)).symm] using
      closeTo_fixedPrefixEnsemble_uniformList 1 2)
    (headTrueDist 2)

example :
    let WDet : ℕ → ℕ → (ℕ → ZMod 3 → Game) → Prop :=
      fun n cap adv => n ≤ cap ∧ ∃ f : ZMod 3 → Bool, ∀ z, adv n z = PMF.pure (f z)
    let WPoint : ℕ → ℕ → (ℕ → ZMod 3 → Game) → Prop :=
      fun n cap adv => n ≤ cap ∧ ∃ a₀ : ZMod 3, ∀ z, adv n z = PMF.pure (decide (z = a₀))
    let WPrefix : ℕ → ℕ → (ℕ → List Bool → Game) → Prop :=
      fun n cap adv => n ≤ cap ∧ ∃ k ≤ cap, ∀ w, adv n w = ProbComp.eval (fixedPrefixDist k n w)
    ¬ WDet 3 3 (fun _ _ => PMF.uniformOfFintype Bool) ∧
      (3 : ℝ≥0) / 2 ^ 3 < 1 ∧
      Game.IndistinguishableWithin (fun adv n => (zmod3Approx n).bind (adv n))
        (fun adv n => (zmod3Unif n).bind (adv n)) WDet (fun n _ => (3 : ℝ≥0) / 2 ^ n) ∧
      (1 / 3 + (3 : ℝ≥0) / 2 ^ 3 : ℝ≥0) < 1 ∧
      Game.SuccWithin (fun adv n => (zmod3Approx n).bind (adv n)) WPoint
        (fun n _ => 1 / 3 + (3 : ℝ≥0) / 2 ^ n) ∧
      ((3 : ℝ≥0) / 2 ^ 4 + (1 - (2 : ℝ≥0)⁻¹ ^ 1) : ℝ≥0) < 1 ∧
      Game.IndistinguishableWithin
        (fun adv n => ((zmod3Approx n).bind fun _ => fixedPrefixEnsemble 1 n).bind (adv n))
        (fun adv n => ((zmod3Unif n).bind fun _ => BitString.uniformList (1 + n)).bind (adv n))
        WPrefix (fun n _ => (3 : ℝ≥0) / 2 ^ n + (1 - (2 : ℝ≥0)⁻¹ ^ 1)) := by
  intro WDet WPoint WPrefix
  have hnonDet : ¬ WDet 3 3 (fun _ _ => PMF.uniformOfFintype Bool) := by
    rintro ⟨_, f, hf⟩
    have h0 := congrArg (· true) (hf 0)
    cases h : f 0 <;> simp [h] at h0
  have hY : Game.SuccWithin (fun adv n => (zmod3Unif n).bind (adv n)) WPoint
      (fun _ _ => (1 / 3 : ℝ≥0)) := by
    rintro n cap adv ⟨_, a₀, hadv⟩
    change Game.succProbability ((zmod3Unif n).bind (adv n)) ≤ 1 / 3
    rw [funext hadv, show zmod3Unif n = zmod3Unif 0 by rfl, succProbability_zmod3Unif_point a₀]
  have hhalf : (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ ^ 1 = 1 / 2 :=
    (eq_tsub_of_add_eq (by norm_num : (1 / 2 : ℝ≥0) + (2 : ℝ≥0)⁻¹ ^ 1 = 1)).symm
  exact ⟨hnonDet, by norm_num,
    @indistinguishableWithin_bind_of_dist_le (fun _ => ZMod 3) _ (ℕ → ZMod 3 → Game) ℕ
      zmod3Approx zmod3Unif WDet (fun adv n => adv n) (fun n => (3 : ℝ≥0) / 2 ^ n)
      dist_zmod3Approx_le,
    by norm_num,
    @succWithin_bind_of_closeTo (fun _ => ZMod 3) (ℕ → ZMod 3 → Game) ℕ
      zmod3Approx zmod3Unif WPoint (fun adv n => adv n) _ (fun _ _ => (1 / 3 : ℝ≥0))
      (fun n => closeTo_of_dist_le (dist_zmod3Approx_le n)) hY,
    by rw [hhalf]; norm_num,
    @indistinguishableWithin_bind_twoStage_of_closeTo (fun _ => ZMod 3) (fun _ => List Bool)
      (ℕ → List Bool → Game) ℕ zmod3Approx zmod3Unif (fun n _ => fixedPrefixEnsemble 1 n)
      (fun n _ => BitString.uniformList (1 + n)) WPrefix (fun adv n => adv n) _ _
      (fun n => closeTo_of_dist_le (dist_zmod3Approx_le n))
      (fun n _ _ => closeTo_fixedPrefixEnsemble_uniformList 1 n)⟩

-- 2. Asymptotic bridges across arbitrary `{Resource} {Within}` schedules.
example :
    let WBudget : ℕ → ℕ → (ℕ → ZMod 3 → Game) → Prop := fun n cap _ => n ≤ cap
    let WLike : ℕ → ℕ → (ℕ → ZMod 3 → Game) → Prop :=
      fun n cap adv => n ≤ cap ∧ adv = likelihoodTest zmod3Approx zmod3Unif
    ¬ WBudget 2 1 (fun _ _ => PMF.pure false) ∧
      StatisticallyIndistinguishable zmod3Approx zmod3Unif ∧
      (∃ ε : ℕ → ℝ≥0, Negligible ε ∧
        Game.IndistinguishableWithin (fun adv n => (zmod3Approx n).bind (adv n))
          (fun adv n => (zmod3Unif n).bind (adv n)) WLike (fun n _ => ε n)) ∧
      ComputationallyIndistinguishable
        (fixedPrefixEnsemble 0) (fun n => BitString.uniformList n) := by
  intro WBudget WLike
  have hstat : StatisticallyIndistinguishable zmod3Approx zmod3Unif :=
    statisticallyIndistinguishable_of_indistinguishableWithin (Resource := ℕ) (Within := WBudget)
      id (fun _ _ => le_rfl)
      (indistinguishableWithin_bind_of_closeTo WBudget (fun (t : ∀ _ : ℕ, ZMod 3 → Game) n => t n)
        fun n => closeTo_of_dist_le (dist_zmod3Approx_le n))
      (mod_cast negligible_const_div_two_pow 3)
  obtain ⟨ε, hε, hwithin⟩ := hstat.indistinguishableWithin
  have hclose0 : ∀ n, CloseTo (fixedPrefixEnsemble 0 n) (BitString.uniformList n) (0 : ℝ≥0) :=
    fun n => by simpa using closeTo_fixedPrefixEnsemble_uniformList 0 n
  exact ⟨by simp [WBudget], hstat, ⟨ε, hε, hwithin WLike fun adv n => adv n⟩,
    computationallyIndistinguishable_of_closeTo negligible_zero hclose0⟩

-- 3. Sharp concrete, variational, computable, and PRG separations.
example :
    let X : ℕ → PMF Bool := fun _ => PMF.pure true
    let Y : ℕ → PMF Bool := fun _ => PMF.pure false
    let WLike : ℕ → ℕ → (ℕ → Bool → Game) → Prop :=
      fun n cap test => n ≤ cap ∧ test = likelihoodTest X Y
    (likelihoodTest X Y 0 true) true = 1 ∧
      (likelihoodTest X Y 0 false) true = 0 ∧
      ¬ CloseTo (X 0) (Y 0) (1 / 2 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin (fun (test : ℕ → Bool → Game) n => (X n).bind (test n))
        (fun test n => (Y n).bind (test n)) WLike (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro X Y WLike
  have hnot : ¬ CloseTo (X 0) (Y 0) (1 / 2 : ℝ≥0) := by
    intro h
    have h0 := h {true}
    simp only [X, Y, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, ↓reduceIte] at h0
    norm_num at h0
  have hlt : (1 / 2 : ℝ≥0) <
      Game.advantage ((X 0).bind (likelihoodTest X Y 0)) ((Y 0).bind (likelihoodTest X Y 0)) :=
    lt_of_not_ge (mt (closeTo_iff_advantage_likelihoodTest_le 0 (1 / 2 : ℝ≥0)).mpr hnot)
  refine ⟨by simp [likelihoodTest, X, Y], by simp [likelihoodTest, X, Y], hnot, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt 0 0 (likelihoodTest X Y) ⟨le_rfl, rfl⟩ hlt

example :
    let WHead : ℕ → ℕ → Distinguisher → Prop := fun _ k D => k = 0 ∧ D = headTrueDist
    IsPPT encBool headTrueDist ∧
      Game.advantage (distinguishingGame (constRepEnsemble true 0) (headTrueDist 0))
        (distinguishingGame (constRepEnsemble false 0) (headTrueDist 0)) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) n => distinguishingGame (constRepEnsemble true n) (D n))
        (fun D n => distinguishingGame (constRepEnsemble false n) (D n))
        WHead (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ ComputationallyIndistinguishable (constRepEnsemble true) (constRepEnsemble false) ∧
      ¬ StatisticallyIndistinguishable (constRepEnsemble true) (constRepEnsemble false) :=
  ⟨isPPT_headTrueDist, advantage_headTrueDist_constRep_eq_one 0,
    Game.IndistinguishableWithin.not_of_lt 2 0 headTrueDist ⟨rfl, rfl⟩
      (by rw [advantage_headTrueDist_constRep_eq_one 2]; norm_num),
    not_computationallyIndistinguishable_constRep,
    fun h => not_computationallyIndistinguishable_constRep h.computationallyIndistinguishable⟩

example :
    let WPrefixDist : ℕ → ℕ → Distinguisher → Prop :=
      fun _ cap D => ∃ k ≤ cap, D = fixedPrefixDist k
    Game.advantage (distinguishingGame (fixedPrefixEnsemble 0 3) (fixedPrefixDist 0 3))
        (distinguishingGame (BitString.uniformList 3) (fixedPrefixDist 0 3)) = 0 ∧
      Game.advantage (distinguishingGame (fixedPrefixEnsemble 2 3) (fixedPrefixDist 2 3))
        (distinguishingGame (BitString.uniformList 5) (fixedPrefixDist 2 3)) = 3 / 4 ∧
      Game.IndistinguishableWithin
        (fun (D : Distinguisher) n => distinguishingGame (fixedPrefixEnsemble 2 n) (D n))
        (fun D n => distinguishingGame (BitString.uniformList (2 + n)) (D n))
        WPrefixDist (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) n => distinguishingGame (fixedPrefixEnsemble 2 n) (D n))
        (fun D n => distinguishingGame (BitString.uniformList (2 + n)) (D n))
        WPrefixDist (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro WPrefixDist
  have h34 : (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ ^ 2 = 3 / 4 :=
    (eq_tsub_of_add_eq (by norm_num : (3 / 4 : ℝ≥0) + (2 : ℝ≥0)⁻¹ ^ 2 = 1)).symm
  have hadv0 : Game.advantage (distinguishingGame (fixedPrefixEnsemble 0 3) (fixedPrefixDist 0 3))
      (distinguishingGame (BitString.uniformList 3) (fixedPrefixDist 0 3)) = 0 := by
    rw [show (3 : ℕ) = 0 + 3 by rfl, advantage_fixedPrefixDist_eq 0 3]
    simp
  have hadv2 : Game.advantage (distinguishingGame (fixedPrefixEnsemble 2 3) (fixedPrefixDist 2 3))
      (distinguishingGame (BitString.uniformList 5) (fixedPrefixDist 2 3)) = 3 / 4 := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, advantage_fixedPrefixDist_eq 2 3, h34]
  have hle : Game.IndistinguishableWithin
      (fun (D : Distinguisher) n => distinguishingGame (fixedPrefixEnsemble 2 n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 + n)) (D n))
      WPrefixDist (fun _ _ => (3 / 4 : ℝ≥0)) := by
    simpa only [h34] using
      indistinguishableWithin_of_closeTo WPrefixDist (closeTo_fixedPrefixEnsemble_uniformList 2)
  exact ⟨hadv0, hadv2, hle,
    Game.IndistinguishableWithin.not_of_lt 3 2 (fixedPrefixDist 2) ⟨2, le_rfl, rfl⟩
      (by rw [show (2 + 3 : ℕ) = 5 by rfl, hadv2]; norm_num)⟩

example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (h : PseudorandomGenerator generator length) :
    let WImg : ℕ → ℕ → Distinguisher → Prop :=
      fun n cap D => n ≤ cap ∧ D = generatorImageDist generator
    ¬ CloseTo (generatorEnsemble generator 2) (BitString.uniformList (length 2)) (1 / 3 : ℝ≥0∞) ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) n => ProbComp.eval (prgRealGame generator D n))
        (fun D n => ProbComp.eval (prgIdealGame length D n))
        WImg (fun _ _ => (1 / 3 : ℝ≥0)) := by
  intro WImg
  exact ⟨fun hc =>
      (by norm_num : ¬ (1 / 2 : ℝ≥0∞) ≤ 1 / 3) (one_half_le_of_closeTo_prg_uniform h 2 hc),
    Game.IndistinguishableWithin.not_of_lt 2 2 (generatorImageDist generator) ⟨le_rfl, rfl⟩
      ((by norm_num : (1 / 3 : ℝ≥0) < 1 / 2).trans_le
        (one_half_le_advantage_prg_generatorImageDist h 2))⟩

end CslibFrontierTests.Crypto.ConcreteStatisticalIndistinguishability
