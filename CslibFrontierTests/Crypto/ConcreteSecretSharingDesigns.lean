/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.DesignsConcrete
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Tests for `AccessStructure.DesignsConcrete`, `Concrete`, and `Designs`

Exercises `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.DesignsConcrete`
(`projectViewDistinguisher`, `shareViewGame_composeDesign_eq`,
`threshold_two_two_candidate_separation`) together with the unified
`AccessStructure.Concrete` (`shareViewGame`, `accessSchemeViewGame`,
`statisticallyPrivate_indistinguishableWithin`, `accessScheme_guess_succWithin`) and
`AccessStructure.Designs` (`viewDistOf_composeDesign_eq_map`) APIs over `ZMod 2` and `ZMod 5`,
adversary-inspecting `WithinCoinQueries` and `WithinConstOrAffineGuess` predicates, tight `1 / 5`,
`3 / 5`, and `= 1` boundary witnesses, and symmetric composed-view `Or.inl` / `Or.inr` branches
(`0` non-`Init` public imports, `0` user test exports).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSecretSharingDesigns

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def shamirTwoOfThreeZMod5 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

private def assignTwoToThreeZMod5 : Fin 2 → Finset (Fin 3) :=
  (ThresholdDesign.toTwoTwo (t' := 2) (n' := 3) (by decide) (by decide)).assign

private def pullAssign3From2 : Fin 3 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {1}
  | 2 => {1}

private def pullAssign2From3 : Fin 2 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1, 2}

private noncomputable def biasedKeyZMod2 : PMF (Fin 1 → ZMod 2) :=
  (PMF.uniformOfFintype (Fin 5)).map fun x _ => if x.val = 0 then (1 : ZMod 2) else 0

private theorem biasedKeyZMod2_apply (k : Fin 1 → ZMod 2) :
    biasedKeyZMod2 k = if k 0 = 1 then (1 : ℝ≥0∞) / 5 else 4 / 5 := by
  rw [biasedKeyZMod2, PMF.map_apply, tsum_fintype, Fin.sum_univ_five]
  have hmem : ∀ i : Fin 5,
      (k = fun _ => if i.val = 0 then (1 : ZMod 2) else 0) ↔
        if i.val = 0 then k 0 = 1 else k 0 = 0 := fun i => by
    constructor
    · intro h
      have h0 := congrFun h 0
      split_ifs at h0 ⊢ <;> exact h0
    · intro h
      ext j
      fin_cases j
      split_ifs at h ⊢ <;> exact h
  simp only [hmem, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (k 0) with hk | hk
  · simp [hk, div_eq_mul_inv,
      show (4 : ℝ≥0∞) = 1 + 1 + 1 + 1 by norm_num, add_mul, one_mul]
  · simp [hk, one_div]

/-- Distinguisher class requiring every `D k` to realize a `ProbComp Bool` making at most `cap`
fair-coin queries per view. -/
private def WithinCoinQueries {View : Type} (_κ : ℕ) (cap : ℕ)
    (D : ∀ _κ : ℕ, View → Game) : Prop :=
  ∃ prog : View → ProbComp Bool,
    (∀ v, (prog v).IsQueryBounded cap) ∧ ∀ k v, D k v = ProbComp.eval (prog v)

private def WithinConstOrAffineGuess (_κ : ℕ) (c : ZMod 5)
    (guess : ∀ _κ : ℕ,
      ((i : ({1} : Finset (Fin 2))) → (j : assignTwoToThreeZMod5 i.val) → ZMod 5) → ZMod 5) :
    Prop :=
  ∃ b : ZMod 5, ∀ k v,
    guess k v = b + c * (v ⟨1, by decide⟩ ⟨1, by rw [assignTwoToThreeZMod5]; decide⟩)

/-! ### 1. Point-mass view projection -/

example :
    let P : PMF (Fin 1 → ZMod 5) := PMF.pure (fun _ => (2 : ZMod 5))
    let assignId : Fin 2 → Finset (Fin 2) := fun i => {i}
    AccessStructure.viewDistOf P
        (fun k m (i : Fin 2) (j : assignId i) =>
          (additiveUniformAccessScheme 1 (ZMod 5)).share k m j.val) {0} (4 : ZMod 5) =
      PMF.pure (fun _ _ => (2 : ZMod 5)) := by
  intro P assignId
  rw [viewDistOf_composeDesign_eq_map P
    (additiveUniformAccessScheme 1 (ZMod 5)).share assignId {0} 4]
  simp only [P, AccessStructure.viewDistOf, PMF.pure_map]
  congr 1
  funext i j
  have hij : j.val = 0 := by
    have hi : i.val = 0 := Finset.mem_singleton.mp i.property
    have hj : j.val ∈ assignId i.val := j.property
    simpa [assignId, hi] using hj
  dsimp only [DistributionDesign.projectView, additiveUniformAccessScheme,
    AccessScheme.monoSources, additiveAccessScheme, additiveShare]
  rw [hij]
  exact Cslib.ProbComp.completeShares_castLE 2 (4 : ZMod 5) (fun _ => 2) (0 : Fin 1)

/-! ### 2. `shareViewGame`, `WithinCoinQueries`, reduction lifting, and `3 / 5` privacy -/

example :
    let S := shamirUniformAccessScheme shamirTwoOfThreeZMod5
    let P := PMF.uniformOfFintype (Shamir.Randomness shamirTwoOfThreeZMod5)
    let game := shareViewGame
      (fun _ k m (i : Fin 2) (j : assignTwoToThreeZMod5 i) => S.share k m j.val)
      (fun _ => P) (fun _ => {0}) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    let gameBase := accessSchemeViewGame (fun _ => S) (fun _ => P)
      (fun _ => ({0} : Finset (Fin 2)).biUnion assignTwoToThreeZMod5)
      (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    let D : ∀ _κ : ℕ, ((i : ({0} : Finset (Fin 2))) → (j : assignTwoToThreeZMod5 i.val) →
        ZMod 5) → Game := fun _ v => ProbComp.eval do
      let coin ← ProbComp.unifFin 1
      return decide (coin.val = 0 && v ⟨0, by decide⟩ ⟨0, by decide⟩ == 0)
    WithinCoinQueries 0 1 D ∧
      Game.IndistinguishableWithin (game false) (game true) WithinCoinQueries (fun _ _ => 0) ∧
      Game.advantage (game false D 0) (game true D 0) = 0 ∧
      game false D 0 = gameBase false (projectViewDistinguisher (Share' := fun _ _ => ZMod 5)
        (fun _ => assignTwoToThreeZMod5) (fun _ => {0}) D) 0 := by
  intro S P game gameBase D
  have hD : WithinCoinQueries 0 1 D :=
    ⟨fun v => do
        let coin ← ProbComp.unifFin 1
        return decide (coin.val = 0 && v ⟨0, by decide⟩ ⟨0, by decide⟩ == 0),
      fun _ => ((OracleComp.IsCostBounded.query (cost := fun _ => 1) 1).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide),
      fun _ _ => rfl⟩
  have hbase : Game.IndistinguishableWithin (gameBase false) (gameBase true)
      WithinCoinQueries (fun _ _ => 0) :=
    accessSchemeView_indistinguishableWithin (fun _ => S) (fun _ => P)
      (fun _ => ({0} : Finset (Fin 2)).biUnion assignTwoToThreeZMod5)
      (fun _ => Set.mem_singleton _)
      (fun _ => by
        rw [shamirUniformAccessScheme_access, Finset.singleton_biUnion,
          shamirAccessStructure_authorized_iff, assignTwoToThreeZMod5,
          ThresholdDesign.toTwoTwo_assign_zero]
        simp [Shamir.authorized, shamirTwoOfThreeZMod5])
      (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) WithinCoinQueries
  have hred : Game.IndistinguishableWithin (game false) (game true)
      WithinCoinQueries (fun _ _ => 0) := by
    simpa only [one_mul, add_zero, mul_zero] using
      hbase.of_reduction
        (projectViewDistinguisher (Share' := fun _ _ => ZMod 5)
          (fun _ => assignTwoToThreeZMod5) (fun _ => {0}))
        (fun _ cap => cap + 1) (fun _ _ => 1) (fun _ _ => 0)
        (fun _ _ _ ⟨prog, hq, hEq⟩ =>
          ⟨fun v' => prog (DistributionDesign.projectView (Share' := fun _ => ZMod 5)
              assignTwoToThreeZMod5 {0} v'),
            fun v' => (hq _).mono (Nat.le_succ _),
            fun k v' => hEq k (DistributionDesign.projectView (Share' := fun _ => ZMod 5)
              assignTwoToThreeZMod5 {0} v')⟩)
        fun κ _ D' _ => by
          simp only [game, gameBase, accessSchemeViewGame, shareViewGame_composeDesign_eq,
            one_mul, add_zero]
          rfl
  exact ⟨hD, hred, le_antisymm (hred 0 1 D hD) zero_le,
    shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignTwoToThreeZMod5)
      (fun _ => P) (fun _ => {0}) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) false D 0⟩

private theorem biased_zmod2_statisticallyPrivate :
    StatisticallyPrivate (additiveAccessStructure 1) {biasedKeyZMod2}
      (additiveShare (m := 1) (G := ZMod 2)) (3 / 5) := by
  intro P hP s hs m₀ m₁
  rw [Set.mem_singleton_iff.mp hP]
  let bToK : Bool → (Fin 1 → ZMod 2) := fun b _ => if b then (1 : ZMod 2) else 0
  let kToB : (Fin 1 → ZMod 2) → Bool := fun f => f 0 == 1
  have hleft : Function.LeftInverse kToB bToK := fun b => by cases b <;> decide
  have hright : Function.RightInverse kToB bToK := fun f => by
    ext i; fin_cases i
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f 0) with hf0 | hf0 <;>
      simp [bToK, kToB, hf0]
  have hdistB : dist biasedKeyZMod2 (PMF.uniformOfFintype (Fin 1 → ZMod 2)) ≤ (3 / 10 : ℝ) := by
    rw [dist_eq, ← (⟨bToK, kToB, hleft, hright⟩ : Bool ≃ (Fin 1 → ZMod 2)).sum_comp,
      Fintype.sum_bool]
    have hbTrue : biasedKeyZMod2 (bToK true) = 1 / 5 := by
      rw [biasedKeyZMod2_apply]
      simp [bToK]
    have hbFalse : biasedKeyZMod2 (bToK false) = 4 / 5 := by
      rw [biasedKeyZMod2_apply]
      simp [bToK]
    simp only [Equiv.coe_fn_mk, hbTrue, hbFalse, PMF.uniformOfFintype_apply, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, pow_one, Nat.cast_ofNat]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hv0 : dist (AccessStructure.viewDistOf biasedKeyZMod2
      (additiveShare (m := 1) (G := ZMod 2)) s m₀)
      ((additiveUniformAccessScheme 1 (ZMod 2)).viewDist
        (PMF.uniformOfFintype (Fin 1 → ZMod 2)) s m₀) ≤ (3 / 10 : ℝ) := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessStructure.viewDistOf]
    exact (dist_map_le _ _ _).trans hdistB
  have hv1 : dist ((additiveUniformAccessScheme 1 (ZMod 2)).viewDist
      (PMF.uniformOfFintype (Fin 1 → ZMod 2)) s m₁)
      (AccessStructure.viewDistOf biasedKeyZMod2
        (additiveShare (m := 1) (G := ZMod 2)) s m₁) ≤ (3 / 10 : ℝ) := by
    rw [dist_comm, AccessScheme.viewDist, AccessStructure.viewDistOf, AccessStructure.viewDistOf]
    exact (dist_map_le _ _ _).trans hdistB
  have hu : (additiveUniformAccessScheme 1 (ZMod 2)).viewDist
      (PMF.uniformOfFintype (Fin 1 → ZMod 2)) s m₀ =
      (additiveUniformAccessScheme 1 (ZMod 2)).viewDist
        (PMF.uniformOfFintype (Fin 1 → ZMod 2)) s m₁ :=
    (additiveUniformAccessScheme 1 (ZMod 2)).viewDist_eq_of_not_authorized
      (Set.mem_singleton _) hs m₀ m₁
  change dist _ _ ≤ (3 / 5 : ℝ≥0)
  have htri : dist (AccessStructure.viewDistOf biasedKeyZMod2
      (additiveShare (m := 1) (G := ZMod 2)) s m₀)
      (AccessStructure.viewDistOf biasedKeyZMod2
        (additiveShare (m := 1) (G := ZMod 2)) s m₁) ≤ (3 / 10 : ℝ) + 3 / 10 :=
    (dist_triangle _ ((additiveUniformAccessScheme 1 (ZMod 2)).viewDist
      (PMF.uniformOfFintype (Fin 1 → ZMod 2)) s m₀) _).trans (add_le_add hv0 (hu ▸ hv1))
  exact htri.trans (by norm_num)

private theorem biased_zmod2_distinguish_prob (b : Bool) :
    shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) b
        (fun _ v => pure (decide (v ⟨1, by decide⟩ = 0))) 0 true =
      if b then (1 : ℝ≥0∞) / 5 else 4 / 5 := by
  let m : ZMod 2 := if b then 1 else 0
  have hc (k : Fin 1 → ZMod 2) :
      additiveShare (m := 1) (G := ZMod 2) k m 1 = m - k 0 := by
    simpa [additiveShare, show (⊤ : Fin (1 + 1)) = 1 from rfl, Fin.sum_univ_one] using
      Cslib.ProbComp.completeShares_top (1 + 1) m k
  have h0 (k : Fin 1 → ZMod 2) : k = (fun _ => m) ↔ m - k 0 = 0 := by
    constructor
    · intro hk; subst hk; simp
    · intro hsub
      ext j; fin_cases j
      rcases b <;>
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (k 0) with hk | hk <;>
        revert hsub <;> simp [m, hk]
  change ((AccessStructure.viewDistOf biasedKeyZMod2
      (additiveShare (m := 1) (G := ZMod 2)) {1} m).bind
        fun v => PMF.pure (decide (v ⟨1, by decide⟩ = 0))) true = _
  rw [AccessStructure.viewDistOf, PMF.bind_map, PMF.bind_apply]
  dsimp only [Function.comp_def]
  have hf (k : Fin 1 → ZMod 2) :
      (PMF.pure (decide (additiveShare (m := 1) (G := ZMod 2) k m 1 = 0))) true =
        if k = (fun _ => m) then (1 : ℝ≥0∞) else 0 := by
    rw [hc, PMF.pure_apply]
    by_cases hk : k = fun _ => m
    · simp [hk]
    · simp [hk, mt (h0 k).mpr hk]
  simp_rw [hf]
  rw [tsum_eq_single (fun _ => m) fun k hk => by simp [hk], biasedKeyZMod2_apply]
  cases b <;> simp [m]

example :
    let D0 : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → ZMod 2) → Game :=
      fun _ v => pure (decide (v ⟨1, by decide⟩ = 0))
    Game.IndistinguishableWithin
      (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) false)
      (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) true)
      WithinCoinQueries (fun _ _ => 3 / 5) ∧
    Game.advantage
      (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) false D0 0)
      (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) true D0 0) = 3 / 5 ∧
    ¬ Game.IndistinguishableWithin
      (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) false)
      (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) true)
      WithinCoinQueries (fun _ _ => 1 / 2) := by
  intro D0
  have hup := statisticallyPrivate_indistinguishableWithin
    (fun _ => biased_zmod2_statisticallyPrivate)
    (fun _ => biasedKeyZMod2) (fun _ => Set.mem_singleton _)
    (fun _ => {1}) (fun _ => by rw [additiveAccessStructure_authorized_iff]; decide)
    (fun _ => (0 : ZMod 2)) (fun _ => (1 : ZMod 2)) WithinCoinQueries
  have hD0 : WithinCoinQueries 0 0 D0 :=
    ⟨fun v => pure (decide (v ⟨1, by decide⟩ = 0)),
      fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ => rfl⟩
  have hadv :
      Game.advantage
        (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
          (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
          (fun _ => (1 : ZMod 2)) false D0 0)
        (shareViewGame (fun _ => additiveShare (m := 1) (G := ZMod 2))
          (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
          (fun _ => (1 : ZMod 2)) true D0 0) = 3 / 5 := by
    rw [Game.advantage, Game.succProbability, Game.succProbability,
      biased_zmod2_distinguish_prob false, biased_zmod2_distinguish_prob true]
    norm_num [NNReal.nnDist_eq, ENNReal.toNNReal_ofNat]
    have hle : (1 : ℝ≥0) / 5 ≤ 4 / 5 := NNReal.coe_le_coe.mp (by norm_num)
    rw [tsub_eq_zero_of_le hle, max_eq_left zero_le]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hle]
    norm_num
  exact ⟨hup, hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD0 (by rw [hadv]; norm_num)⟩

example :
    let d₁ := DistributionDesign.ofPullback pullAssign2From3
      ((AccessStructure.threshold (Fin 2) 2).pullback pullAssign3From2)
    let d₂ := DistributionDesign.ofPullback pullAssign3From2 (AccessStructure.threshold (Fin 2) 2)
    Game.IndistinguishableWithin
      (shareViewGame (fun _ k m (i : Fin 2) (j : (d₁.comp d₂).assign i) =>
          additiveShare (m := 1) (G := ZMod 2) k m j.val)
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) false)
      (shareViewGame (fun _ k m (i : Fin 2) (j : (d₁.comp d₂).assign i) =>
          additiveShare (m := 1) (G := ZMod 2) k m j.val)
        (fun _ => biasedKeyZMod2) (fun _ => {1}) (fun _ => (0 : ZMod 2))
        (fun _ => (1 : ZMod 2)) true)
      WithinCoinQueries (fun _ _ => 3 / 5) := by
  intro d₁ d₂
  classical
  exact statisticallyPrivate_indistinguishableWithin
    (fun _ => StatisticallyPrivate.composeDesign (d₁.comp d₂) biased_zmod2_statisticallyPrivate)
    (fun _ => biasedKeyZMod2) (fun _ => Set.mem_singleton _) (fun _ => {1})
    (fun _ => by
      simp [AccessStructure.pullback_authorized_iff, pullAssign2From3, pullAssign3From2])
    (fun _ => (0 : ZMod 2)) (fun _ => (1 : ZMod 2)) WithinCoinQueries

/-! ### 3. Tight `1 / 5` guessing witness and symmetric `Or.inl` / `Or.inr` separations -/

example :
    let d := ThresholdDesign.toTwoTwo (t' := 2) (n' := 3) (by decide) (by decide)
    let S := shamirUniformAccessScheme shamirTwoOfThreeZMod5
    let guess3 : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → (j : d.assign i.val) → ZMod 5) →
        ZMod 5 := fun _ _ => 3
    let game := fun (guess : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → (j : d.assign i.val) →
        ZMod 5) → ZMod 5) κ =>
      (PMF.uniformOfFintype (ZMod 5)).bind fun secret =>
        ((S.composeDesign d).viewDist
          (PMF.uniformOfFintype (Shamir.Randomness shamirTwoOfThreeZMod5))
          {1} secret).map fun v => decide (guess κ v = secret)
    Game.SuccWithin game WithinConstOrAffineGuess (fun _ _ => (5 : ℝ≥0)⁻¹) ∧
      Game.succProbability (game guess3 0) = (5 : ℝ≥0)⁻¹ ∧
      ¬ Game.SuccWithin game WithinConstOrAffineGuess (fun _ _ => (6 : ℝ≥0)⁻¹) := by
  intro d S guess3 game
  have hup := accessScheme_guess_succWithin (fun _ => S.composeDesign d)
    (fun _ => PMF.uniformOfFintype (Shamir.Randomness shamirTwoOfThreeZMod5))
    (fun _ => by
      change PMF.uniformOfFintype (Shamir.Randomness shamirTwoOfThreeZMod5) ∈
        ({PMF.uniformOfFintype (Shamir.Randomness shamirTwoOfThreeZMod5)} : Set _)
      exact Set.mem_singleton _)
    (fun _ => {1})
    (fun _ => by change ¬ (AccessStructure.threshold (Fin 2) 2).authorized {1}; decide)
    WithinConstOrAffineGuess
  have hg3 : WithinConstOrAffineGuess 0 0 guess3 :=
    ⟨3, fun _ _ => by simp [guess3]⟩
  have hprob : Game.succProbability (game guess3 0) = (5 : ℝ≥0)⁻¹ := by
    have htrue : game guess3 0 true = (5 : ℝ≥0∞)⁻¹ := by
      simp only [game, guess3, AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp,
        Function.comp_def, PMF.bind_apply]
      rw [tsum_eq_single (3 : ZMod 5)]
      · simp only [decide_true, PMF.map_apply, ↓reduceIte, PMF.uniformOfFintype_apply,
          ZMod.card, Nat.cast_ofNat]
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]
      · intro x hx
        simp [Ne.symm hx]
    rw [Game.succProbability, htrue]
    norm_num [ENNReal.toNNReal_ofNat]
  refine ⟨hup, hprob, Game.SuccWithin.not_of_lt 0 0 guess3 hg3 ?_⟩
  rw [hprob]
  norm_num

private theorem additive_zmod5_threshold2 :
    (additiveUniformAccessScheme 1 (ZMod 5)).access = AccessStructure.threshold (Fin 2) 2 := by
  ext s
  simp only [additiveUniformAccessScheme_access, additiveAccessStructure_authorized_iff,
    AccessStructure.threshold_authorized_iff]
  have hle : s.card ≤ (Finset.univ : Finset (Fin 2)).card := s.card_le_univ
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  exact ⟨fun h => by simp [h], fun h => Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)⟩

example :
    let assignConst : Fin 3 → Finset (Fin 2) := fun _ => {0}
    let S := additiveUniformAccessScheme 1 (ZMod 5)
    let P := PMF.uniformOfFintype (Fin 1 → ZMod 5)
    ∃ s : Finset (Fin 3), s.card = 2 ∧
      Game.IndistinguishableWithin
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignConst i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false)
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignConst i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true)
        WithinCoinQueries (fun _ _ => 0) ∧
      ∀ rec : ((i : s) → (j : assignConst i.val) → ZMod 5) → ZMod 5,
        ¬ ((∀ k ∈ P.support,
              rec (fun (i : s) (j : assignConst i.val) => S.share k 1 j.val) = 1) ∧
            (∀ k ∈ P.support,
              rec (fun (i : s) (j : assignConst i.val) => S.share k 4 j.val) = 4)) := by
  intro assignConst S P
  have hsep := threshold_two_two_candidate_separation (t := 2) (n := 3) (by decide) (by decide)
    (by decide) assignConst S additive_zmod5_threshold2 P (Set.mem_singleton _)
    (by decide : (1 : ZMod 5) ≠ 4) (fun _ => WithinCoinQueries)
  refine hsep.resolve_left ?_
  rintro ⟨s, _, hadv⟩
  have h0 := hadv 0
  let recOf : ((i : s) → (j : assignConst i.val) → ZMod 5) → ZMod 5 := fun v =>
    S.reconstruct (s.biUnion assignConst) fun j =>
      let h := Finset.mem_biUnion.mp j.property
      let i := Classical.choose h
      let hi := Classical.choose_spec h
      v ⟨i, hi.1⟩ ⟨j.val, hi.2⟩
  let D : ∀ _κ : ℕ, ((i : s) → (j : assignConst i.val) → ZMod 5) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v)
  rw [shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignConst) (fun _ => P)
      (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false D 0,
    shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignConst) (fun _ => P)
      (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true D 0] at h0
  have hunauth : ¬ S.access.authorized (s.biUnion assignConst) := by
    rw [additive_zmod5_threshold2, AccessStructure.threshold_authorized_iff]
    have hsub : s.biUnion assignConst ⊆ ({0} : Finset (Fin 2)) :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.Subset.rfl
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcard
    omega
  simp only [shareViewGame, Bool.false_eq_true, ↓reduceIte,
    S.view_indist P (Set.mem_singleton _) (s.biUnion assignConst) hunauth 1 4,
    Game.advantage_self] at h0
  exact zero_ne_one h0

example :
    let assignFull : Fin 3 → Finset (Fin 2) := fun _ => {0, 1}
    let S := additiveUniformAccessScheme 1 (ZMod 5)
    let P := PMF.uniformOfFintype (Fin 1 → ZMod 5)
    ∃ s : Finset (Fin 3), s.card = 1 ∧
      let recOf : ((i : s) → (j : assignFull i.val) → ZMod 5) → ZMod 5 := fun v =>
        S.reconstruct (s.biUnion assignFull) fun j =>
          let h := Finset.mem_biUnion.mp j.property
          let i := Classical.choose h
          let hi := Classical.choose_spec h
          v ⟨i, hi.1⟩ ⟨j.val, hi.2⟩
      let D : ∀ _κ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game := fun _ v =>
        ProbComp.eval (accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v)
      (∀ κ : ℕ,
        Game.advantage
          (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
            (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false D κ)
          (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
            (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5))
            true D κ) = 1) ∧
        ¬ Game.IndistinguishableWithin
          (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
            (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false)
          (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
            (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true)
          WithinCoinQueries (fun _ _ => 3 / 4) := by
  intro assignFull S P
  have hsep := threshold_two_two_candidate_separation (t := 2) (n := 3) (by decide) (by decide)
    (by decide) assignFull S additive_zmod5_threshold2 P (Set.mem_singleton _)
    (by decide : (1 : ZMod 5) ≠ 4) (fun _ => WithinCoinQueries)
  have hleft :
      ∃ s : Finset (Fin 3), s.card = 1 ∧
        let recOf : ((i : s) → (j : assignFull i.val) → ZMod 5) → ZMod 5 := fun v =>
          S.reconstruct (s.biUnion assignFull) fun j =>
            let h := Finset.mem_biUnion.mp j.property
            let i := Classical.choose h
            let hi := Classical.choose_spec h
            v ⟨i, hi.1⟩ ⟨j.val, hi.2⟩
        let D : ∀ _κ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game := fun _ v =>
          ProbComp.eval (accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v)
        ∀ κ : ℕ,
          Game.advantage
            (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
              (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5))
              false D κ)
            (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
              (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5))
              true D κ) = 1 := by
    refine hsep.resolve_right ?_
    rintro ⟨s, hs, _, hnorec⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hauth : S.access.authorized (s.biUnion assignFull) := by
      rw [additive_zmod5_threshold2, AccessStructure.threshold_authorized_iff]
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ s.biUnion assignFull :=
        Finset.subset_biUnion_of_mem assignFull hi₀
      simpa using Finset.card_le_card hsub
    let recFull : ((i : s) → (j : assignFull i.val) → ZMod 5) → ZMod 5 := fun v =>
      S.reconstruct (s.biUnion assignFull) fun j =>
        v ⟨i₀, hi₀⟩ ⟨j.val, by
          rcases j with ⟨⟨_ | n, _⟩, _⟩
          · simp [assignFull]
          · simp [assignFull]; omega⟩
    exact hnorec recFull ⟨fun k _ => S.reconstruct_view_eq_secret k 1 hauth,
      fun k _ => S.reconstruct_view_eq_secret k 4 hauth⟩
  obtain ⟨s, hs, hadv⟩ := hleft
  let recOf : ((i : s) → (j : assignFull i.val) → ZMod 5) → ZMod 5 := fun v =>
    S.reconstruct (s.biUnion assignFull) fun j =>
      let h := Finset.mem_biUnion.mp j.property
      let i := Classical.choose h
      let hi := Classical.choose_spec h
      v ⟨i, hi.1⟩ ⟨j.val, hi.2⟩
  let D : ∀ _κ : ℕ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v)
  have hD : WithinCoinQueries 0 0 D :=
    ⟨fun v => accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v,
      fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ => rfl⟩
  refine ⟨s, hs, hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D hD ?_⟩
  rw [hadv 0]
  norm_num

end CslibFrontierTests.Crypto.ConcreteSecretSharingDesigns
