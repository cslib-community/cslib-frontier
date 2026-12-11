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
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum

/-!
# Concrete Usability Tests for `AccessStructure.DesignsConcrete`, `Concrete`, and `Designs`

Temporary `module` usability client exercising the currently callerless
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete` and
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.DesignsConcrete` APIs together with
`DistributionDesign.pullView` (to be retired once downstream `#4088` library callers land; `0`
non-`Init` public imports, `0` user test exports).
-/

namespace CslibFrontierTests.Crypto.ConcreteSecretSharingDesigns

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. `shareViewGame`, coin-query reduction lifting, and `shareViewGame_composeDesign_eq` -/

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 5) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point i := ((i.val + 1 : ℕ) : ZMod 5)
        point_injective := by decide
        point_nonzero := by decide }
    let assign := (ThresholdDesign.toTwoTwo (t' := 2) (n' := 3) (by decide) (by decide)).assign
    let S := shamirUniformAccessScheme params
    let P := PMF.uniformOfFintype (Shamir.Randomness params)
    let WithinCoinQueries {View : Type} (_κ : ℕ) (cap : ℕ) (D : ∀ _κ : ℕ, View → Game) : Prop :=
      ∃ prog : View → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded cap) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    let game := shareViewGame
      (fun _ k m (i : Fin 2) (j : assign i) => S.share k m j.val)
      (fun _ => P) (fun _ => {0}) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    let gameBase := accessSchemeViewGame (fun _ => S) (fun _ => P)
      (fun _ => ({0} : Finset (Fin 2)).biUnion assign)
      (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    let D : ∀ _κ : ℕ, ((i : ({0} : Finset (Fin 2))) → (j : assign i.val) → ZMod 5) → Game :=
      fun _ v => ProbComp.eval do
        let coin ← ProbComp.unifFin 1
        return decide (coin.val = 0 && v ⟨0, by decide⟩ ⟨0, by decide⟩ == 0)
    WithinCoinQueries 0 1 D ∧
      Game.IndistinguishableWithin (game false) (game true) WithinCoinQueries (fun _ _ => 0) ∧
      game false D 0 = gameBase false (projectViewDistinguisher (Share' := fun _ _ => ZMod 5)
        (fun _ => assign) (fun _ => {0}) D) 0 := by
  intro params assign S P WithinCoinQueries game gameBase D
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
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
      (fun _ => ({0} : Finset (Fin 2)).biUnion assign) (fun _ => Set.mem_singleton _)
      (fun _ => by
        rw [shamirUniformAccessScheme_access, Finset.singleton_biUnion,
          shamirAccessStructure_authorized_iff]
        simp [assign, ThresholdDesign.toTwoTwo_assign_zero, Shamir.authorized, params])
      (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) WithinCoinQueries
  have hred : Game.IndistinguishableWithin (game false) (game true)
      WithinCoinQueries (fun _ _ => 0) := by
    simpa only [one_mul, add_zero, mul_zero] using
      hbase.of_reduction
        (projectViewDistinguisher (Share' := fun _ _ => ZMod 5) (fun _ => assign) (fun _ => {0}))
        (fun _ cap => cap + 1) (fun _ _ => 1) (fun _ _ => 0)
        (fun _ _ _ ⟨prog, hq, hEq⟩ =>
          ⟨fun v' => prog (DistributionDesign.projectView (Share' := fun _ => ZMod 5)
              assign {0} v'),
            fun v' => (hq _).mono (Nat.le_succ _),
            fun k v' => hEq k (DistributionDesign.projectView (Share' := fun _ => ZMod 5)
              assign {0} v')⟩)
        fun κ _ D' _ => by
          simp only [game, gameBase, accessSchemeViewGame, shareViewGame_composeDesign_eq,
            one_mul, add_zero]
          rfl
  exact ⟨hD, hred, shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assign)
    (fun _ => P) (fun _ => {0}) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) false D 0⟩

/-! ### 2. Tight `3 / 5` statistical privacy via `PMF.coin` (`< 1 / 2` refuted) -/

example :
    let P : PMF Bool := PMF.coin ⟨1 / 5, by norm_num⟩
    let share : Bool → Bool → Fin 2 → Bool := fun k m i => if i = 0 then k else xor k m
    let WithinZeroCoin (_κ : ℕ) (_r : ℕ)
        (D : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → Bool) → Game) : Prop :=
      ∃ prog : ((i : ({1} : Finset (Fin 2))) → Bool) → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded 0) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    let D0 : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → Bool) → Game :=
      fun _ v => pure (decide (v ⟨1, by decide⟩ = false))
    let g := shareViewGame (fun _ => share) (fun _ => P) (fun _ => {1})
      (fun _ => false) (fun _ => true)
    Game.IndistinguishableWithin (g false) (g true) WithinZeroCoin (fun _ _ => 3 / 5) ∧
      Game.advantage (g false D0 0) (g true D0 0) = 3 / 5 ∧
      ¬ Game.IndistinguishableWithin (g false) (g true) WithinZeroCoin (fun _ _ => 1 / 2) := by
  intro P share WithinZeroCoin D0 g
  have hdistB : dist P (PMF.uniformOfFintype Bool) ≤ (3 / 10 : ℝ) := by
    rw [dist_eq, Fintype.sum_bool]
    simp only [P, PMF.coin_apply_toReal, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hstat : StatisticallyPrivate (AccessStructure.threshold (Fin 2) 2) {P} share (3 / 5) := by
    intro Q hQ s hs m₀ m₁
    rw [Set.mem_singleton_iff.mp hQ]
    rw [AccessStructure.threshold_authorized_iff] at hs
    by_cases h1 : (1 : Fin 2) ∈ s
    · obtain rfl : s = {1} :=
        (by decide : ∀ t : Finset (Fin 2), ¬2 ≤ t.card → (1 : Fin 2) ∈ t → t = {1}) s hs h1
      have hu : AccessStructure.viewDistOf (PMF.uniformOfFintype Bool) share {1} m₀ =
          AccessStructure.viewDistOf (PMF.uniformOfFintype Bool) share {1} m₁ := by
        ext v
        simp only [AccessStructure.viewDistOf, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
          share, funext_iff, Subtype.forall, Finset.mem_singleton]
        cases m₀ <;> cases m₁ <;> simp [add_comm]
      have h2 : dist (AccessStructure.viewDistOf (PMF.uniformOfFintype Bool) share {1} m₀)
          (AccessStructure.viewDistOf P share {1} m₁) ≤ (3 / 10 : ℝ) := by
        rw [hu, dist_comm]
        exact (dist_map_le _ _ _).trans hdistB
      exact ((dist_triangle _ _ _).trans
        (add_le_add ((dist_map_le _ _ _).trans hdistB) h2)).trans (by norm_num)
    · have h0 : (fun k (i : s) => share k m₀ i.val) = fun k i => share k m₁ i.val :=
        funext fun _ => funext fun ⟨i, hi⟩ => match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => absurd hi h1
      change dist _ _ ≤ (3 / 5 : ℝ≥0)
      simp [AccessStructure.viewDistOf, h0]
      norm_num
  have hup := statisticallyPrivate_indistinguishableWithin (fun _ => hstat) (fun _ => P)
    (fun _ => Set.mem_singleton _) (fun _ => {1}) (fun _ => by
      rw [AccessStructure.threshold_authorized_iff]
      decide)
    (fun _ => false) (fun _ => true) WithinZeroCoin
  have hD0 : WithinZeroCoin 0 0 D0 := ⟨fun v => pure (decide (v ⟨1, by decide⟩ = false)),
    fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ => rfl⟩
  have hprob (b : Bool) : g b D0 0 true = if b then (1 : ℝ≥0∞) / 5 else 4 / 5 := by
    have h45 : ENNReal.ofReal ((1 : ℝ) - 5⁻¹) = 4 / 5 :=
      (congrArg ENNReal.ofReal (by norm_num : (1 : ℝ) - 5⁻¹ = 4 / 5)).trans
        ((ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5)).trans (by norm_num))
    have h15 : ENNReal.ofReal (5⁻¹ : ℝ) = 1 / 5 :=
      (ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 5)).trans (by norm_num)
    cases b <;> simp [g, shareViewGame, AccessStructure.viewDistOf, PMF.bind_map, PMF.bind_apply,
      D0, share, P, PMF.coin_apply, h45, h15]
  have hadv : Game.advantage (g false D0 0) (g true D0 0) = 3 / 5 := by
    rw [Game.advantage, Game.succProbability, Game.succProbability, hprob false, hprob true,
      NNReal.nnDist_eq]
    have hle : (1 : ℝ≥0) / 5 ≤ 4 / 5 := NNReal.coe_le_coe.mp (by norm_num)
    norm_num [Bool.false_eq_true, ↓reduceIte, ENNReal.toNNReal_div, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat]
    rw [tsub_eq_zero_of_le hle, max_eq_left zero_le]
    exact NNReal.coe_injective ((NNReal.coe_sub hle).trans (by norm_num))
  exact ⟨hup, hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD0
    (lt_of_lt_of_eq (by norm_num) hadv.symm)⟩

/-! ### 3. Tight `1 / 5` guessing witness and `= 1` authorized prediction -/

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 5) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point i := ((i.val + 1 : ℕ) : ZMod 5)
        point_injective := by decide
        point_nonzero := by decide }
    let d := ThresholdDesign.toTwoTwo (t' := 2) (n' := 3) (by decide) (by decide)
    let S := shamirUniformAccessScheme params
    let WithinConstOrAffineGuess (_κ : ℕ) (c : ZMod 5)
        (guess : ∀ _κ : ℕ,
          ((i : ({1} : Finset (Fin 2))) → (j : d.assign i.val) → ZMod 5) →
            ProbComp (ZMod 5)) : Prop :=
      ∃ b : ZMod 5, ∀ k v,
        guess k v = pure (b + c * (v ⟨1, by decide⟩ ⟨1, by simp [d]⟩))
    let game := accessSchemePredictGame (fun _ => S.composeDesign d)
      (fun _ => PMF.uniformOfFintype (Shamir.Randomness params)) (fun _ => {1})
    Game.SuccWithin game WithinConstOrAffineGuess (fun _ _ => (5 : ℝ≥0)⁻¹) ∧
      ¬ Game.SuccWithin game WithinConstOrAffineGuess (fun _ _ => (6 : ℝ≥0)⁻¹) ∧
      Game.succProbability
        (accessSchemePredictGame (fun _ => S.composeDesign d)
          (fun _ => PMF.uniformOfFintype (Shamir.Randomness params))
          (fun _ => {0, 1})
          (fun _ v => pure ((S.composeDesign d).reconstruct {0, 1} v)) 0) = 1 := by
  intro params d S WithinConstOrAffineGuess game
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let guess3 : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → (j : d.assign i.val) → ZMod 5) →
      ProbComp (ZMod 5) := fun _ _ => pure 3
  have hP : PMF.uniformOfFintype (Shamir.Randomness params) ∈ (S.composeDesign d).sources := by
    change PMF.uniformOfFintype (Shamir.Randomness params) ∈ ({_} : Set _)
    exact Set.mem_singleton _
  have hs : ¬ (S.composeDesign d).access.authorized {1} := by
    change ¬ (AccessStructure.threshold (Fin 2) 2).authorized {1}
    decide
  have hup := accessSchemePredict_succWithin (fun _ => S.composeDesign d)
    (fun _ => PMF.uniformOfFintype (Shamir.Randomness params)) (fun _ => {1})
    (fun _ => hP) (fun _ => hs) WithinConstOrAffineGuess
  have hg3 : WithinConstOrAffineGuess 0 0 guess3 := ⟨3, fun _ _ => by simp [guess3]⟩
  have hprob : Game.succProbability (game guess3 0) = (5 : ℝ≥0)⁻¹ := by
    simp [game, accessSchemePredictGame, guess3, Game.succProbability, ZMod.card,
      ENNReal.toNNReal_ofNat, ProbComp.eval_pure, PMF.pure_map]
  have hauth : (S.composeDesign d).access.authorized {0, 1} := by
    change (AccessStructure.threshold (Fin 2) 2).authorized {0, 1}
    decide
  have hrec := succProbability_accessSchemePredictGame_authorized (fun _ => S.composeDesign d)
    (fun _ => PMF.uniformOfFintype (Shamir.Randomness params)) (fun _ => {0, 1}) 0
    (fun _ v => pure ((S.composeDesign d).reconstruct {0, 1} v)) (fun _ => rfl) hauth
  refine ⟨hup, Game.SuccWithin.not_of_lt 0 0 guess3 hg3 ?_, hrec⟩
  rw [hprob]
  norm_num

/-! ### 4. Symmetric `Or.inl` and `Or.inr` branches of `threshold_two_two_candidate_separation` -/

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let assignConst : Fin 3 → Finset (Fin 2) := fun _ => {0}
    let S := additiveUniformAccessScheme 1 (ZMod 5)
    let P := PMF.uniformOfFintype (Fin 1 → ZMod 5)
    let WithinZeroCoin (s : Finset (Fin 3)) (_κ _cap : ℕ)
        (D : ∀ _κ, ((i : s) → (j : assignConst i.val) → ZMod 5) → Game) : Prop :=
      ∃ prog : ((i : s) → (j : assignConst i.val) → ZMod 5) → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded 0) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    ∃ s : Finset (Fin 3), s.card = 2 ∧
      Game.IndistinguishableWithin
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignConst i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false)
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignConst i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true)
        (WithinZeroCoin s) (fun _ _ => 0) ∧
      ∀ rec : ((i : s) → (j : assignConst i.val) → ZMod 5) → ZMod 5,
        ¬ ((∀ k ∈ P.support,
              rec (fun (i : s) (j : assignConst i.val) => S.share k 1 j.val) = 1) ∧
            (∀ k ∈ P.support,
              rec (fun (i : s) (j : assignConst i.val) => S.share k 4 j.val) = 4)) := by
  intro assignConst S P WithinZeroCoin
  have hacc : S.access = AccessStructure.threshold (Fin 2) 2 :=
    additiveUniformAccessScheme_access 1 (ZMod 5)
  have hsep := threshold_two_two_candidate_separation (t := 2) (n := 3) (by decide) (by decide)
    (by decide) assignConst S hacc P (Set.mem_singleton _)
    (by decide : (1 : ZMod 5) ≠ 4) WithinZeroCoin
  refine hsep.resolve_left ?_
  rintro ⟨s, _, hadv⟩
  have h0 := hadv 0
  let D : ∀ _κ : ℕ, ((i : s) → (j : assignConst i.val) → ZMod 5) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher
      (fun w => S.reconstruct (s.biUnion assignConst)
        (DistributionDesign.pullView (Share' := fun _ => ZMod 5) assignConst s w)) (4 : ZMod 5) v)
  rw [shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignConst) (fun _ => P)
      (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false D 0,
    shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignConst) (fun _ => P)
      (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true D 0] at h0
  have hunauth : ¬ S.access.authorized (s.biUnion assignConst) := by
    rw [hacc, AccessStructure.threshold_authorized_iff]
    have hcard := Finset.card_le_card
      (Finset.biUnion_subset.mpr fun _ _ => Finset.Subset.rfl : s.biUnion assignConst ⊆ {0})
    simp only [Finset.card_singleton] at hcard
    omega
  simp only [shareViewGame, Bool.false_eq_true, ↓reduceIte,
    S.view_indist P (Set.mem_singleton _) (s.biUnion assignConst) hunauth 1 4,
    Game.advantage_self] at h0
  exact zero_ne_one h0

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let assignFull : Fin 3 → Finset (Fin 2) := fun _ => {0, 1}
    let S := additiveUniformAccessScheme 1 (ZMod 5)
    let P := PMF.uniformOfFintype (Fin 1 → ZMod 5)
    let WithinZeroCoin (s : Finset (Fin 3)) (_κ _cap : ℕ)
        (D : ∀ _κ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game) : Prop :=
      ∃ prog : ((i : s) → (j : assignFull i.val) → ZMod 5) → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded 0) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    ∃ s : Finset (Fin 3), s.card = 1 ∧
      ¬ Game.IndistinguishableWithin
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false)
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true)
        (WithinZeroCoin s) (fun _ _ => 3 / 4) := by
  intro assignFull S P WithinZeroCoin
  have hacc : S.access = AccessStructure.threshold (Fin 2) 2 :=
    additiveUniformAccessScheme_access 1 (ZMod 5)
  have hsep := threshold_two_two_candidate_separation (t := 2) (n := 3) (by decide) (by decide)
    (by decide) assignFull S hacc P (Set.mem_singleton _)
    (by decide : (1 : ZMod 5) ≠ 4) WithinZeroCoin
  obtain ⟨s, hs, hadv⟩ := hsep.resolve_right (by
    rintro ⟨s, hs, _, hnorec⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hauth : S.access.authorized (s.biUnion assignFull) := by
      rw [hacc, AccessStructure.threshold_authorized_iff]
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ s.biUnion assignFull :=
        Finset.subset_biUnion_of_mem assignFull hi₀
      simpa using Finset.card_le_card hsub
    exact hnorec (fun v => S.reconstruct (s.biUnion assignFull)
        (DistributionDesign.pullView (Share' := fun _ => ZMod 5) assignFull s v))
      ⟨fun k _ => S.reconstruct_view_eq_secret k 1 hauth,
        fun k _ => S.reconstruct_view_eq_secret k 4 hauth⟩)
  let recOf : ((i : s) → (j : assignFull i.val) → ZMod 5) → ZMod 5 := fun v =>
    S.reconstruct (s.biUnion assignFull)
      (DistributionDesign.pullView (Share' := fun _ => ZMod 5) assignFull s v)
  let D : ∀ _κ : ℕ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v)
  have hD : WithinZeroCoin s 0 0 D :=
    ⟨fun v => accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v,
      fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ => rfl⟩
  refine ⟨s, hs, Game.IndistinguishableWithin.not_of_lt 0 0 D hD ?_⟩
  rw [hadv 0]
  norm_num

end CslibFrontierTests.Crypto.ConcreteSecretSharingDesigns
