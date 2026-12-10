/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchangeConcrete
import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Security and Key-Leakage Tests for `fke`

Standalone client checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyExchangeConcrete.lean`:

1. **Non-vacuous `fkeAgree` runs & boundary fault witnesses:**
   - Honest run (`C = ∅`) under `BitString.uniformBits`: for every initial state in the support of
     `(fkeAgree BitString.uniformBits fixedLenDom).init κ ∅`, `.deliver 0`, `.deliver 1`, and
     polling parties `0` and `1` via `KeAgreeState.input` deliver matching `some k` outputs with
     `k.length = κ`, `firstKey = some k`, and `bad = false`.
   - Corrupted run (`external = true`) rejecting invalid `dom` `setKey []` and accepting valid
     `dom` `setKey [false, true]` at `κ = 2` (`bad = false`).
   - Boundary non-vacuity checks witnessing both fault clauses of `KeAgreeState.input` flipping
     `bad` from `false` to `true`: `mismatch` (conflicting delivered key with `external = false`)
     and `badDom` (corrupted-mode key failing `fixedLenDom` with `firstKey = none`).
2. **Concrete guessing bound (`< 1` regime) under `BitString.uniformBits`:**
   - `fkeChallenge_guess_succWithin` giving `Game.SuccWithin ... Game.WithinQueries` with
     `(2 ^ κ)⁻¹`, paired with exact `keConstGuessAttack` checks in the sub-unit `< 1` regime at
     `κ = 1` (`(2 : ℝ≥0)⁻¹ < 1`) and `κ = 2` (`(4 : ℝ≥0)⁻¹ < 1`).
3. **Sharpness & leaky-backdoor breaks (`1`-query attacks):**
   - `keConstGuessAttack` (`1` query) achieves `(4 : ℝ≥0)⁻¹` at `κ = 2`, refuting every
     `ε < (4 : ℝ≥0)⁻¹` under `Game.WithinQueries` via `Game.SuccWithin.not_of_lt`.
   - `keLeakyGuessAttack` (`1` query) achieves exact `1`, refuting `1 / 2` under
     `Game.WithinQueries` via `Game.SuccWithin.not_of_lt`.
   - `keLeakyChallengeAttack` (`1` query) gives exact advantage `0` at `κ = 0` and exact `3 / 4` at
     `κ = 2`, refuting `1 / 2` via `Game.IndistinguishableWithin.not_of_lt` under any `Within`
     admitting `keLeakyChallengeAttack` at `κ = 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcKeyExchange

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private def fixedLenDom : ℕ → List Bool → Bool :=
  fun κ k => k.length == κ

private theorem uniformBits_le_inv_two_pow (κ : ℕ) (k : List Bool) :
    (BitString.uniformBits κ).eval k ≤ (((2 : ℝ≥0) ^ κ)⁻¹ : ℝ≥0) := by
  rw [BitString.eval_uniformBits]
  simpa [one_div, ENNReal.coe_inv (pow_ne_zero κ (by norm_num : (2 : ℝ≥0) ≠ 0))] using
    BitString.uniformList_apply_le κ k

private theorem uniformList_eval_of_length {κ : ℕ} {k : List Bool} (hk : k.length = κ) :
    BitString.uniformList κ k = ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  have hcard :
      (Finset.univ.filter fun r : Fin κ → Bool => List.ofFn r = k).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨k.get ∘ Fin.cast hk.symm, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        apply List.ext_getElem (by simp [hk])
        intro i _ _
        simp⟩, fun r hr => ?_⟩⟩
    have hof := (Finset.mem_filter.1 hr).2
    ext i
    have := congrArg (fun l : List Bool => l[i.val]?) hof
    simpa [hk] using this
  have happly := BitString.uniformList_map_apply id κ k
  simpa only [PMF.map_id, id_eq, hcard, Nat.cast_one, one_div] using happly

private theorem inv_two_pow_ennreal_toNNReal (κ : ℕ) :
    (((2 : ℝ≥0∞) ^ κ)⁻¹).toNNReal = ((2 : ℝ≥0) ^ κ)⁻¹ := by
  have hpow : ((2 : ℝ≥0∞) ^ κ)⁻¹ = ((((2 : ℝ≥0) ^ κ)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (pow_ne_zero κ (by norm_num : (2 : ℝ≥0) ≠ 0))]
    simp
  rw [hpow, ENNReal.toNNReal_coe]

private theorem uniformBits_eval_toNNReal_of_length {κ : ℕ} {k : List Bool} (hk : k.length = κ) :
    ((BitString.uniformBits κ).eval k).toNNReal = ((2 : ℝ≥0) ^ κ)⁻¹ := by
  rw [BitString.eval_uniformBits, uniformList_eval_of_length hk, inv_two_pow_ennreal_toNNReal]

private theorem uniformBits_self_collision (κ : ℕ) :
    (∑' k : List Bool,
        (BitString.uniformBits κ).eval k * (BitString.uniformBits κ).eval k).toNNReal =
      ((2 : ℝ≥0) ^ κ)⁻¹ := by
  rw [BitString.eval_uniformBits]
  have hterm : ∀ k : List Bool,
      BitString.uniformList κ k * BitString.uniformList κ k =
        ((2 : ℝ≥0∞) ^ κ)⁻¹ * BitString.uniformList κ k := by
    intro k
    by_cases hmem : k ∈ (BitString.uniformList κ).support
    · have hlen : k.length = κ := BitString.length_of_mem_support_uniformList hmem
      rw [uniformList_eval_of_length hlen, mul_comm]
    · have hzero : BitString.uniformList κ k = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hmem)
      simp [hzero]
  simp_rw [hterm, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  exact inv_two_pow_ennreal_toNNReal κ

/-! ### 1. Non-vacuous `fkeAgree` runs & boundary fault witnesses -/

example (κ : ℕ) {s₀ : KeAgreeState}
    (hs₀ : s₀ ∈ ((fkeAgree BitString.uniformBits fixedLenDom).init κ ∅).eval.support) :
    let s₁ := (KeAgreeState.backdoor fixedLenDom (.deliver 0) s₀).2
    let s₂ := (KeAgreeState.backdoor fixedLenDom (.deliver 1) s₁).2
    let p₀ := KeAgreeState.input fixedLenDom 0 s₂
    let p₁ := KeAgreeState.input fixedLenDom 1 p₀.2
    ∃ k : List Bool, p₀.1 = some k ∧ p₁.1 = some k ∧ k.length = κ ∧
      p₁.2.firstKey = some k ∧ p₁.2.bad = false := by
  dsimp only [fkeAgree, fke] at hs₀
  simp only [↓reduceIte, ProbComp.eval_map, BitString.eval_uniformBits] at hs₀
  erw [PMF.mem_support_map_iff] at hs₀
  obtain ⟨ke, hke, rfl⟩ := hs₀
  erw [PMF.mem_support_map_iff] at hke
  obtain ⟨k, hk, rfl⟩ := hke
  exact ⟨k, rfl, rfl, BitString.length_of_mem_support_uniformList hk, rfl, by
    simp [KeAgreeState.input, KeAgreeState.backdoor, KeState.input, KeState.backdoor,
      KeState.setReq, KeState.setOut, KeState.out]⟩

example :
    ((KeAgreeState.backdoor fixedLenDom (.setKey [])
        { ke := { secParam := 2, external := true, key := none } }).2.ke.key = none) ∧
    ((KeAgreeState.input fixedLenDom 1
        (KeAgreeState.backdoor fixedLenDom (.deliver 1)
          (KeAgreeState.backdoor fixedLenDom (.setKey [false, true])
            { ke := { secParam := 2, external := true, key := none } }).2).2).1 =
      some [false, true]) ∧
    ((KeAgreeState.input fixedLenDom 1
        (KeAgreeState.backdoor fixedLenDom (.deliver 1)
          (KeAgreeState.backdoor fixedLenDom (.setKey [false, true])
            { ke := { secParam := 2, external := true, key := none } }).2).2).2.bad =
      false) ∧
    -- Boundary check: `mismatch` clause flips `bad` from `false` to `true` (`external = false`).
    ((KeAgreeState.input fixedLenDom 1
        { ke := { secParam := 2, external := false, key := some [true, false], out1 := true },
          firstKey := some [false, true], bad := false }).1 = some [true, false]) ∧
    ((KeAgreeState.input fixedLenDom 1
        { ke := { secParam := 2, external := false, key := some [true, false], out1 := true },
          firstKey := some [false, true], bad := false }).2.bad = true) ∧
    -- Boundary check: `badDom` clause flips `bad` from `false` to `true` (`firstKey = none`).
    ((KeAgreeState.input fixedLenDom 0
        { ke := { secParam := 2, external := true, key := some [], out0 := true },
          firstKey := none, bad := false }).1 = some []) ∧
    ((KeAgreeState.input fixedLenDom 0
        { ke := { secParam := 2, external := true, key := some [], out0 := true },
          firstKey := none, bad := false }).2.bad = true) := by
  decide

/-! ### 2. Concrete guessing bound (`< 1` regime) under `BitString.uniformBits` -/

private theorem uniformBits_guess_bound :
    Game.SuccWithin (keGuessGame BitString.uniformBits (KeState.backdoor fixedLenDom)
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun κ (_ : ℕ) => ((2 : ℝ≥0) ^ κ)⁻¹) :=
  fkeChallenge_guess_succWithin BitString.uniformBits fixedLenDom (dummyAdversary 2 _ _) []
    Game.WithinQueries (fun κ => ((2 : ℝ≥0) ^ κ)⁻¹) uniformBits_le_inv_two_pow

example :
    Game.succProbability (keGuessGame BitString.uniformBits (KeState.backdoor fixedLenDom)
      (dummyAdversary 2 _ _) [] (keConstGuessAttack [false]) 1) = (2 : ℝ≥0)⁻¹ ∧
    Game.succProbability (keGuessGame BitString.uniformBits (KeState.backdoor fixedLenDom)
      (dummyAdversary 2 _ _) [] (keConstGuessAttack [false]) 1) < (1 : ℝ≥0) ∧
    Game.succProbability (keGuessGame BitString.uniformBits (KeState.backdoor fixedLenDom)
      (dummyAdversary 2 _ _) [] (keConstGuessAttack [false, true]) 2) = (4 : ℝ≥0)⁻¹ ∧
    Game.succProbability (keGuessGame BitString.uniformBits (KeState.backdoor fixedLenDom)
      (dummyAdversary 2 _ _) [] (keConstGuessAttack [false, true]) 2) < (1 : ℝ≥0) := by
  refine ⟨?_,
    lt_of_le_of_lt (uniformBits_guess_bound 1 1 (keConstGuessAttack [false])
      (keConstGuessAttack_isQueryBounded [false] 1 [])) (by norm_num),
    ?_,
    lt_of_le_of_lt (uniformBits_guess_bound 2 1 (keConstGuessAttack [false, true])
      (keConstGuessAttack_isQueryBounded [false, true] 2 [])) (by norm_num)⟩
  · rw [succProbability_keConstGuessAttack_eq,
      uniformBits_eval_toNNReal_of_length (κ := 1) (k := [false]) rfl]
    norm_num
  · rw [succProbability_keConstGuessAttack_eq,
      uniformBits_eval_toNNReal_of_length (κ := 2) (k := [false, true]) rfl]
    norm_num

/-! ### 3. Sharpness & leaky `.status` backdoor breaks (`1`-query attacks) -/

example {ε : ℝ≥0} (hε : ε < (4 : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (keGuessGame BitString.uniformBits (KeState.backdoor fixedLenDom)
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) :=
  Game.SuccWithin.not_of_lt 2 1 (keConstGuessAttack [false, false])
    (keConstGuessAttack_isQueryBounded [false, false] 2 [])
    (by
      rw [succProbability_keConstGuessAttack_eq,
        uniformBits_eval_toNNReal_of_length (κ := 2) (k := [false, false]) rfl]
      exact hε.trans_eq (by norm_num))

example :
    ¬ Game.SuccWithin (keGuessGame BitString.uniformBits (keLeakyBackdoor fixedLenDom)
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.SuccWithin.not_of_lt 2 1 keLeakyGuessAttack (keLeakyGuessAttack_isQueryBounded 2 [])
    (lt_of_lt_of_eq (by norm_num)
      (succProbability_keLeakyGuessAttack_eq_one BitString.uniformBits fixedLenDom [] 2).symm)

example :
    Game.advantage
      (keChallengeGame BitString.uniformBits (keLeakyBackdoor fixedLenDom) false
        (dummyAdversary 2 _ _) [] keLeakyChallengeAttack 0)
      (keChallengeGame BitString.uniformBits (keLeakyBackdoor fixedLenDom) true
        (dummyAdversary 2 _ _) [] keLeakyChallengeAttack 0) = 0 ∧
    Game.advantage
      (keChallengeGame BitString.uniformBits (keLeakyBackdoor fixedLenDom) false
        (dummyAdversary 2 _ _) [] keLeakyChallengeAttack 2)
      (keChallengeGame BitString.uniformBits (keLeakyBackdoor fixedLenDom) true
        (dummyAdversary 2 _ _) [] keLeakyChallengeAttack 2) = (3 / 4 : ℝ≥0) := by
  refine ⟨?_, ?_⟩
  · rw [advantage_keLeakyChallengeAttack_eq, uniformBits_self_collision 0]
    norm_num
  · rw [advantage_keLeakyChallengeAttack_eq, uniformBits_self_collision 2]
    exact (eq_tsub_of_add_eq (by norm_num : (3 / 4 : ℝ≥0) + ((2 : ℝ≥0) ^ 2)⁻¹ = 1)).symm

example {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → List Bool →
        ProbOracleComp (execSpec 2 Unit Unit (RoutedNetQ 2 Unit KeBackdoor)
          (RoutedNetR Unit (Option (List Bool) × (Bool × Bool)))) Bool) → Prop)
    (r : Resource) (hw : Within 2 r keLeakyChallengeAttack) :
    ¬ Game.IndistinguishableWithin
      (keChallengeGame BitString.uniformBits (keLeakyBackdoor fixedLenDom) false
        (dummyAdversary 2 _ _) [])
      (keChallengeGame BitString.uniformBits (keLeakyBackdoor fixedLenDom) true
        (dummyAdversary 2 _ _) [])
      Within (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 2 r keLeakyChallengeAttack hw (by
    rw [advantage_keLeakyChallengeAttack_eq, uniformBits_self_collision 2, lt_tsub_iff_right]
    norm_num)

end CslibFrontierTests.Crypto.ConcreteUcKeyExchange
