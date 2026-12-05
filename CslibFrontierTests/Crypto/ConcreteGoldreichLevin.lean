/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.GoldreichLevin.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# Checked tests for concrete Goldreich–Levin security, query budgets, and attacks

Exercises `Cslib.Crypto.GoldreichLevin` concrete hard-core and PRG transfers, seeded uniform
Goldreich–Levin inversion-to-prediction/PRG reductions, asymptotic OWF/hard-core recovery,
closed-form list-decoding oracle budgets and simultaneous `Game.SuccWithin` failure bounds, and
concrete attacks and essential boundary witnesses.
-/

namespace Cslib.Tests.ConcreteGoldreichLevin

open Cslib Cslib.Crypto Cslib.Crypto.GoldreichLevin Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete hard-core ideal hybrid and PRG transfers -/

/-- Unconditional zero-error concrete unpredictability of `w ↦ w.getLastD false` for the constant
empty function `fun _ => []` at every `0 < m`, lifted to `hardCoreIdeal` via
`indistinguishableWithin_hardCoreIdeal_of_prediction`. -/
theorem test_hardCoreIdeal_constNil_transfer :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval
        (prgRealGame (fun seed => ([] : List Bool) ++ [seed.getLastD false]) D n))
      (fun D n => distinguishingGame (hardCoreIdeal (fun _ => []) n) (D n))
      (fun m (_ : Unit) (_ : Distinguisher) => 0 < m) (fun _ _ => 0) := by
  refine indistinguishableWithin_hardCoreIdeal_of_prediction
    (SourceWithin := fun m (_ : Unit) (_ : Distinguisher) => 0 < m)
    (TargetWithin := fun m (_ : Unit) (_ : Distinguisher) => 0 < m)
    (ε := fun _ _ => 0) ?_ (fun _ _ => ()) (fun _ _ _ hm => ⟨hm, hm⟩)
  intro m _ P hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [pmf_norm, predictionGame, predictionExperiment, BitString.eval_sampleList,
    BitString.uniformList_snoc k, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hstep : ∀ x ∈ (BitString.uniformList k).support,
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (P (k + 1) [])).bind fun g =>
          PMF.pure (g == (x ++ [b]).getLastD false)) =
      PMF.uniformOfFintype Bool := by
    intro x _
    rw [PMF.bind_comm]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
      fun g _ => ?_).trans (PMF.bind_const _ _)
    ext c
    simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    cases g <;> cases c <;> simp
  rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hstep,
    PMF.bind_const, Game.advantage_self]

private def dropHeadDistinguisher : Distinguisher :=
  fun _ y => pure ((y.drop 1).headD false)

private theorem dropHeadDistinguisher_admissible (m : ℕ) (hm : 0 < m) :
    0 < m ∧ ∀ y₁ y₂ : List Bool, y₁.length = m + 1 → y₂.length = m + 1 →
      y₁.drop 1 = y₂.drop 1 → dropHeadDistinguisher m y₁ = dropHeadDistinguisher m y₂ := by
  refine ⟨hm, fun y₁ y₂ _ _ hdrop => ?_⟩
  simp [dropHeadDistinguisher, hdrop]

private theorem pred_uniform_head_zero :
    Game.IndistinguishableWithin
      (fun P m => ProbComp.eval (predictionGame id (fun w => w.headD false) P m))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun m (_ : Unit) (P : Distinguisher) =>
        0 < m ∧ ∀ x₁ x₂ : List Bool, x₁.length = m → x₂.length = m →
          x₁.drop 1 = x₂.drop 1 → P m x₁ = P m x₂)
      (fun _ _ => 0) := by
  intro m _ P ⟨hm, hP⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [pmf_norm, predictionGame, predictionExperiment, BitString.eval_sampleList,
    BitString.uniformList_succ k, PMF.bind_bind, PMF.bind_map, Function.comp_def, id_eq]
  have hinner : ∀ b ∈ (PMF.uniformOfFintype Bool).support,
      ((BitString.uniformList k).bind fun x =>
        (P (k + 1) (b :: x)).eval.bind fun g => PMF.pure (g == (b :: x).headD false)) =
      (BitString.uniformList k).bind fun rest =>
        (P (k + 1) (false :: rest)).eval.bind fun g => PMF.pure (g == b) := by
    intro b _
    refine PMF.bind_congr_on_support _ _ _ fun rest hrest => ?_
    have hlen : rest.length = k := BitString.length_of_mem_support_uniformList hrest
    rw [congrArg ProbComp.eval
      (hP (b :: rest) (false :: rest) (by simp [hlen]) (by simp [hlen]) rfl)]
    simp
  rw [PMF.bind_congr_on_support _ _ _ hinner, PMF.bind_comm]
  have hswap : ∀ rest ∈ (BitString.uniformList k).support,
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (P (k + 1) (false :: rest)).eval.bind fun g => PMF.pure (g == b)) =
      PMF.uniformOfFintype Bool := by
    intro rest _
    rw [PMF.bind_comm]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
      fun g _ => ?_).trans (PMF.bind_const _ _)
    ext c
    simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    cases g <;> cases c <;> simp
  rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hswap,
    PMF.bind_const, Game.advantage_self]

/-- Concrete uniform PRG transfer on `(id, w ↦ w.headD false)` against distinguishers whose output
ignores the leading bit (`y₁.drop 1 = y₂.drop 1`), instantiated concretely on
`dropHeadDistinguisher`. -/
theorem test_uniform_head_transfer (n : ℕ) (hn : 0 < n) :
    Game.advantage
      (ProbComp.eval (prgRealGame (fun seed => seed ++ [seed.headD false])
        dropHeadDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1)) (dropHeadDistinguisher n)) = 0 := by
  have hind := indistinguishableWithin_uniform_of_prediction (f := id)
    (predicate := fun w => w.headD false)
    (SourceWithin := fun m (_ : Unit) (P : Distinguisher) =>
      0 < m ∧ ∀ x₁ x₂ : List Bool, x₁.length = m → x₂.length = m →
        x₁.drop 1 = x₂.drop 1 → P m x₁ = P m x₂)
    (TargetWithin := fun m (_ : Unit) (D : Distinguisher) =>
      0 < m ∧ ∀ y₁ y₂ : List Bool, y₁.length = m + 1 → y₂.length = m + 1 →
        y₁.drop 1 = y₂.drop 1 → D m y₁ = D m y₂)
    (fun _ => PMF.map_id _) pred_uniform_head_zero
    (fun _ _ => ()) (fun m _ D ⟨hm, hD⟩ => ⟨⟨hm, fun x₁ x₂ hx₁ hx₂ hdrop => by
      simp only [hardCorePredictor]
      have hx₁len : 1 ≤ x₁.length := hx₁ ▸ hm
      have hx₂len : 1 ≤ x₂.length := hx₂ ▸ hm
      have hfun : (fun bit => D m (x₁ ++ [bit])) = (fun bit => D m (x₂ ++ [bit])) :=
        funext fun bit => hD (x₁ ++ [bit]) (x₂ ++ [bit]) (by simp [hx₁]) (by simp [hx₂])
          (by simp [List.drop_append_of_le_length, hx₁len, hx₂len, hdrop])
      rw [hfun]⟩, ⟨hm, fun x₁ x₂ hx₁ hx₂ hdrop => by
      simp only [hardCorePredictor]
      have hx₁len : 1 ≤ x₁.length := hx₁ ▸ hm
      have hx₂len : 1 ≤ x₂.length := hx₂ ▸ hm
      have hfun : (fun bit => D m (x₁ ++ [bit])) = (fun bit => D m (x₂ ++ [bit])) :=
        funext fun bit => hD (x₁ ++ [bit]) (x₂ ++ [bit]) (by simp [hx₁]) (by simp [hx₂])
          (by simp [List.drop_append_of_le_length, hx₁len, hx₂len, hdrop])
      rw [hfun]⟩⟩)
  exact le_antisymm (hind n () dropHeadDistinguisher (dropHeadDistinguisher_admissible n hn))
    zero_le

/-! ### 2. Concrete uniform seeded Goldreich–Levin reductions and asymptotic recovery -/

private def constFalseAdv : Distinguisher := fun _ _ => pure false

private theorem constFalseAdv_seeded (n' : ℕ) (input : List Bool) :
    ProbComp.eval (constFalseAdv n' input) =
      (BitString.uniformList
        (0 * ((encProd encUnary encBits (n', input)).length + 1) ^ 0)).map
          (fun _ => false) := by
  simp [constFalseAdv, BitString.uniformList_zero]

private theorem padded_constFalseAdv_seeded (b n' : ℕ) (input : List Bool) :
    ProbComp.eval (paddedPredictor constFalseAdv b n' input) =
      (BitString.uniformList
        (0 * ((encProd encUnary encBits (n', input)).length + 1) ^ 0)).map
          (fun _ => false) := by
  simp only [paddedPredictor, constFalseAdv, BitString.uniformList_zero, Nat.zero_mul, pmf_norm]
  exact PMF.map_const _ false

private theorem hardCore_constFalseAdv_seeded (trial : Bool) (b n' : ℕ) (input : List Bool) :
    ProbComp.eval (paddedPredictor (hardCorePredictor constFalseAdv trial) b n' input) =
      (BitString.uniformList
        (0 * ((encProd encUnary encBits (n', input)).length + 1) ^ 0)).map
          (fun _ => !trial) := by
  simp only [paddedPredictor, hardCorePredictor, trialPredictor, constFalseAdv,
    BitString.uniformList_zero, Nat.zero_mul, pmf_norm]
  simp [PMF.bind_const]

/-- End-to-end concrete checks instantiating
`parityPrediction_indistinguishableWithin_of_inversion`,
`paddedPrediction_indistinguishableWithin_of_inversion`, and
`generator_indistinguishableWithin_of_inversion` against `id` on concrete seeded adversary
`constFalseAdv` (with trivial inversion error `1`). -/
theorem test_seeded_reductions_concrete (n : ℕ) :
    Game.advantage (ProbComp.eval (parityPredictionGame id constFalseAdv n))
        (PMF.uniformOfFintype Bool) ≤ 8 + 1 / (precision 1 n : ℝ≥0) ∧
      Game.advantage
        (ProbComp.eval (predictionGame (paddedFunction id) paddedPredicate constFalseAdv n))
        (PMF.uniformOfFintype Bool) ≤ 8 + 1 / (precision 1 (n / 2) : ℝ≥0) ∧
      Game.advantage (ProbComp.eval (prgRealGame (generator id) constFalseAdv n))
        (distinguishingGame (BitString.uniformList (n + 1)) (constFalseAdv n)) ≤
        8 + 1 / (precision 1 (n / 2) : ℝ≥0) := by
  let InvWithin : ℕ → Unit → Inverter → Prop := fun _ _ _ => True
  let PredWithin : ℕ → Unit → Distinguisher → Prop := fun _ _ A => A = constFalseAdv
  have hinv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m))
      InvWithin (fun _ _ => 1) := fun _ _ I _ => Game.succProbability_le_one _
  have hparity := parityPrediction_indistinguishableWithin_of_inversion (f := id)
    (TargetWithin := PredWithin) hinv (fun _ r => r) (fun _ _ => 1)
    (fun m _ A hA => ⟨0, 0, fun _ _ => false, fun n' inp => by
      subst hA
      exact constFalseAdv_seeded n' inp, trivial⟩) n () constFalseAdv rfl
  have hpadded := paddedPrediction_indistinguishableWithin_of_inversion (f := id)
    (TargetWithin := PredWithin) hinv (fun _ r => r) (fun _ _ => 1)
    (fun m _ A hA => ⟨0, 0, fun _ _ => false, fun n' inp => by
      subst hA
      exact padded_constFalseAdv_seeded (m % 2) n' inp, trivial⟩) n () constFalseAdv rfl
  have hgen := generator_indistinguishableWithin_of_inversion (f := id)
    (fun _ => PMF.map_id _) (TargetWithin := PredWithin) hinv (fun _ r => r) (fun _ _ => 1)
    (fun m _ D trial hD => ⟨0, 0, fun _ _ => !trial, fun n' inp => by
      subst hD
      exact hardCore_constFalseAdv_seeded trial (m % 2) n' inp, trivial⟩) n () constFalseAdv rfl
  exact ⟨by simpa using hparity, by simpa using hpadded, by simpa using hgen⟩

/-- Parameterized concrete-to-asymptotic recovery check combining `oneWay_of_succWithin` and
`padded_hardCore_of_succWithin`. -/
theorem test_asymptotic_recovery {Resource : Type*} {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {Within : ℕ → Resource → Inverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n)) Within ε)
    (hsched : ∀ I : Inverter, IsPPT encBits I →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) I)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    OneWay f ∧ HardCore (paddedFunction f) paddedPredicate :=
  ⟨oneWay_of_succWithin hf PolyResource hinv hsched hneg,
    padded_hardCore_of_succWithin hf PolyResource hinv hsched hneg⟩

/-! ### 3. Closed-form oracle budgets and simultaneous `Game.SuccWithin` bounds -/

/-- Closed-form polynomial query budgets and length invariants evaluated at `(n, p) = (4, 2)`:
`4 * (16 * 4 * 2 ^ 4 + 2) = 4104` unpruned queries, and
`4 * (16 * 4 * 2 ^ 4 + 2) + 256 * 4 * 2 ^ 6 + 128 * 2 ^ 2 = 70152` pruned queries. -/
theorem test_oracle_budgets_concrete :
    (oracleListDecode ⟨4, 2⟩).IsQueryBounded 4104 ∧
      (oracleListDecode ⟨4, 2⟩).QueriesSatisfy (fun req => req.2.length ≤ 4) ∧
      (oracleListDecodePruned ⟨4, 2⟩).IsQueryBounded 70152 ∧
      (oracleListDecodePruned ⟨4, 2⟩).QueriesSatisfy (fun req => req.2.length ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using oracleListDecode_isQueryBounded ⟨4, 2⟩
  · exact oracleListDecode_queriesSatisfy ⟨4, 2⟩
  · simpa using oracleListDecodePruned_isQueryBounded ⟨4, 2⟩
  · exact oracleListDecodePruned_queriesSatisfy ⟨4, 2⟩

/-- Concrete `1 / 4` and `1 / 2` simultaneous `Game.SuccWithin` failure bounds instantiated on a
concrete Boolean oracle family at `(n, precision) = (4, 2)`. -/
theorem test_listDecodeFailure_succWithin :
    Game.succProbability (listDecodeFailureGame (fun _ => 2) (fun _ _ => false) 4) ≤ 1 / 4 ∧
      Game.succProbability
        (listDecodePrunedFailureGame (fun _ => 2) (fun _ _ => false) 4) ≤ 1 / 2 := by
  have h1 := listDecodeFailure_succWithin (fun _ => 2) (fun _ => by decide)
    (fun _ (_ : Unit) _ => True) 4 () (fun _ _ => false) trivial
  have h2 := listDecodePrunedFailure_succWithin (fun _ => 2) (fun _ => by decide)
    (fun _ (_ : Unit) _ => True) 4 () (fun _ _ => false) trivial
  exact ⟨h1, h2⟩

/-! ### 4. Sharpness, concrete attacks, and essential boundary witnesses -/

/-- Certified concrete breaks against `id` and `generator id` at concrete parameter `n = 4` and
target budget `ε = 1 / 4`. -/
theorem test_concrete_attacks :
    IsPPT encBits trivialInverter ∧
      IsPPT encBool idParityPredictor ∧
      IsPPT encBool paddedIdDistinguisher ∧
      ¬ Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m))
          (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) ∧
      ¬ Game.IndistinguishableWithin
          (fun P m => ProbComp.eval (parityPredictionGame id P m))
          (fun _ _ => PMF.uniformOfFintype Bool) (fun _ (_ : Unit) _ => True)
          (fun _ _ => 1 / 4) ∧
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval (prgRealGame (generator id) D m))
          (fun D m => distinguishingGame (BitString.uniformList (m + 1)) (D m))
          (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) := by
  refine ⟨isPPT_trivialInverter, isPPT_idParityPredictor, isPPT_paddedIdDistinguisher,
    not_succWithin_inversionGame_id _ _ 4 () trivial (by norm_num),
    not_indistinguishableWithin_parityPrediction_id _ _ 4 () trivial (by norm_num),
    not_indistinguishableWithin_generator_id _ _ 4 () trivial (by norm_num)⟩

/-- Essential boundary witnesses: `k = 0` in `decode` misses the all-ones string `x` with
probability `1` despite agreement `1`, and `precision = 0` causes `listDecodePrunedFailureGame` to
fail with probability `1`. -/
theorem test_essential_boundary_witnesses :
    (let x : BitString 4 := fun _ => true;
      agreement (fun r => x ⬝ᵥ r) x = 1 ∧
        (decode (fun r => x ⬝ᵥ r) 0).toOuterMeasure
          {list : Finset (BitString 4) | x ∉ list} = 1) ∧
      Game.succProbability (listDecodePrunedFailureGame (fun _ => 0) (fun _ _ => false) 1) = 1 :=
  ⟨decode_parity_zero_masks_failure (n := 4) (by norm_num),
    succProbability_listDecodePrunedFailureGame_precision_zero⟩

end Cslib.Tests.ConcreteGoldreichLevin
