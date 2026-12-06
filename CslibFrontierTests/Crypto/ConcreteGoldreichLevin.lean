/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GoldreichLevin.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Checked tests for conditional Goldreich–Levin steps, oracle budgets, and boundaries

Exercises `Cslib.Crypto.GoldreichLevin` conditional hybrid and seeded Goldreich–Levin transfer
steps (including a candidate-list `ListBackedInverter` admission boundary separating non-constant
image-oblivious predictors from exact identity attacks), concrete-to-asymptotic recovery bridges,
closed-form list-decoding oracle budgets and pointwise simultaneous failure bounds, and test-local
identity attacks and essential boundary witnesses.
-/

namespace Cslib.Tests.ConcreteGoldreichLevin

open Cslib Cslib.Crypto Cslib.Crypto.GoldreichLevin Cslib.Probability BitString
  Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Conditional hard-core ideal hybrid and PRG transfer steps -/

/-- Unconditional zero-error concrete unpredictability of `w ↦ w.getLastD false` for the constant
empty function `fun _ => []` at every `0 < m`, lifted to `hardCoreIdeal` via
`indistinguishableWithin_hardCoreIdeal_of_predictor_within`. -/
private theorem test_hardCoreIdeal_constNil_transfer :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval
        (prgRealGame (fun seed => ([] : List Bool) ++ [seed.getLastD false]) D n))
      (fun D n => distinguishingGame (hardCoreIdeal (fun _ => []) n) (D n))
      (fun m (_ : Unit) (_ : Distinguisher) => 0 < m) (fun _ _ => 0) := by
  refine indistinguishableWithin_hardCoreIdeal_of_predictor_within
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

/-- Concrete uniform PRG step on `(id, w ↦ w.headD false)` against distinguishers whose output
ignores the leading bit (`y₁.drop 1 = y₂.drop 1`), instantiated concretely on
`dropHeadDistinguisher`. -/
private theorem test_uniform_head_transfer (n : ℕ) (hn : 0 < n) :
    Game.advantage
      (ProbComp.eval (prgRealGame (fun seed => seed ++ [seed.headD false])
        dropHeadDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1)) (dropHeadDistinguisher n)) = 0 := by
  have hind := indistinguishableWithin_uniform_of_predictor_within (f := id)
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

/-! ### 2. Test-local identity attacks and essential boundary witnesses -/

private def trivialInverter : Inverter := fun _ y => pure y

private theorem isPPT_trivialInverter : IsPPT encBits trivialInverter := by
  unfold trivialInverter
  ppt

private theorem succProbability_inversionGame_id_trivialInverter (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame id trivialInverter n)) = 1 := by
  have heval := eval_inversionGame_of_rightInverse id (fun _ y => y) (fun _ => rfl) n
  unfold trivialInverter
  rw [heval]
  simp [Game.succProbability]

private theorem not_succWithin_inversionGame_id {Resource : Type*}
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r trivialInverter) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m)) Within ε := by
  intro h
  have hle := h n r trivialInverter hadm
  rw [succProbability_inversionGame_id_trivialInverter] at hle
  exact hlt.not_ge hle

private def idParityPredictor : Distinguisher :=
  fun n y => pure (listDot (y.take n) (y.drop n))

private theorem isPPT_idParityPredictor : IsPPT encBool idParityPredictor := by
  unfold idParityPredictor
  ppt

private theorem eval_parityPredictionGame_id_idParityPredictor (n : ℕ) :
    ProbComp.eval (parityPredictionGame id idParityPredictor n) = PMF.pure true := by
  simp only [parityPredictionGame, idParityPredictor, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
    (PMF.bind_const _ _)
  have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun q _ => ?_).trans
    (PMF.bind_const _ _)
  simp [hlen]

private theorem advantage_parityPredictionGame_id_idParityPredictor (n : ℕ) :
    Game.advantage (ProbComp.eval (parityPredictionGame id idParityPredictor n))
      (PMF.uniformOfFintype Bool) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [eval_parityPredictionGame_id_idParityPredictor, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability, PMF.pure_apply_self,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

private theorem not_indistinguishableWithin_parityPrediction_id {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r idParityPredictor) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (parityPredictionGame id P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  intro h
  have hle := h n r idParityPredictor hadm
  rw [advantage_parityPredictionGame_id_idParityPredictor] at hle
  exact hlt.not_ge hle

private def paddedIdDistinguisher : Distinguisher :=
  fun n y => pure (decide (y.drop n == [paddedPredicate (y.take n)]))

private theorem isPPT_paddedIdDistinguisher : IsPPT encBool paddedIdDistinguisher := by
  unfold paddedIdDistinguisher paddedPredicate
  ppt

private theorem paddedFunction_id (seed : List Bool) : paddedFunction id seed = seed := by
  simp [paddedFunction]

private theorem advantage_generator_id_paddedIdDistinguisher (n : ℕ) :
    Game.advantage (ProbComp.eval (prgRealGame (generator id) paddedIdDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1)) (paddedIdDistinguisher n)) = 1 / 2 := by
  have hreal :
      ProbComp.eval (prgRealGame (generator id) paddedIdDistinguisher n) = PMF.pure true := by
    rw [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s hs => ?_).trans
      (PMF.bind_const _ _)
    have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
    simp [generator, paddedFunction_id, paddedIdDistinguisher, ProbComp.eval_pure, hlen]
  have hideal : Game.succProbability
      (distinguishingGame (BitString.uniformList (n + 1)) (paddedIdDistinguisher n)) = 1 / 2 := by
    rw [distinguishingGame_eq_bind, BitString.uniformList_snoc n,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    have hstep : ∀ s ∈ (BitString.uniformList n).support,
        ((PMF.map (fun bit => s ++ [bit]) (PMF.uniformOfFintype Bool)).bind fun word =>
          ProbComp.eval (paddedIdDistinguisher n word)) = PMF.uniformOfFintype Bool := by
      intro s hs
      have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
      rw [PMF.bind_map]
      ext c
      simp only [Function.comp_def, paddedIdDistinguisher, ProbComp.eval_pure, PMF.bind_apply,
        PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
      rw [← hlen, List.take_left, List.drop_left]
      rcases hp : paddedPredicate s with _ | _ <;> cases c <;> simp [hp]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hstep,
      PMF.bind_const]
    apply NNReal.coe_injective
    rw [Game.coe_succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hreal, hideal, Game.coe_succProbability, PMF.pure_apply_self]
  simp
  norm_num

private theorem not_indistinguishableWithin_generator_id {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r paddedIdDistinguisher) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame (generator id) D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + 1)) (D m)) Within ε := by
  intro h
  have hle := h n r paddedIdDistinguisher hadm
  rw [advantage_generator_id_paddedIdDistinguisher] at hle
  exact hlt.not_ge hle

private theorem decode_parity_zero_masks_failure {n : ℕ} (hn : 0 < n) :
    let x : BitString n := fun _ => true
    agreement (fun r => x ⬝ᵥ r) x = 1 ∧
      (decode (fun r => x ⬝ᵥ r) 0).toOuterMeasure
        {list : Finset (BitString n) | x ∉ list} = 1 := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [agreement_eq_probability]
    have hmap : (PMF.uniformOfFintype (BitString n)).map (fun r => (x ⬝ᵥ r) == (x ⬝ᵥ r)) =
        PMF.pure true := by
      rw [show (fun r : BitString n => (x ⬝ᵥ r) == (x ⬝ᵥ r)) = Function.const _ true from
        funext fun _ => by simp]
      exact PMF.map_const (PMF.uniformOfFintype (BitString n)) true
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  · rw [decode, PMF.toOuterMeasure_map_apply]
    have hsub : ∀ masks : Fin 0 → BitString n,
        x ∉ candidates (fun r => x ⬝ᵥ r) masks := by
      intro masks hmem
      rw [candidates, Finset.mem_image] at hmem
      rcases hmem with ⟨g, _, hg⟩
      have hcoord : candidate (fun r => x ⬝ᵥ r) masks g ⟨0, hn⟩ = x ⟨0, hn⟩ :=
        congrFun hg ⟨0, hn⟩
      have hempty : nonemptySubsets 0 = ∅ := by
        ext s
        simp [nonemptySubsets, Subsingleton.elim s ∅]
      have hfalse : candidate (fun r => x ⬝ᵥ r) masks g ⟨0, hn⟩ = false := by
        simp [candidate, hempty, strictMajorityOn]
      rw [hfalse] at hcoord
      simp [x] at hcoord
    have heq : (candidates fun r => x ⬝ᵥ r) ⁻¹' {list : Finset (BitString n) | x ∉ list} =
        Set.univ := Set.eq_univ_of_forall hsub
    rw [heq, PMF.toOuterMeasure_apply]
    simp

private theorem succProbability_listDecodePrunedFailureGame_precision_zero :
    Game.succProbability
      (listDecodePrunedFailureGame (fun _ => 0) (fun _ _ => false) 1) = 1 := by
  classical
  let B : ∀ n, BitString n → Bool := fun _ _ => false
  have hagree : agreement (B 1) (fun _ => false) = 1 := by
    rw [agreement_eq_probability]
    have hconst : (fun r : BitString 1 => (B 1 r) == ((fun _ => false) ⬝ᵥ r)) =
        Function.const _ true := by
      ext r
      simp only [B, dotProduct]
      cases r 0 <;> rfl
    have hmap : (PMF.uniformOfFintype (BitString 1)).map
        (fun r => (B 1 r) == ((fun _ => false) ⬝ᵥ r)) = PMF.pure true := by
      rw [hconst]
      exact PMF.map_const (PMF.uniformOfFintype (BitString 1)) true
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  have hfail : ∀ res : List (List Bool) × Unit,
      ¬ ((∀ x : BitString 1,
          1 / 2 + 1 / ((0 : ℕ) : ℝ) ≤ agreement (B 1) x → List.ofFn x ∈ res.1) ∧
        (∀ x : BitString 1, List.ofFn x ∈ res.1 →
          1 / 2 + 1 / (2 * ((0 : ℕ) : ℝ)) ≤ agreement (B 1) x) ∧
        res.1.Nodup ∧ res.1.length ≤ (0 : ℕ) ^ 2) := by
    rintro res ⟨hcomp, _, _, hlen⟩
    have hmem : List.ofFn (fun _ : Fin 1 => false) ∈ res.1 :=
      hcomp (fun _ => false) (by rw [hagree]; norm_num)
    have hnil : res.1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using hlen))
    rw [hnil] at hmem
    simp at hmem
  have hmap : listDecodePrunedFailureGame (fun _ => 0) B 1 = PMF.pure true := by
    refine Eq.trans ?_ (PMF.map_const
      (ProbOracleComp.runWith (bitStringOracle (B 1)) (oracleListDecodePruned ⟨1, 0⟩) ()) true)
    unfold listDecodePrunedFailureGame
    dsimp only
    congr 1
    exact funext fun res => @decide_eq_true _ (Classical.propDecidable _) (hfail res)
  change Game.succProbability (listDecodePrunedFailureGame (fun _ => 0) B 1) = 1
  rw [hmap]
  simp [Game.succProbability]

/-! ### 3. Candidate-list admission boundary for conditional seeded Goldreich–Levin steps -/

/-- Candidate-list inverter resource class: `I` outputs a fixed target `x` of length `m` with
probability at most the hitting probability of an `x`-independent distribution over candidate lists
of size at most `K`. -/
private def ListBackedInverter (m K : ℕ) (I : Inverter) : Prop :=
  ∃ L : PMF (List (List Bool)),
    (∀ xs ∈ L.support, xs.length ≤ K) ∧
    ∀ x : List Bool, x.length = m →
      (ProbComp.eval (I m x)) x ≤ L.toOuterMeasure {xs | x ∈ xs}

private theorem sum_ofFn_mem_list_le (m : ℕ) (xs : List (List Bool)) :
    (∑ b : BitString m, if List.ofFn b ∈ xs then (1 : ℝ≥0∞) else 0) ≤ (xs.length : ℝ≥0∞) := by
  rw [Finset.sum_boole]
  norm_cast
  have hinj : Set.InjOn (List.ofFn : BitString m → List Bool)
      ↑(Finset.univ.filter fun b : BitString m => List.ofFn b ∈ xs) :=
    fun _ _ _ _ h => List.ofFn_inj.mp h
  have hcard : (Finset.univ.filter fun b : BitString m => List.ofFn b ∈ xs).card =
      ((Finset.univ.filter fun b : BitString m => List.ofFn b ∈ xs).image List.ofFn).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  have hsub : (Finset.univ.filter fun b : BitString m => List.ofFn b ∈ xs).image List.ofFn ⊆
      xs.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hb).2
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le xs)

private theorem succWithin_inversionGame_id_listBacked :
    Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m))
      ListBackedInverter (fun m K => (K : ℝ≥0) / (2 ^ m : ℝ≥0)) := by
  intro m K I ⟨L, hlen, hmem⟩
  have heval : (ProbComp.eval (inversionGame id I m)) true =
      ∑ b : BitString m, ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ *
        (ProbComp.eval (I m (List.ofFn b))) (List.ofFn b) := by
    simp only [inversionGame, inversionExperiment, id_eq, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map,
      PMF.bind_apply, Function.comp_def, PMF.uniformOfFintype_apply, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [tsum_eq_single (List.ofFn b)]
    · simp
    · intro y hy
      simp [PMF.pure_apply, beq_eq_false_iff_ne.mpr hy]
  have hbound : (ProbComp.eval (inversionGame id I m)) true ≤ ((K : ℝ≥0∞) / (2 ^ m : ℝ≥0∞)) := by
    rw [heval]
    calc
      ∑ b : BitString m, ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ *
          (ProbComp.eval (I m (List.ofFn b))) (List.ofFn b)
        ≤ ∑ b : BitString m, ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ *
            L.toOuterMeasure {xs | List.ofFn b ∈ xs} :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hmem (List.ofFn b) List.length_ofFn) zero_le
      _ = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ *
            ∑ b : BitString m, ∑' xs : List (List Bool),
              if List.ofFn b ∈ xs then L xs else 0 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun xs => ?_
          by_cases h : List.ofFn b ∈ xs <;> simp [Set.indicator, h]
      _ = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ *
            ∑' xs : List (List Bool),
              L xs * ∑ b : BitString m, if List.ofFn b ∈ xs then (1 : ℝ≥0∞) else 0 := by
          congr 1
          trans ∑' b : BitString m, ∑' xs : List (List Bool),
              if List.ofFn b ∈ xs then L xs else 0
          · exact (tsum_fintype _).symm
          · rw [tsum_comm]
            refine tsum_congr fun xs => ?_
            rw [tsum_fintype, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : List.ofFn b ∈ xs <;> simp [hb]
      _ ≤ ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ * ∑' xs : List (List Bool), L xs * (K : ℝ≥0∞) := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun xs => ?_) zero_le
          by_cases hxs : L xs = 0
          · simp [hxs]
          · have hle : xs.length ≤ K := hlen xs ((L.mem_support_iff xs).mpr hxs)
            exact mul_le_mul_of_nonneg_left
              ((sum_ofFn_mem_list_le m xs).trans (Nat.cast_le.mpr hle)) zero_le
      _ = (K : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, L.tsum_coe, one_mul, div_eq_mul_inv, mul_comm]
          simp
  rw [Game.succProbability]
  have hne : ((K : ℝ≥0∞) / (2 ^ m : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top K) (by positivity)
  refine (ENNReal.toNNReal_mono hne hbound).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

private theorem map_apply_le_toOuterMeasure_map {α β γ : Type*} (p : PMF α)
    (f : α → β) (h : α → γ) (b : β) (S : Set γ) (himp : ∀ a, f a = b → h a ∈ S) :
    (p.map f) b ≤ (p.map h).toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  exact p.toOuterMeasure.mono fun a ha => himp a ha

private theorem wordInverter_listBacked_of_image_indep {m c d degree : ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool} {g : List Bool → List Bool → Bool}
    (hindep : ∀ image query coins, image.length = m → evaluate (m, image ++ query) coins =
      g query coins) :
    ListBackedInverter m (4 * m * precision degree m ^ 2 + 3)
      (wordInverter id evaluate c d degree) := by
  let baseDist : PMF (Bool × List Bool × List Bool) :=
    (PMF.uniformOfFintype Bool).bind fun flip =>
      (BitString.uniformList (coinBudget c d m m)).bind fun coins =>
        (BitString.uniformList (maskCount m (precision degree m) * m)).map fun masks =>
          (flip, coins, masks)
  let cands : Bool × List Bool × List Bool → List (List Bool) := fun t =>
    wordCandidates (fun query => g query t.2.1 ^^ t.1) m
      (listRows (maskCount m (precision degree m)) m t.2.2)
      (enumList (maskCount m (precision degree m)))
  refine ⟨baseDist.map fun t => List.replicate m false :: cands t, ?_, ?_⟩
  · intro xs hxs
    rw [PMF.mem_support_map_iff] at hxs
    rcases hxs with ⟨t, _, rfl⟩
    simp only [List.length_cons, cands, wordCandidates, List.length_map, length_enumList]
    have hguess := guessCount_maskCount_le m (precision degree m)
    omega
  · intro x hx
    have heval : ProbComp.eval (wordInverter id evaluate c d degree m x) =
        baseDist.map fun t => wordCheckCandidates id m x (cands t) := by
      simp only [wordInverter, wordDecode, baseDist, hx, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, BitString.eval_sampleList, PMF.map, Function.comp_def,
        PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun flip _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun masks _ => ?_
      simp only [cands, hindep x _ coins hx]
    rw [heval]
    refine map_apply_le_toOuterMeasure_map baseDist
      (fun t => wordCheckCandidates id m x (cands t))
      (fun t => List.replicate m false :: cands t) x {xs | x ∈ xs} fun t hEq => ?_
    unfold wordCheckCandidates at hEq
    cases hfind : (cands t).find? (fun candidate => id candidate == x) with
    | none =>
      rw [hfind, Option.getD_none] at hEq
      rw [← hEq]
      exact List.mem_cons_self
    | some cand =>
      rw [hfind, Option.getD_some] at hEq
      subst hEq
      exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)

private def firstQueryBitPred : Distinguisher :=
  fun n y => pure ((y.drop n).headD false)

private def secondHalfFirstBitPred : Distinguisher :=
  fun n y => pure ((y.drop (n / 2)).headD false)

private theorem firstQueryBitPred_seeded (n' : ℕ) (input : List Bool) :
    ProbComp.eval (firstQueryBitPred n' input) =
      (BitString.uniformList
        (0 * ((encProd encUnary encBits (n', input)).length + 1) ^ 0)).map
          (fun _ => (input.drop n').headD false) := by
  simp [firstQueryBitPred, BitString.uniformList_zero]

private theorem padded_secondHalfFirstBitPred_seeded (spare : ℕ) (hspare : spare ≤ 1)
    (n' : ℕ) (input : List Bool) :
    ProbComp.eval (paddedPredictor secondHalfFirstBitPred spare n' input) =
      (BitString.uniformList
        (1 * ((encProd encUnary encBits (n', input)).length + 1) ^ 0)).map
          (fun coins => ((input ++ coins.take spare).drop n').headD false) := by
  have hdiv : (2 * n' + spare) / 2 = n' := by omega
  simp only [paddedPredictor, secondHalfFirstBitPred, hdiv, Nat.pow_zero, Nat.mul_one, pmf_norm,
    BitString.eval_sampleList]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hspare with rfl | rfl
  · simp only [BitString.uniformList_zero, List.take_zero, List.append_nil, PMF.pure_bind]
    exact (PMF.map_const (BitString.uniformList 1) _).symm
  · refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
    have hlen : coins.length = 1 := BitString.length_of_mem_support_uniformList hcoins
    dsimp only [Function.comp_def]
    rw [List.take_of_length_le hlen.le]

private theorem hardCore_secondHalfFirstBitPred_seeded (trial : Bool) (spare : ℕ)
    (hspare : spare ≤ 1) (n' : ℕ) (input : List Bool) :
    ProbComp.eval
        (paddedPredictor (hardCorePredictor secondHalfFirstBitPred trial) spare n' input) =
      (BitString.uniformList
        (1 * ((encProd encUnary encBits (n', input)).length + 1) ^ 0)).map
          (fun coins =>
            if ((input ++ coins.take spare ++ [trial]).drop n').headD false then trial
            else !trial) := by
  have hdiv : (2 * n' + spare) / 2 = n' := by omega
  simp only [paddedPredictor, hardCorePredictor, trialPredictor, secondHalfFirstBitPred, hdiv,
    Nat.pow_zero, Nat.mul_one, pmf_norm, BitString.eval_sampleList]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hspare with rfl | rfl
  · simp only [BitString.uniformList_zero, List.take_zero, List.append_nil, PMF.pure_bind]
    exact (PMF.map_const (BitString.uniformList 1) _).symm
  · refine PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
    have hlen : coins.length = 1 := BitString.length_of_mem_support_uniformList hcoins
    dsimp only [Function.comp_def]
    rw [List.take_of_length_le hlen.le]

private theorem parity_firstQueryBitPred_lt_third :
    Game.advantage (ProbComp.eval (parityPredictionGame id firstQueryBitPred 20))
      (PMF.uniformOfFintype Bool) < 1 / 3 := by
  have hstep := parityPrediction_indistinguishableWithin_of_wordInverter_within (f := id)
    (TargetWithin := fun m (_ : Unit) (A : Distinguisher) => A = firstQueryBitPred)
    succWithin_inversionGame_id_listBacked
    (fun m _ => 4 * m * precision 1 m ^ 2 + 3) (fun _ _ => 1)
    (fun m _ A hA => ⟨0, 0, fun p _ => (p.2.drop p.1).headD false,
      fun n' inp => hA ▸ firstQueryBitPred_seeded n' inp,
      wordInverter_listBacked_of_image_indep (g := fun q _ => q.headD false)
        fun img q _ himg => by simp [himg]⟩)
    20 () firstQueryBitPred rfl
  exact hstep.trans_lt (by norm_num [precision])

private theorem padded_secondHalfFirstBitPred_lt_third (n : ℕ) (hn : n / 2 = 20) :
    Game.advantage
      (ProbComp.eval (predictionGame (paddedFunction id) paddedPredicate secondHalfFirstBitPred n))
      (PMF.uniformOfFintype Bool) < 1 / 3 := by
  have hstep := paddedPrediction_indistinguishableWithin_of_wordInverter_within (f := id)
    (TargetWithin := fun _ (_ : Unit) (A : Distinguisher) => A = secondHalfFirstBitPred)
    succWithin_inversionGame_id_listBacked
    (fun m _ => 4 * (m / 2) * precision 1 (m / 2) ^ 2 + 3) (fun _ _ => 1)
    (fun m _ A hA =>
      ⟨1, 0, fun p coins => ((p.2 ++ coins.take (m % 2)).drop p.1).headD false,
        fun n' inp => hA ▸ padded_secondHalfFirstBitPred_seeded (m % 2) (by omega) n' inp,
        wordInverter_listBacked_of_image_indep
          (g := fun q coins => (q ++ coins.take (m % 2)).headD false)
          fun img q coins himg => by simp [List.append_assoc, himg]⟩)
    n () secondHalfFirstBitPred rfl
  dsimp only at hstep
  rw [hn] at hstep
  exact hstep.trans_lt (by norm_num [precision])

private theorem generator_secondHalfFirstBitPred_lt_third (n : ℕ) (hn : n / 2 = 20) :
    Game.advantage (ProbComp.eval (prgRealGame (generator id) secondHalfFirstBitPred n))
      (distinguishingGame (BitString.uniformList (n + 1)) (secondHalfFirstBitPred n)) < 1 / 3 := by
  have hstep := generator_indistinguishableWithin_of_wordInverter_within (f := id)
    (fun _ => PMF.map_id _)
    (TargetWithin := fun _ (_ : Unit) (D : Distinguisher) => D = secondHalfFirstBitPred)
    succWithin_inversionGame_id_listBacked
    (fun m _ => 4 * (m / 2) * precision 1 (m / 2) ^ 2 + 3) (fun _ _ => 1)
    (fun m _ D trial hD =>
      ⟨1, 0, fun p coins =>
          if ((p.2 ++ coins.take (m % 2) ++ [trial]).drop p.1).headD false then trial else !trial,
        fun n' inp => hD ▸ hardCore_secondHalfFirstBitPred_seeded trial (m % 2) (by omega) n' inp,
        wordInverter_listBacked_of_image_indep
          (g := fun q coins =>
            if (q ++ coins.take (m % 2) ++ [trial]).headD false then trial else !trial)
          fun img q coins himg => by simp [List.append_assoc, himg]⟩)
    n () secondHalfFirstBitPred rfl
  dsimp only at hstep
  rw [hn] at hstep
  exact hstep.trans_lt (by norm_num [precision])

/-- Substantive admission-boundary check for the three conditional seeded Goldreich–Levin transfer
steps against `ListBackedInverter 20 35283` (`deg = 1`, `4 * 20 * 21 ^ 2 + 3 = 35283`):
1. Non-constant image-oblivious predictors (`firstQueryBitPred`, `secondHalfFirstBitPred`) satisfy
   `hrealize` into `ListBackedInverter` and obtain strictly non-trivial concrete bounds `< 1 / 3`
   across parity (`m = 20`), padded prediction (even `n = 40` and odd `n = 41`), and `generator id`
   (even `n = 40` and odd `n = 41`).
2. Crossing the boundary: `idParityPredictor` (at `m = 20`) and `paddedIdDistinguisher` (at
   `n = 40`) achieve exact advantage `1 / 2 > 1 / 3`, proving neither can admit a seeded
   realization whose `wordInverter` lies in `ListBackedInverter 20 35283`. -/
private theorem test_seeded_reductions_listBacked_boundary :
    firstQueryBitPred 1 [false, false] ≠ firstQueryBitPred 1 [false, true] ∧
      secondHalfFirstBitPred 2 [false, false] ≠ secondHalfFirstBitPred 2 [false, true] ∧
      Game.advantage (ProbComp.eval (parityPredictionGame id firstQueryBitPred 20))
        (PMF.uniformOfFintype Bool) < 1 / 3 ∧
      Game.advantage
        (ProbComp.eval (predictionGame (paddedFunction id) paddedPredicate
          secondHalfFirstBitPred 40)) (PMF.uniformOfFintype Bool) < 1 / 3 ∧
      Game.advantage
        (ProbComp.eval (predictionGame (paddedFunction id) paddedPredicate
          secondHalfFirstBitPred 41)) (PMF.uniformOfFintype Bool) < 1 / 3 ∧
      Game.advantage (ProbComp.eval (prgRealGame (generator id) secondHalfFirstBitPred 40))
        (distinguishingGame (BitString.uniformList 41) (secondHalfFirstBitPred 40)) < 1 / 3 ∧
      Game.advantage (ProbComp.eval (prgRealGame (generator id) secondHalfFirstBitPred 41))
        (distinguishingGame (BitString.uniformList 42) (secondHalfFirstBitPred 41)) < 1 / 3 ∧
      (¬ ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
        (∀ n' input, ProbComp.eval (idParityPredictor n' input) =
          (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
            (evaluate (n', input))) ∧
        ListBackedInverter 20 35283 (wordInverter id evaluate c d 1)) ∧
      (¬ ∃ (c d : ℕ) (evaluate : Bool → (ℕ × List Bool) → List Bool → Bool),
        ∀ trial : Bool,
          (∀ n' input, ProbComp.eval
              (paddedPredictor (hardCorePredictor paddedIdDistinguisher trial) 0 n' input) =
            (uniformList (c * ((encProd encUnary encBits (n', input)).length + 1) ^ d)).map
              (evaluate trial (n', input))) ∧
          ListBackedInverter 20 35283 (wordInverter id (evaluate trial) c d 1)) := by
  refine ⟨
    fun h => by
      simpa [firstQueryBitPred, ProbComp.eval_pure] using
        congrArg (fun p => (ProbComp.eval p) true) h,
    fun h => by
      simpa [secondHalfFirstBitPred, ProbComp.eval_pure] using
        congrArg (fun p => (ProbComp.eval p) true) h,
    parity_firstQueryBitPred_lt_third,
    padded_secondHalfFirstBitPred_lt_third 40 rfl,
    padded_secondHalfFirstBitPred_lt_third 41 rfl,
    generator_secondHalfFirstBitPred_lt_third 40 rfl,
    generator_secondHalfFirstBitPred_lt_third 41 rfl, ?_, ?_⟩
  · rintro ⟨c, d, evaluate, hseed, hlist⟩
    have hle := parityPrediction_indistinguishableWithin_of_wordInverter_within (f := id)
      (TargetWithin := fun m (_ : Unit) (A : Distinguisher) => m = 20 ∧ A = idParityPredictor)
      succWithin_inversionGame_id_listBacked (fun _ _ => 35283) (fun _ _ => 1)
      (fun m _ A ⟨hm, hA⟩ => hm ▸ hA ▸ ⟨c, d, evaluate, hseed, hlist⟩)
      20 () idParityPredictor ⟨rfl, rfl⟩
    rw [advantage_parityPredictionGame_id_idParityPredictor] at hle
    have hreal := NNReal.coe_le_coe.mpr hle
    norm_num [precision] at hreal
  · rintro ⟨c, d, evaluate, hboth⟩
    have hle := generator_indistinguishableWithin_of_wordInverter_within (f := id)
      (fun _ => PMF.map_id _)
      (TargetWithin := fun m (_ : Unit) (D : Distinguisher) => m = 40 ∧ D = paddedIdDistinguisher)
      succWithin_inversionGame_id_listBacked (fun _ _ => 35283) (fun _ _ => 1)
      (fun m _ D trial ⟨hm, hD⟩ =>
        hm ▸ hD ▸ ⟨c, d, evaluate trial, (hboth trial).1, (hboth trial).2⟩)
      40 () paddedIdDistinguisher ⟨rfl, rfl⟩
    rw [advantage_generator_id_paddedIdDistinguisher] at hle
    have hreal := NNReal.coe_le_coe.mpr hle
    norm_num [precision] at hreal

/-- Parameterized concrete-to-asymptotic recovery check combining `oneWay_of_succWithin` and
`padded_hardCore_of_succWithin`. -/
private theorem test_asymptotic_recovery {Resource : Type*} {f : List Bool → List Bool}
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

/-! ### 4. Closed-form oracle budgets and pointwise simultaneous failure bounds -/

/-- Closed-form polynomial query budgets and length invariants evaluated at `(n, p) = (4, 2)`:
`4 * (16 * 4 * 2 ^ 4 + 2) = 4104` unpruned queries, and
`4 * (16 * 4 * 2 ^ 4 + 2) + 256 * 4 * 2 ^ 6 + 128 * 2 ^ 2 = 70152` pruned queries. -/
private theorem test_oracle_budgets_concrete :
    (oracleListDecode ⟨4, 2⟩).IsQueryBounded 4104 ∧
      (oracleListDecode ⟨4, 2⟩).QueriesSatisfy (fun req => req.2.length ≤ 4) ∧
      (oracleListDecodePruned ⟨4, 2⟩).IsQueryBounded 70152 ∧
      (oracleListDecodePruned ⟨4, 2⟩).QueriesSatisfy (fun req => req.2.length ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using oracleListDecode_isQueryBounded ⟨4, 2⟩
  · exact oracleListDecode_queriesSatisfy ⟨4, 2⟩
  · simpa using oracleListDecodePruned_isQueryBounded ⟨4, 2⟩
  · exact oracleListDecodePruned_queriesSatisfy ⟨4, 2⟩

/-- Pointwise `1 / 4` and `1 / 2` simultaneous failure bounds instantiated on a concrete Boolean
oracle family at `(n, precision) = (4, 2)`. -/
private theorem test_listDecodeFailure_bounds :
    Game.succProbability (listDecodeFailureGame (fun _ => 2) (fun _ _ => false) 4) ≤ 1 / 4 ∧
      Game.succProbability
        (listDecodePrunedFailureGame (fun _ => 2) (fun _ _ => false) 4) ≤ 1 / 2 :=
  ⟨succProbability_listDecodeFailureGame_le_quarter (fun _ => 2) (fun _ => by decide)
      (fun _ _ => false) 4,
    succProbability_listDecodePrunedFailureGame_le_half (fun _ => 2) (fun _ => by decide)
      (fun _ _ => false) 4⟩

/-! ### 5. Certified concrete attacks and essential boundary witnesses -/

/-- Certified concrete breaks against `id` and `generator id` at concrete parameter `n = 4` and
target budget `ε = 1 / 4`. -/
private theorem test_concrete_attacks :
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
private theorem test_essential_boundary_witnesses :
    (let x : BitString 4 := fun _ => true;
      agreement (fun r => x ⬝ᵥ r) x = 1 ∧
        (decode (fun r => x ⬝ᵥ r) 0).toOuterMeasure
          {list : Finset (BitString 4) | x ∉ list} = 1) ∧
      Game.succProbability (listDecodePrunedFailureGame (fun _ => 0) (fun _ _ => false) 1) = 1 :=
  ⟨decode_parity_zero_masks_failure (n := 4) (by norm_num),
    succProbability_listDecodePrunedFailureGame_precision_zero⟩

end Cslib.Tests.ConcreteGoldreichLevin
