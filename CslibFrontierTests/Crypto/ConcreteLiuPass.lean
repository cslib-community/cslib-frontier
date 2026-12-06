/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
import CslibFrontier.Crypto.Computational.OneWay.LiuPass.Concrete
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum

/-!
# Tests for concrete Liu–Pass bounds and boundary breaks

External-`module` tests (without `import all`) covering:

1. Behavioral `Within` witnesses and exact `= 1` boundary breaks (`maxComplexity n ≤ g n` and
   degenerate clock `t n = 0` directly on `liuPassCore`).
2. Direct unfolding of all five exposed concrete definitions (`kolmogorovExactGame`,
   `kolmogorovOneSidedGame`, `kolmogorovApproxGame`, `liuPassInverterHeuristic`, and
   `kolmogorovThresholdGame`) to discharge `hK`, `hwithin`, and `hadv`.
3. An unconditional concrete expanding-generator instantiation of
   `kolmogorovOneSided_succWithin_of_generator_within`, plus a non-vacuous `CondEPPRG`
   instantiation verifying all hypotheses of `mildlyHardOnAverage_of_concrete_generator_within`
   hold simultaneously without contradiction.
4. Direct composition of `mildlyHardOnAverage_of_kolmogorovExact_succWithin`,
   `mildlyHardOnAverageToOneSidedApprox_of_kolmogorovOneSided_succWithin`, and
   `Cslib.Crypto.weakOneWay_reindex_liuPassCore`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLiuPass

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Filter Turing.MultiTapeTM
open scoped NNReal ENNReal

private def WithinConstZero (n r : ℕ) (H : List Bool → ProbComp ℕ) : Prop :=
  (∀ x : List Bool, x.length = n → ProbComp.eval (H x) = PMF.pure 0) ∧ 1 ≤ r

private def WithinZeroDecoder (n r : ℕ) (A : Inverter) : Prop :=
  (∀ w : List Bool, ProbComp.eval (A n w) =
    PMF.pure (BitString.binaryWord (LiuPassConverse.lenWidth n)
      (Cslib.Encoding.undelimit w).length)) ∧
  1 ≤ r

private theorem kolmogorov_largeWindow_behavioral_break_test :
    WithinConstZero 2 1 constZeroHeuristic ∧
    ¬ WithinConstZero 2 1 (fun _ => pure 1) ∧
    (Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (Game.succProbability (kolmogorovApproxGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (¬ Game.SuccWithin (kolmogorovOneSidedGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      WithinConstZero (fun _ _ => (3 / 4 : ℝ≥0))) ∧
    (¬ Game.SuccWithin (kolmogorovApproxGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      WithinConstZero (fun _ _ => (3 / 4 : ℝ≥0))) := by
  have hadm : WithinConstZero 2 1 constZeroHeuristic :=
    ⟨fun _ _ => by simp [constZeroHeuristic], le_rfl⟩
  have hrej : ¬ WithinConstZero 2 1 (fun _ => pure 1) := by
    rintro ⟨h, -⟩
    have h0 := congrFun (congrArg DFunLike.coe (h [false, false] rfl)) 1
    simp at h0
  refine ⟨hadm, hrej,
    succProbability_kolmogorovOneSided_largeWindow_eq_one (by omega) le_rfl,
    succProbability_kolmogorovApprox_largeWindow_eq_one (by omega) le_rfl,
    not_kolmogorovOneSided_largeWindow_succWithin (by omega) le_rfl hadm (by norm_num),
    not_kolmogorovApprox_largeWindow_succWithin (by omega) le_rfl hadm (by norm_num)⟩

private theorem liuPassCore_zeroTime_behavioral_break_test :
    WithinZeroDecoder 2 1 liuPassZeroTimeInverter ∧
    ¬ WithinZeroDecoder 2 1 (fun _ _ => pure []) ∧
    (Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame
      LiuPassConverse.inputSchedule (LiuPassConverse.liuPassCore fun _ => 0)
      liuPassZeroTimeInverter 2)) = 1) ∧
    (¬ Game.SuccWithin
      (fun A m => ProbComp.eval (OneWayReindex.familyInversionGame
        LiuPassConverse.inputSchedule (LiuPassConverse.liuPassCore fun _ => 0) A m))
      WithinZeroDecoder (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have hadm : WithinZeroDecoder 2 1 liuPassZeroTimeInverter :=
    ⟨fun _ => by simp [liuPassZeroTimeInverter], le_rfl⟩
  have hrej : ¬ WithinZeroDecoder 2 1 (fun _ _ => pure []) := by
    rintro ⟨h, -⟩
    have h0 : BitString.binaryWord (LiuPassConverse.lenWidth 2) 0 = [] := by
      simpa using congrFun (congrArg DFunLike.coe (h [])) []
    have hlen := congrArg List.length h0
    rw [BitString.length_binaryWord (pow_pos (by norm_num) _), List.length_nil] at hlen
    dsimp [LiuPassConverse.lenWidth] at hlen
    omega
  refine ⟨hadm, hrej,
    succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one (n := 2) rfl,
    not_familyInversion_liuPassCore_zeroTime_succWithin (n := 2) rfl hadm (by norm_num)⟩

/-! ### External-`module` unfolding tests for the five exposed definitions -/

private def WithinOverMax (n r : ℕ) (H : List Bool → ProbComp ℕ) : Prop :=
  (∀ x : List Bool, x.length = n →
    ProbComp.eval (H x) = PMF.pure (LiuPassConverse.maxComplexity n + 1)) ∧ 1 ≤ r

private theorem kolmogorov_games_unfold_succWithin_test :
    Game.SuccWithin (kolmogorovExactGame (fun m => m + 1)) WithinOverMax (fun _ _ => 0) ∧
    Game.SuccWithin (kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 0))
      WithinOverMax (fun _ _ => 0) ∧
    Game.SuccWithin (kolmogorovApproxGame (fun m => m + 1) (fun _ => 0))
      WithinOverMax (fun _ _ => 0) := by
  have hex : Game.SuccWithin (kolmogorovExactGame (fun m => m + 1))
      WithinOverMax (fun _ _ => 0) := by
    intro n r H ⟨hH, _⟩
    have hpure : kolmogorovExactGame (fun m => m + 1) H n = PMF.pure false := by
      rw [kolmogorovExactGame]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
        (PMF.bind_const _ _)
      have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
      have hle := Kolmogorov.timeBoundedNat_le_length_add (t := fun m => m + 1)
        (by rw [hlen])
      rw [hlen] at hle
      have hne : LiuPassConverse.maxComplexity n + 1 ≠
          Kolmogorov.timeBoundedNat (fun m => m + 1) x := by
        dsimp [LiuPassConverse.maxComplexity] at *; omega
      simp [hH x hlen, hne]
    simp [hpure, Game.succProbability]
  have hone : Game.SuccWithin (kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 0))
      WithinOverMax (fun _ _ => 0) := by
    intro n r H ⟨hH, _⟩
    have hpure : kolmogorovOneSidedGame (fun m => m + 1) (fun _ => 0) H n = PMF.pure false := by
      rw [kolmogorovOneSidedGame]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
        (PMF.bind_const _ _)
      have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
      have hle := Kolmogorov.timeBoundedNat_le_length_add (t := fun m => m + 1)
        (by rw [hlen])
      rw [hlen] at hle
      have hgt : ¬ LiuPassConverse.maxComplexity n + 1 ≤
          Kolmogorov.timeBoundedNat (fun m => m + 1) x := by
        dsimp [LiuPassConverse.maxComplexity] at *; omega
      simp [hH x hlen, hgt]
    simp [hpure, Game.succProbability]
  have happ : Game.SuccWithin (kolmogorovApproxGame (fun m => m + 1) (fun _ => 0))
      WithinOverMax (fun _ _ => 0) := by
    intro n r H ⟨hH, _⟩
    have hpure : kolmogorovApproxGame (fun m => m + 1) (fun _ => 0) H n = PMF.pure false := by
      rw [kolmogorovApproxGame]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
        (PMF.bind_const _ _)
      have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
      have hle := Kolmogorov.timeBoundedNat_le_length_add (t := fun m => m + 1)
        (by rw [hlen])
      rw [hlen] at hle
      have hgt : Nat.dist (LiuPassConverse.maxComplexity n + 1)
          (Kolmogorov.timeBoundedNat (fun m => m + 1) x) ≠ 0 := by
        dsimp [LiuPassConverse.maxComplexity, Nat.dist] at *; omega
      simp [hH x hlen, hgt]
    simp [hpure, Game.succProbability]
  exact ⟨hex, hone, happ⟩

private theorem liuPassCore_unfold_hwithin_test :
    let WithinInv : ℕ → ℕ → Inverter → Prop := fun n r A =>
      (∀ w : List Bool, ProbComp.eval (A n w) = PMF.pure []) ∧ 1 ≤ r
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (OneWayReindex.familyInversionGame LiuPassConverse.inputSchedule
          (LiuPassConverse.liuPassCore (fun m => m + 1)) A n))
      WithinInv (fun _ _ => 1) := by
  intro WithinInv
  let WithinK : ℕ → ℕ → (List Bool → ProbComp ℕ) → Prop := fun _ r H =>
    (∃ coins evalA, H = liuPassInverterHeuristic (fun m => m + 1) coins evalA) ∧ 1 ≤ r
  have hK : Game.SuccWithin (kolmogorovExactGame (fun m => m + 1))
      WithinK (fun _ _ => 1 - 0) := fun n _ H _ => by
    simpa only [tsub_zero] using
      Game.succProbability_le_one (kolmogorovExactGame (fun m => m + 1) H n)
  have hwithin : ∀ n r A, WithinInv n r A →
      ∃ coins, ∃ evalA : (ℕ × List Bool) → List Bool → List Bool,
        (∀ i ≤ LiuPassConverse.maxComplexity n, ∀ y : List Bool, y.length = n →
          ProbComp.eval (A n (LiuPassConverse.targetImage i y)) =
            (BitString.uniformList (coins n)).map (evalA (n, LiuPassConverse.targetImage i y))) ∧
        WithinK n r (liuPassInverterHeuristic (fun m => m + 1) coins evalA) := by
    intro n r A ⟨hA, hr⟩
    refine ⟨fun _ => 0, fun _ _ => [], fun i _ y _ => ?_, ⟨⟨fun _ => 0, fun _ _ => [], rfl⟩, hr⟩⟩
    simpa [PMF.map] using hA (LiuPassConverse.targetImage i y)
  have hsub := liuPassCore_familyInversion_of_within (t := fun m => m + 1) (fun _ => le_rfl)
    (fun _ r => r) hK (fun _ _ => zero_le_one) hwithin
  simpa only [zero_div, tsub_zero] using hsub

/-! ### Unconditional concrete expanding generator test (`kolmogorovOneSided_succWithin`) -/

private theorem dupBits_polyTime :
    ComputableInPolyTime (fun x : List Bool => x ++ x) encBits encBits :=
  ComputableInPolyTime.bitsAppend .id' .id'

private noncomputable def dupGenPoly : Polynomial ℕ :=
  (Kolmogorov.exists_timeBounded_of_computableInPolyTime dupBits_polyTime).choose

private noncomputable def dupGenOverhead : ℕ :=
  (Kolmogorov.exists_timeBounded_of_computableInPolyTime dupBits_polyTime).choose_spec.choose

private theorem dupGen_timeBounded {t : ℕ → ℕ} (x : List Bool)
    (ht : dupGenPoly.eval x.length ≤ t (x ++ x).length) :
    Kolmogorov.timeBounded t (x ++ x) ≤ (x.length + dupGenOverhead : ℕ) := by
  have hspec :=
    (Kolmogorov.exists_timeBounded_of_computableInPolyTime dupBits_polyTime).choose_spec.choose_spec
  simpa only [encBits_apply, dupGenPoly, dupGenOverhead] using
    hspec.2.2 x (by simpa only [encBits_apply, dupGenPoly] using ht)

private theorem unconditional_duplicating_generator_succWithin_test :
    let sLen (n : ℕ) : ℕ := n + dupGenOverhead + 4
    let m (n : ℕ) : ℕ := 2 * sLen n
    let t (l : ℕ) : ℕ := dupGenPoly.eval l + (l + 1)
    let B (n : ℕ) : ℝ := sLen n
    let WithinH (len : ℕ) (_ : Unit) (H : List Bool → ProbComp ℕ) : Prop :=
      ∀ y₁ y₂ : List Bool, y₁.length = len → y₂.length = len →
        y₁.take (len / 2) = y₂.take (len / 2) → ProbComp.eval (H y₁) = ProbComp.eval (H y₂)
    Game.SuccWithin
      (fun H n => kolmogorovOneSidedGame t (fun _ => 0) H (m n))
      (fun n r H => WithinH (m n) r H)
      (fun n _ => Real.toNNReal (1 - (1 / (m n : ℝ) - (2 : ℝ) ^ (-(1 : ℝ))) /
        (1 + (2 : ℝ) ^ ((m n : ℝ) - (B n - 3))))) := by
  intro sLen m t B WithinH
  let pG (n : ℕ) : PMF (BitString (m n)) :=
    (PMF.uniformOfFintype (BitString (sLen n))).map fun s =>
      BitString.ofList (m n) (List.ofFn s ++ List.ofFn s)
  let WithinPRG (n : ℕ) (_ : Unit) (D : ℕ → List Bool → ProbComp Bool) : Prop :=
    ∀ y₁ y₂ : List Bool, y₁.length = m n → y₂.length = m n →
      y₁.take (sLen n) = y₂.take (sLen n) →
        ProbComp.eval (D (m n) y₁) = ProbComp.eval (D (m n) y₂)
  have ht : ∀ n, m n + 1 ≤ t (m n) := fun n => Nat.le_add_left _ _
  have hB3 : ∀ n, 3 ≤ B n := fun n => by
    change (3 : ℝ) ≤ (n + dupGenOverhead + 4 : ℕ)
    exact_mod_cast (by omega : 3 ≤ n + dupGenOverhead + 4)
  have hmap_len (n : ℕ) (s : BitString (sLen n)) :
      (List.ofFn s ++ List.ofFn s).length = m n := by
    rw [List.length_append, List.length_ofFn]; dsimp [m]; omega
  have hinj (n : ℕ) : Function.Injective (fun s : BitString (sLen n) =>
      BitString.ofList (m n) (List.ofFn s ++ List.ofFn s)) := by
    intro s₁ s₂ h
    have htake : (List.ofFn (BitString.ofList (m n) (List.ofFn s₁ ++ List.ofFn s₁))).take
        (sLen n) =
        (List.ofFn (BitString.ofList (m n) (List.ofFn s₂ ++ List.ofFn s₂))).take (sLen n) :=
      congrArg (fun bs => (List.ofFn bs).take (sLen n)) h
    rw [BitString.ofFn_ofList (hmap_len n s₁), BitString.ofFn_ofList (hmap_len n s₂),
      List.take_left' List.length_ofFn, List.take_left' List.length_ofFn] at htake
    exact List.ofFn_inj.mp htake
  have hent : ∀ n, B n ≤ entropy (pG n) := fun n => by
    dsimp [pG, B]
    rw [entropy_map_of_injective _ (hinj n), entropy_uniform, BitString.logb_card]
  have hlow : ∀ n, ∀ x ∈ (pG n).support,
      Kolmogorov.timeBoundedNat t (List.ofFn x) < m n - 1 - 0 := fun n x hx => by
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    rw [BitString.ofFn_ofList (hmap_len n s)]
    have ht_eval :
        dupGenPoly.eval (List.ofFn s).length ≤ t (List.ofFn s ++ List.ofFn s).length := by
      have hmono := dupGenPoly.monotone_eval
        (by simp : (List.ofFn s).length ≤ (List.ofFn s ++ List.ofFn s).length)
      exact hmono.trans (Nat.le_add_right _ _)
    have htb : Kolmogorov.timeBounded t (List.ofFn s ++ List.ofFn s) ≤
        ((sLen n + dupGenOverhead : ℕ) : ℕ∞) := by
      simpa only [List.length_ofFn] using dupGen_timeBounded (List.ofFn s) ht_eval
    have hfin : Kolmogorov.timeBounded t (List.ofFn s ++ List.ofFn s) ≠ ⊤ :=
      Kolmogorov.timeBounded_ne_top (by rw [hmap_len n s]; exact ht n)
    have hnat := (Kolmogorov.timeBoundedNat_le_iff hfin).mpr htb
    dsimp [m, sLen] at *; omega
  have hdist_eq (n : ℕ) (D : ℕ → List Bool → ProbComp Bool) (hD : WithinPRG n () D) :
      ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y)) =
        ((BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y)) := by
    have hpG_take : (pG n).map (fun x => (List.ofFn x).take (sLen n)) =
        BitString.uniformList (sLen n) := by
      simp only [pG, PMF.map_comp, Function.comp_def]
      have hfun : (fun s : BitString (sLen n) =>
          (List.ofFn (BitString.ofList (m n) (List.ofFn s ++ List.ofFn s))).take (sLen n)) =
          List.ofFn := by
        ext1 s
        rw [BitString.ofFn_ofList (hmap_len n s), List.take_left' List.length_ofFn]
      rw [hfun]; rfl
    have hs_le : sLen n ≤ m n := by dsimp [m]; omega
    have h1 : ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y)) =
        (BitString.uniformList (sLen n)).bind fun u =>
          ProbComp.eval (D (m n) (u ++ List.replicate (sLen n) false)) := by
      conv_lhs => rw [PMF.bind_map]
      conv_rhs => rw [← hpG_take, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      have hlen : (List.ofFn x).length = m n := List.length_ofFn
      have hlen2 : ((List.ofFn x).take (sLen n) ++ List.replicate (sLen n) false).length = m n := by
        rw [List.length_append, List.length_take, List.length_ofFn, List.length_replicate,
          Nat.min_eq_left hs_le]
        dsimp [m]; omega
      exact hD _ _ hlen hlen2
        (List.take_left' (by rw [List.length_take, List.length_ofFn, Nat.min_eq_left hs_le])).symm
    have h2 : ((BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y)) =
        (BitString.uniformList (sLen n)).bind fun u =>
          ProbComp.eval (D (m n) (u ++ List.replicate (sLen n) false)) := by
      rw [← BitString.uniformList_take (k := sLen n) (n := m n) hs_le, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      have hlen : y.length = m n := BitString.length_of_mem_support_uniformList hy
      have hlen2 : (y.take (sLen n) ++ List.replicate (sLen n) false).length = m n := by
        rw [List.length_append, List.length_take, hlen, List.length_replicate,
          Nat.min_eq_left hs_le]
        dsimp [m]; omega
      exact hD _ _ hlen hlen2
        (List.take_left' (by rw [List.length_take, hlen, Nat.min_eq_left hs_le])).symm
    exact h1.trans h2.symm
  have hPRG : Game.IndistinguishableWithin
      (fun D n => (pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y))
      (fun D n => (BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y))
      WithinPRG (fun _ _ => 0) := fun n _ D hD => by
    simp [hdist_eq n D hD]
  have hwithin : ∀ n r H, WithinH (m n) r H →
      WithinPRG n r fun len y => (fun v => decide (len - 1 - 0 ≤ v)) <$> H y := by
    intro n r H hH y₁ y₂ h1 h2 htake
    have hhalf : m n / 2 = sLen n := by dsimp [m]; omega
    simp only [ProbComp.eval_map]
    rw [hH y₁ y₂ h1 h2 (hhalf ▸ htake)]
  -- Also directly exercise `kolmogorovThresholdGame` and
  -- `succProbability_kolmogorovOneSided_le_of_generator` by unfolding to discharge `hadv`.
  have hadv_test : ∀ n H, WithinH (m n) () H →
      (Game.advantage
        (kolmogorovThresholdGame H ((pG n).map List.ofFn) (m n - 1 - 0))
        (kolmogorovThresholdGame H (BitString.uniformList (m n)) (m n - 1 - 0)) : ℝ) ≤ 0 := by
    intro n H hH
    have heq := hdist_eq n (fun len y => (fun v => decide (len - 1 - 0 ≤ v)) <$> H y)
      (hwithin n () H hH)
    have hth : kolmogorovThresholdGame H ((pG n).map List.ofFn) (m n - 1 - 0) =
        kolmogorovThresholdGame H (BitString.uniformList (m n)) (m n - 1 - 0) := by
      simp only [kolmogorovThresholdGame, pmf_norm]
      simpa only [PMF.map, Function.comp_def, pmf_norm] using heq
    rw [hth, Game.advantage_self]
    simp
  have _ := fun n H hH => succProbability_kolmogorovOneSided_le_of_generator (ht n) (hB3 n)
    (hent n) 1 0 (hlow n) H (hadv_test n H hH)
  simpa using kolmogorovOneSided_succWithin_of_generator_within m (fun _ => 1) (fun _ => 0)
    pG B (fun _ r => r) ht hB3 hent hlow hPRG hwithin

/-! ### Non-vacuous `CondEPPRG` test for `mildlyHardOnAverage_of_concrete_generator_within` -/

private def testStretch (n : ℕ) : ℕ := n + 3 * Nat.log 2 n

private def testSeedLen (m : ℕ) : ℕ :=
  Nat.findGreatest (fun k => testStretch k ≤ m) m + 1

private theorem lt_testStretch_testSeedLen (m : ℕ) :
    m < testStretch (testSeedLen m) ∧ testStretch (testSeedLen m) ≤ m + 4 := by
  let n₀ := Nat.findGreatest (fun k => testStretch k ≤ m) m
  have hn₀_le : n₀ ≤ m := Nat.findGreatest_le m
  have hn₀_spec : testStretch n₀ ≤ m :=
    Nat.findGreatest_spec (P := fun k => testStretch k ≤ m) (Nat.zero_le m) (by simp [testStretch])
  have hgt : m < testStretch (n₀ + 1) := by
    rcases hn₀_le.lt_or_eq with hlt | heq
    · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun k => testStretch k ≤ m) (Nat.lt_succ_self n₀) (by omega))
    · simp only [heq, testStretch]; omega
  have hsucc : testStretch (n₀ + 1) ≤ testStretch n₀ + 4 := by
    dsimp [testStretch]
    linarith [Nat.mul_le_mul_left 3 (Nat.log_add_one_le 2 n₀)]
  exact ⟨hgt, hsucc.trans (by omega)⟩

private theorem tendsto_testSeedLen : Tendsto testSeedLen atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun N => ⟨4 * N, fun m hm => by_contra fun hlt => ?_⟩
  have hgt := (lt_testStretch_testSeedLen m).1
  dsimp [testStretch] at hgt
  nlinarith [Nat.log_le_self 2 (testSeedLen m)]

private theorem testSeedLen_le {m : ℕ} (hm : 2 ≤ m) : testSeedLen m ≤ m := by
  by_contra hlt
  have hfg : Nat.findGreatest (fun k => testStretch k ≤ m) m = m := by
    have hle := Nat.findGreatest_le (P := fun k => testStretch k ≤ m) m
    dsimp [testSeedLen] at hlt; omega
  have hspec := Nat.findGreatest_spec (P := fun k => testStretch k ≤ m) (Nat.zero_le m)
    (by simp [testStretch])
  rw [hfg, testStretch] at hspec
  have hlog : 1 ≤ Nat.log 2 m := Nat.log_pos Nat.one_lt_two hm
  omega

private def testThresholdVal (c n : ℕ) : ℕ :=
  testStretch n - c - (2 * Nat.log 2 n + 3)

private theorem computableInPolyTime_testThresholdVal (c : ℕ) :
    ComputableInPolyTime (testThresholdVal c) encUnary encUnary := by
  unfold testThresholdVal
  have hstr : ComputableInPolyTime testStretch encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id'
      (.unary_mul' (.const 3) ComputableInPolyTime.unary_log_two)
  exact ComputableInPolyTime.unary_sub' (hstr.unary_sub' (.const c))
    (.unary_add' (.unary_mul' (.const 2) ComputableInPolyTime.unary_log_two) (.const 3))

private theorem condEPPRG_satisfies_concrete_generator_within_test
    {G : List Bool → List Bool} {α : ℕ}
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) 3 α) :
    ∃ t : ℕ → ℕ, Cslib.Complexity.MildlyHardOnAverage (Kolmogorov.timeBoundedNat t) := by
  obtain ⟨hG_poly, hG_len, E, hE, hG_sec, hG_ent⟩ := hG
  let truncG : ℕ × List Bool → List Bool := fun p => (G p.2).take ((G p.2).length - p.1)
  have htrunc_poly : ComputableInPolyTime truncG (encProd encUnary encBits) encBits := by
    have hGp := hG_poly.comp (ComputableInPolyTime.snd encUnary encBits)
    exact ComputableInPolyTime.bitsTakeWithInput hGp
      (((ComputableInPolyTime.encoding_length encBits).comp hGp).unary_sub' (by fun_prop))
  obtain ⟨p₀, c_sim, hp₀_ge, hp₀_mono, hbound₀⟩ :=
    Kolmogorov.exists_timeBounded_of_computableInPolyTime htrunc_poly
  let t (m : ℕ) : ℕ := p₀.eval (m + 9)
  let pG (m : ℕ) : PMF (BitString m) :=
    (PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map fun x =>
      BitString.ofList m ((G (List.ofFn x)).take m)
  let k (m : ℕ) : ℕ := 2 * Nat.log 2 (testSeedLen m) + 3
  let c_off (m : ℕ) : ℕ := testStretch (testSeedLen m) - m
  let B (m : ℕ) : ℝ :=
    (testSeedLen m : ℝ) - (α : ℝ) * (Nat.log 2 (testSeedLen m) : ℝ) - (c_off m : ℝ)
  let threshDist (c : ℕ) (H : List Bool → ProbComp ℕ) : Distinguisher := fun n y =>
    (fun v => decide (testThresholdVal c n ≤ v)) <$> H (y.take (testStretch n - c))
  have hthresh_ppt (c : ℕ) {H : List Bool → ProbComp ℕ}
      (hH : IsPPTOn encBits encNat H) : IsPPT encBool (threshDist c H) := by
    have hp1 := ComputableInPolyTime.fst encUnary encBits
    have hstr : ComputableInPolyTime (fun n => testStretch n - c) encUnary encUnary :=
      ComputableInPolyTime.unary_sub' (.unary_add' .id'
        (.unary_mul' (.const 3) ComputableInPolyTime.unary_log_two)) (.const c)
    have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (testStretch p.1 - c))
        (encProd encUnary encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (.snd encUnary encBits) (hstr.comp hp1)
    have hval : ComputableInPolyTime
        (fun pair : (ℕ × List Bool) × ℕ => testThresholdVal c pair.1.1)
        (encProd (encProd encUnary encBits) encNat) encUnary :=
      (computableInPolyTime_testThresholdVal c).comp (hp1.comp (.fst _ _))
    refine (hH.preprocess hprep).map_with ?_
    simpa [threshDist] using hval.unary_le' (hval.binary_min_unary' (.snd _ _))
  classical
  let thr (H : List Bool → ProbComp ℕ) (hH : IsPPTOn encBits encNat H) : ℕ :=
    (eventually_atTop.mp (eventually_all.mpr fun c : Fin 5 =>
      hG_sec (threshDist c.val H) (hthresh_ppt c.val hH))).choose
  have hthr_spec (H : List Bool → ProbComp ℕ) (hH : IsPPTOn encBits encNat H)
      (n : ℕ) (hn : thr H hH ≤ n) (c : Fin 5) :
      (Game.advantage
        ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind
          fun y => ProbComp.eval (threshDist c.val H n y))
        ((BitString.uniformList (n + 3 * Nat.log 2 n)).bind
          fun y => ProbComp.eval (threshDist c.val H n y)) : ℝ) ≤ 1 / (n : ℝ) ^ 2 :=
    (eventually_atTop.mp (eventually_all.mpr fun c : Fin 5 =>
      hG_sec (threshDist c.val H) (hthresh_ppt c.val hH))).choose_spec n hn c
  let WithinH (m r : ℕ) (H : List Bool → ProbComp ℕ) : Prop :=
    ∃ hH : IsPPTOn encBits encNat H, thr H hH ≤ r ∧ r ≤ testSeedLen m
  let WithinPRG (m r : ℕ) (D : ℕ → List Bool → ProbComp Bool) : Prop :=
    ∃ (H : List Bool → ProbComp ℕ) (hH : IsPPTOn encBits encNat H),
      thr H hH ≤ r ∧ r ≤ testSeedLen m ∧
        ∀ len y, D len y = ((fun v => decide (len - k m ≤ v)) <$> H y)
  let εPRG (m _ : ℕ) : ℝ≥0 := Real.toNNReal (1 / (testSeedLen m : ℝ) ^ 2)
  have ht_ev : ∀ᶠ m in atTop, m + 1 ≤ t m := .of_forall fun m =>
    (Nat.succ_le_succ (Nat.le_add_right m 9)).trans (hp₀_ge (m + 9))
  have hB3_ev : ∀ᶠ m in atTop, 3 ≤ B m := by
    filter_upwards
      [tendsto_testSeedLen.eventually (Nat.eventually_add_mul_log_le 8 α Nat.one_lt_two)]
      with m hm
    have hc : c_off m ≤ 4 := by
      dsimp [c_off]; have := lt_testStretch_testSeedLen m; omega
    have h1 : (8 : ℝ) + (α : ℝ) * (Nat.log 2 (testSeedLen m) : ℝ) ≤ testSeedLen m := by
      exact_mod_cast hm
    have h2 : (c_off m : ℝ) ≤ 4 := by exact_mod_cast hc
    dsimp [B]; linarith
  have hent_ev : ∀ᶠ m in atTop, B m ≤ entropy (pG m) := by
    filter_upwards [tendsto_testSeedLen.eventually hG_ent] with m hn_ent
    have hm_le : m ≤ testStretch (testSeedLen m) := (lt_testStretch_testSeedLen m).1.le
    have htake := entropy_ofList_take_ge hm_le
      ((PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map fun x =>
        BitString.ofList (testStretch (testSeedLen m)) (G (List.ofFn x)))
    have hpG_eq :
        ((PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map fun x =>
            BitString.ofList (testStretch (testSeedLen m)) (G (List.ofFn x))).map
          (fun y => BitString.ofList m ((List.ofFn y).take m)) = pG m := by
      simp only [pG, PMF.map_comp, Function.comp_def]
      congr 1 with x
      rw [BitString.ofFn_ofList (by rw [hG_len, List.length_ofFn]; rfl)]
    rw [hpG_eq] at htake
    have hsub : ((testStretch (testSeedLen m) - m : ℕ) : ℝ) = c_off m := rfl
    dsimp [B, testStretch] at *; linarith [hn_ent, htake, hsub]
  have hlow_ev : ∀ᶠ m in atTop, ∀ x ∈ (pG m).support,
      Kolmogorov.timeBoundedNat t (List.ofFn x) < m - k m := by
    filter_upwards
      [tendsto_testSeedLen.eventually (Nat.eventually_le_log (c_sim + 17) Nat.one_lt_two),
      eventually_ge_atTop 2] with m hlog hm2 x hx
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hm_ge : testSeedLen m ≤ m := testSeedLen_le hm2
    have hc : c_off m ≤ 4 := by
      dsimp [c_off]; have := lt_testStretch_testSeedLen m; omega
    have hm_le : m ≤ (G (List.ofFn s)).length := by
      rw [hG_len, List.length_ofFn]; exact (lt_testStretch_testSeedLen m).1.le
    have htrunc : truncG (c_off m, List.ofFn s) = (G (List.ofFn s)).take m := by
      dsimp [truncG, c_off]; rw [hG_len, List.length_ofFn]; congr 1
      have := (lt_testStretch_testSeedLen m).1.le; dsimp [testStretch] at *; omega
    have hlen_enc : (encProd encUnary encBits (c_off m, List.ofFn s)).length ≤
        testSeedLen m + 9 := by
      rw [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, List.length_ofFn]
      omega
    have htb : Kolmogorov.timeBounded t ((G (List.ofFn s)).take m) ≤
        ((testSeedLen m + 9 + c_sim : ℕ) : ℕ∞) := by
      have hk := hbound₀ (t := t) (c_off m, List.ofFn s) (by
        rw [htrunc, List.length_take_of_le hm_le]
        exact hp₀_mono (hlen_enc.trans (Nat.add_le_add_right hm_ge 9)))
      rw [htrunc] at hk
      exact hk.trans (Nat.cast_le.mpr (Nat.add_le_add_right hlen_enc c_sim))
    have hnat := (Kolmogorov.timeBoundedNat_le_iff (Kolmogorov.timeBounded_ne_top (by
      rw [List.length_take_of_le hm_le]
      exact (Nat.succ_le_succ (Nat.le_add_right m 9)).trans (hp₀_ge (m + 9))))).mpr htb
    rw [BitString.ofFn_ofList (List.length_take_of_le hm_le)]
    have hlog_le : Nat.log 2 (testSeedLen m) ≤ testSeedLen m := Nat.log_le_self 2 _
    dsimp [k, testStretch] at *
    have hstr := (lt_testStretch_testSeedLen m).2
    dsimp [testStretch] at hstr
    omega
  have hPRG : Game.IndistinguishableWithin
      (fun D m => (pG m).map List.ofFn |>.bind fun y => ProbComp.eval (D m y))
      (fun D m => (BitString.uniformList m).bind fun y => ProbComp.eval (D m y))
      WithinPRG εPRG := by
    intro m r D ⟨H, hH, hthr, hr_le, hD⟩
    have hc : c_off m < 5 := by
      dsimp [c_off]; have := (lt_testStretch_testSeedLen m).2; omega
    have hm_le_str : m ≤ testStretch (testSeedLen m) := (lt_testStretch_testSeedLen m).1.le
    have hc_eq : testStretch (testSeedLen m) - c_off m = m := by
      dsimp [c_off]; exact Nat.sub_sub_self hm_le_str
    have hth_eq : m - k m = testThresholdVal (c_off m) (testSeedLen m) := by
      dsimp [testThresholdVal, k]; rw [hc_eq]
    have hreal_eq : ((pG m).map List.ofFn |>.bind fun y => ProbComp.eval (D m y)) =
        (((PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map List.ofFn).map G).bind
          fun y => ProbComp.eval (threshDist (c_off m) H (testSeedLen m) y) := by
      simp only [pG, PMF.map_comp, PMF.bind_map, Function.comp_def, hD, threshDist,
        ProbComp.eval_map]
      refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
      have hm_le : m ≤ (G (List.ofFn s)).length := by
        rw [hG_len, List.length_ofFn]; exact hm_le_str
      rw [BitString.ofFn_ofList (List.length_take_of_le hm_le), hc_eq, hth_eq]
    have hideal_eq : ((BitString.uniformList m).bind fun y => ProbComp.eval (D m y)) =
        (BitString.uniformList (testSeedLen m + 3 * Nat.log 2 (testSeedLen m))).bind
          fun y => ProbComp.eval (threshDist (c_off m) H (testSeedLen m) y) := by
      rw [← BitString.uniformList_take hm_le_str, PMF.bind_map]
      simp only [hD, threshDist, hc_eq, hth_eq, ProbComp.eval_map, Function.comp_def]
      rfl
    have hadv := hthr_spec H hH (testSeedLen m) (hthr.trans hr_le) ⟨c_off m, hc⟩
    dsimp only
    rw [hreal_eq, hideal_eq]
    exact NNReal.coe_le_coe.mp (hadv.trans_eq (Real.coe_toNNReal _ (by positivity)).symm)
  have hwithin : ∀ m r H, WithinH m r H →
      WithinPRG m r fun len y => (fun v => decide (len - k m ≤ v)) <$> H y :=
    fun m r H ⟨hH, hthr, hr_le⟩ => ⟨H, hH, hthr, hr_le, fun _ _ => rfl⟩
  have hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → ℕ, True ∧ ∀ᶠ m in atTop, WithinH m (r m) H := fun H hH =>
    ⟨fun _ => thr H hH, trivial,
      (tendsto_testSeedLen.eventually (eventually_ge_atTop (thr H hH))).mono
        fun _ hm => ⟨hH, le_rfl, hm⟩⟩
  have hpoly : ∃ q : Polynomial ℕ, (∀ m, 0 < q.eval m) ∧ ∀ r : ℕ → ℕ, True →
      ∀ᶠ m in atTop,
        1 / ((q.eval m : ℕ) : ℝ) ≤
          (1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m (r m) : ℝ)) /
            (1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3))) := by
    let q : Polynomial ℕ := Polynomial.C 258 * (Polynomial.X + 1) ^ (α + 5)
    refine ⟨q, fun m => by simp [q], fun _ _ => ?_⟩
    filter_upwards [tendsto_testSeedLen.eventually (eventually_ge_atTop 16),
      eventually_ge_atTop 4] with m hn16 hm4
    let n := testSeedLen m
    have hm_le_4n : m ≤ 4 * n := by
      have := (lt_testStretch_testSeedLen m).1
      dsimp [testStretch] at this
      nlinarith [Nat.log_le_self 2 n]
    have hm_le_nsq : 4 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : 4 * m ≤ n * n := by nlinarith
      exact_mod_cast this.trans_eq (sq n).symm
    have hk_pow : (2 : ℝ) ^ (-(k m : ℝ)) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
      have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      have hsq : 2 * n ^ 2 ≤ 2 ^ k m := by
        calc
          2 * n ^ 2 = 2 * (n * n) := by ring
          _ ≤ 2 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn_lt.le hn_lt.le)
          _ = 2 ^ k m := by dsimp [k, n]; rw [← pow_add, ← pow_succ']; congr 1; omega
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (mod_cast hsq)
    have hnum : 1 / (2 * (m : ℝ)) ≤
        1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m 0 : ℝ) := by
      have hε : (εPRG m 0 : ℝ) = 1 / (n : ℝ) ^ 2 := by
        dsimp [εPRG, n]; exact Real.coe_toNNReal _ (by positivity)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hm_pos : (0 : ℝ) < m := by positivity
      have h32 : 3 / (2 * (n : ℝ) ^ 2) ≤ 1 / (2 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hm_le_nsq]
      linarith [hk_pow, hε, h32,
        show (1 : ℝ) / (2 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2 = 3 / (2 * (n : ℝ) ^ 2) by ring,
        show (1 : ℝ) / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) by ring]
    have hden_le : 1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3)) ≤ 129 * ((m + 1 : ℕ) : ℝ) ^ (α + 4) := by
      have hexp_le : (m : ℝ) - (B m - 3) ≤ (((α + 3) * Nat.log 2 n + 7 : ℕ) : ℝ) := by
        have hstr : (m : ℝ) ≤ (n : ℝ) + 3 * (Nat.log 2 n : ℝ) := by
          have := (lt_testStretch_testSeedLen m).1.le; dsimp [testStretch] at this
          exact_mod_cast this
        have hc : (c_off m : ℝ) ≤ 4 := by
          have h := (lt_testStretch_testSeedLen m).2
          dsimp [c_off]
          exact_mod_cast (by omega : testStretch (testSeedLen m) - m ≤ 4)
        dsimp [B, n]; push_cast; linarith
      have hlog_pow : 2 ^ Nat.log 2 n ≤ m + 1 := by
        have hn_pos : 0 < n := by omega
        have hn_le_m : n ≤ m := testSeedLen_le (by omega)
        exact (Nat.pow_log_le_self 2 hn_pos.ne').trans (by omega)
      have hpow_nat : 2 ^ ((α + 3) * Nat.log 2 n + 7) ≤ 128 * (m + 1) ^ (α + 4) := by
        calc
          2 ^ ((α + 3) * Nat.log 2 n + 7) = 128 * (2 ^ Nat.log 2 n) ^ (α + 3) := by
            rw [pow_add, mul_comm (α + 3), pow_mul]; ring
          _ ≤ 128 * (m + 1) ^ (α + 3) :=
            Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hlog_pow _)
          _ ≤ 128 * (m + 1) ^ (α + 4) :=
            Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))
      have hrp : (2 : ℝ) ^ ((m : ℝ) - (B m - 3)) ≤ 128 * ((m + 1 : ℕ) : ℝ) ^ (α + 4) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
          (by rw [Real.rpow_natCast]; exact_mod_cast hpow_nat)
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (α + 4) := by
        exact_mod_cast Nat.succ_le_of_lt (pow_pos (Nat.succ_pos m) (α + 4))
      linarith
    have hq_eval : ((q.eval m : ℕ) : ℝ) = 258 * ((m + 1 : ℕ) : ℝ) ^ (α + 5) := by
      simp [q]
    rw [hq_eval]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiv_num :
        1 / (2 * ((m + 1 : ℕ) : ℝ)) / (129 * ((m + 1 : ℕ) : ℝ) ^ (α + 4)) ≤
          (1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m 0 : ℝ)) /
            (1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3))) := by
      have hm_le_m1 : 2 * (m : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hnum' : 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤
          1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m 0 : ℝ) :=
        (one_div_le_one_div_of_le (by positivity) hm_le_m1).trans hnum
      have hden_pos : 0 < 1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3)) := by positivity
      exact div_le_div₀ (le_trans (by positivity) hnum') hnum' hden_pos hden_le
    refine le_trans (le_of_eq ?_) hdiv_num
    rw [pow_succ' ((m + 1 : ℕ) : ℝ) (α + 4)]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
    field_simp [hm1_ne]
    norm_num
  exact ⟨t, mildlyHardOnAverage_of_concrete_generator_within k pG B (fun _ r => r)
    (fun _ => True) ht_ev hB3_ev hent_ev hlow_ev hPRG hwithin hsched hpoly⟩

private theorem resource_dependent_recovery_test {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) (ht : ∀ n, n + 1 ≤ t n)
    {WithinK : ℕ → ℕ → (List Bool → ProbComp ℕ) → Prop}
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK
      (fun n _ => if n = 0 then 1 else 1 - 1 / ((n + 2 : ℕ) : ℝ≥0)))
    (hK1 : Game.SuccWithin (kolmogorovOneSidedGame t (fun _ => 1)) WithinK
      (fun n _ => if n = 0 then 1 else 1 - 1 / ((n + 2 : ℕ) : ℝ≥0)))
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → ℕ, (∀ n, r n ≤ n + 1) ∧ ∀ᶠ n in Filter.atTop, WithinK n (r n) H) :
    Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) ∧
      Cslib.Complexity.MildlyHardOnAverageToOneSidedApprox (fun _ => 1)
        (Cslib.Kolmogorov.timeBoundedNat t) ∧
      WeakOneWay (OneWayReindex.reindex LiuPassConverse.inputSchedule
        (LiuPassConverse.liuPassCore t)) := by
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  have hp_pos : ∀ n, 0 < p.eval n := fun n => by simp [p]
  have hbound : ∀ r : ℕ → ℕ, (∀ n, r n ≤ n + 1) → ∀ᶠ n in Filter.atTop,
      ((if n = 0 then (1 : ℝ≥0) else 1 - 1 / ((n + 2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤
        1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ) := fun _ _ =>
    Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      have hn0 : n ≠ 0 := by omega
      have h1 : (1 : ℝ≥0) ≤ ((n + 2 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have hle : (1 : ℝ≥0) / ((n + 2 : ℕ) : ℝ≥0) ≤ 1 := div_le_self zero_le_one h1
      simp only [hn0, ↓reduceIte, NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_div,
        NNReal.coe_natCast, p, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, le_rfl]⟩
  have hmild : Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) :=
    mildlyHardOnAverage_of_kolmogorovExact_succWithin (fun r => ∀ n, r n ≤ n + 1) hK hp_pos
      hsched hbound
  have hone : Cslib.Complexity.MildlyHardOnAverageToOneSidedApprox (fun _ => 1)
      (Cslib.Kolmogorov.timeBoundedNat t) :=
    mildlyHardOnAverageToOneSidedApprox_of_kolmogorovOneSided_succWithin
      (fun r => ∀ n, r n ≤ n + 1) hK1 hp_pos hsched hbound
  exact ⟨hmild, hone, weakOneWay_reindex_liuPassCore ht_comp ht hmild⟩

end CslibFrontierTests.Crypto.ConcreteLiuPass
