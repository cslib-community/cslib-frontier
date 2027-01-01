/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Preimage
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.SecondPreimage
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tweak-Independence and Salted-vs-Unsalted Separations for Tweakable Random-Oracle Hashing

This module proves three concrete separations plus closed non-vacuity and boundary witnesses:

1. **Tweak-independence separation (even at `Salt = Unit`).** Storing a single digest
   `H ((), tw₀, x₀)` in `S = 8` bits breaks a repeated-tweak (`tw i = tw₀`) `m = 256`-target
   preimage game on `R = BitString 8` with zero online queries and probability
   `1 - (1 - 1 / |R|) ^ m ≥ 1 / 2`, whereas every `(8, 0)`-`AI-ROM` adversary against `256`
   distinct tweaks succeeds with probability strictly below `1 / 4`.
2. **Salted-vs-unsalted multi-target preimage separation.** Without salt (`Salt = Unit`), storing
   a preimage table `R → X` for `tw 0` achieves probability `≥ 1 - (1 - 1 / |R|) ^ |X| ≥ 1 / 2`
   at `X = R = BitString 6`, `S = 384`, `T = 0`, whereas with `Salt = BitString 12` every
   `(384, 0)`-`AI-ROM` adversary succeeds with probability strictly below `1 / 4`.
3. **Salted-vs-unsalted multi-target second-preimage separation** (in
   `saltedTweakMtSecPreimageGame`, without precomputed digests). Without salt (`Salt = Unit`),
   storing a sibling map `X → X` for `tw 0` achieves probability
   `≥ 1 - (1 - 1 / |R|) ^ (|X| - 1) ≥ 1 / 2` at `X = R = BitString 6`, `S = 384`, `T = 0`,
   whereas with `Salt = BitString 12` every `(384, 0)`-`AI-ROM` adversary succeeds with probability
   strictly below `1 / 4`.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Tweak-Independence Separation (Repeated vs. Distinct Tweaks) -/

section TweakIndependence

private noncomputable def singleDigestEmb {R : Type} [Fintype R] {S : ℕ}
    (hS : Fintype.card R ≤ 2 ^ S) : R ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

/-- Zero-query preprocessing adversary storing a single digest `y₀ := H ((), tw₀, x₀)` and
checking whether any of the `m` targets equals `y₀`. -/
public noncomputable def repeatedTweakPreimageAdversary {Tweak X R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (tw₀ : Tweak) (x₀ : X)
    (hS : Fintype.card R ≤ 2 ^ S) :
    AIROMAdversary (Unit × Tweak × X) R S (Unit × (Fin m → R)) (Option (Fin m × X)) where
  preprocess H := singleDigestEmb hS (H ((), tw₀, x₀))
  online σ c :=
    let y₀ := Function.invFun (singleDigestEmb hS) σ
    let hit := (Finset.univ.filter fun i : Fin m => c.2 i = y₀).toList.head?
    pure (hit.map fun i => (i, x₀))

/-- `repeatedTweakPreimageAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_repeatedTweakPreimageAdversary {Tweak X R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (tw₀ : Tweak) (x₀ : X)
    (hS : Fintype.card R ≤ 2 ^ S) :
    (repeatedTweakPreimageAdversary (m := m) tw₀ x₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_repeatedTweak_inner {Tweak X R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (tw₀ : Tweak) (x₀ : X)
    (hS : Fintype.card R ≤ 2 ^ S) (H : Unit × Tweak × X → R) :
    Pr[(saltedTweakMtPreimageExperiment (fun _ : Fin m => tw₀)
      ((repeatedTweakPreimageAdversary (m := m) tw₀ x₀ hS).online
        ((repeatedTweakPreimageAdversary (m := m) tw₀ x₀ hS).preprocess H))).run
      fun q => pure (H q)] =
    1 - (1 - 1 / (Fintype.card R : ℝ)) ^ m := by
  classical
  simp only [saltedTweakMtPreimageExperiment, repeatedTweakPreimageAdversary, run_bind,
    run_sample, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [Function.leftInverse_invFun (singleDigestEmb hS).injective]
  have hrew (ys : Fin m → R) :
      Pr[(match (Finset.univ.filter fun i : Fin m => ys i = H ((), tw₀, x₀)).toList.head?.map
            fun i => (i, x₀) with
          | none => pure false
          | some (i, x') =>
            ProbOracleComp.query ((), tw₀, x') >>= fun y' => pure (decide (y' = ys i))).run
        fun q => pure (H q)] =
      if ∃ i : Fin m, ys i = H ((), tw₀, x₀) then (1 : ℝ) else 0 := by
    cases hhead : (Finset.univ.filter fun i : Fin m => ys i = H ((), tw₀, x₀)).toList.head? with
    | none =>
      have hno : ¬ ∃ i : Fin m, ys i = H ((), tw₀, x₀) := by
        rintro ⟨i, hi⟩
        have hmem : i ∈ (Finset.univ.filter fun j : Fin m => ys j = H ((), tw₀, x₀)).toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have := List.head?_eq_none_iff.mp hhead
        simp [this] at hmem
      simp [hno]
    | some i =>
      have hmem : i ∈ (Finset.univ.filter fun j : Fin m => ys j = H ((), tw₀, x₀)).toList :=
        List.mem_of_head? hhead
      have hi : ys i = H ((), tw₀, x₀) := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
      simp [show ∃ j : Fin m, ys j = H ((), tw₀, x₀) from ⟨i, hi⟩, hi]
  have hsum := prob_uniformOracle_exists_eq (Function.Embedding.refl (Fin m)) (H ((), tw₀, x₀))
  simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
    Function.Embedding.refl_apply, Fintype.card_fin] at hsum
  calc _ = ∑ ys : Fin m → R, (Fintype.card (Fin m → R) : ℝ)⁻¹ *
            if ∃ i : Fin m, ys i = H ((), tw₀, x₀) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun ys _ => by
          congr 1
          exact hrew ys
    _ = 1 - (1 - 1 / (Fintype.card R : ℝ)) ^ m := hsum

/-- **Repeated-tweak multi-target break.** When all `m` tweaks equal `tw₀`, the zero-query
`repeatedTweakPreimageAdversary` storing a single digest succeeds with probability exactly
`1 - (1 - 1 / |R|) ^ m`. -/
public theorem succProbability_repeatedTweakPreimage_eq {Tweak X R : Type}
    [Fintype Tweak] [DecidableEq Tweak] [Fintype X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (tw₀ : Tweak) (x₀ : X)
    (hS : Fintype.card R ≤ 2 ^ S) :
    (Game.succProbability (saltedTweakMtPreimageGame (fun _ : Fin m => tw₀)
      (repeatedTweakPreimageAdversary tw₀ x₀ hS)) : ℝ) =
      1 - (1 - 1 / (Fintype.card R : ℝ)) ^ m := by
  rw [Game.coe_succProbability, saltedTweakMtPreimageGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [prob_repeatedTweak_inner tw₀ x₀ hS, ← Finset.sum_mul, Probability.PMF.sum_toReal,
    one_mul]

/-- **Tweak-Independence Separation (`Salt = Unit`).** Even without salt, at `m = 256`,
`X = R = BitString 8`, `Tweak = Fin 256`, `S = 8`, and `T = 0`: repeating one tweak lets a
zero-query single-digest adversary succeed with probability `≥ 1 / 2`, whereas every
`(8, 0)`-`AI-ROM` adversary against `256` distinct tweaks succeeds with probability `< 1 / 4`. -/
public theorem tweak_vs_repeated_mtPreimage_separation :
    (∃ (hS : Fintype.card (BitString 8) ≤ 2 ^ 8),
      (repeatedTweakPreimageAdversary (Tweak := Fin 256) (X := BitString 8) (m := 256)
        0 (fun _ => false) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedTweakMtPreimageGame (fun _ : Fin 256 => (0 : Fin 256))
          (repeatedTweakPreimageAdversary (X := BitString 8) 0 (fun _ => false) hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (Unit × Fin 256 × BitString 8) (BitString 8) 8
        (Unit × (Fin 256 → BitString 8)) (Option (Fin 256 × BitString 8))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTweakMtPreimageGame (id : Fin 256 → Fin 256) A) : ℝ) <
        1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 8) ≤ 2 ^ 8 := by simp [BitString]
    refine ⟨hS, isQueryBounded_repeatedTweakPreimageAdversary 0 (fun _ => false) hS, ?_⟩
    rw [succProbability_repeatedTweakPreimage_eq 0 (fun _ => false) hS]
    have hpow : (1 - 1 / (Fintype.card (BitString 8) : ℝ)) ^ 256 ≤ 1 / 2 := by
      have hcard : Fintype.card (BitString 8) = 256 := by simp [BitString]
      rw [hcard]
      exact one_sub_pow_le_half (by norm_num) (by norm_num)
    linarith
  · intro A hA
    have h := airom_saltedTweakMtPreimage_le_two (tw := (id : Fin 256 → Fin 256))
      Function.injective_id A hA (P := 12) (slack := 4) (by norm_num) (by norm_num)
    have hR : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [Fintype.card_unique, hR, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end TweakIndependence

/-! ### Salted vs. Unsalted Multi-Target Preimage Separation -/

section UnsaltedPreimage

private noncomputable def unsaltedPreimgEmb {X R : Type} [Fintype X] [Fintype R]
    [DecidableEq R] {S : ℕ} (hS : Fintype.card (R → X) ≤ 2 ^ S) : (R → X) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def unsaltedPreimgTable {Tweak X R : Type} [Nonempty X]
    (tw₀ : Tweak) (H : Unit × Tweak × X → R) : R → X :=
  open scoped Classical in
  fun y =>
    if h : ∃ x : X, H ((), tw₀, x) = y then Classical.choose h else Classical.arbitrary X

/-- Zero-query preprocessing adversary against unsalted (`Salt = Unit`) multi-target preimage
resistance: stores a lookup table `R → X` inverting `H ((), tw₀, ·)` on target `0`. -/
public noncomputable def unsaltedMtPreimageAdversary {Tweak X R : Type}
    [Fintype X] [Nonempty X] [Fintype R] [DecidableEq R] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (R → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Tweak × X) R S (Unit × (Fin m → R)) (Option (Fin m × X)) where
  preprocess H := unsaltedPreimgEmb hS (unsaltedPreimgTable (tw ⟨0, hm⟩) H)
  online σ c :=
    pure (some (⟨0, hm⟩, Function.invFun (unsaltedPreimgEmb hS) σ (c.2 ⟨0, hm⟩)))

/-- `unsaltedMtPreimageAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedMtPreimageAdversary {Tweak X R : Type}
    [Fintype X] [Nonempty X] [Fintype R] [DecidableEq R] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (R → X) ≤ 2 ^ S) :
    (unsaltedMtPreimageAdversary hm tw hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_unsaltedMtPreimage_inner {Tweak X R : Type}
    [Fintype X] [Nonempty X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (R → X) ≤ 2 ^ S) (H : Unit × Tweak × X → R) :
    (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
        (if ∃ x : X, H ((), tw ⟨0, hm⟩, x) = y then (1 : ℝ) else 0) ≤
      Pr[(saltedTweakMtPreimageExperiment tw
        ((unsaltedMtPreimageAdversary hm tw hS).online
          ((unsaltedMtPreimageAdversary hm tw hS).preprocess H))).run
        fun q => pure (H q)] := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  simp only [saltedTweakMtPreimageExperiment, unsaltedMtPreimageAdversary, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
    Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  rw [Function.leftInverse_invFun (unsaltedPreimgEmb hS).injective]
  have havg :
      (Fintype.card (Fin m → R) : ℝ)⁻¹ * ∑ ys : Fin m → R,
          (if ∃ x : X, H ((), tw i₀, x) = ys i₀ then (1 : ℝ) else 0) =
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
          (if ∃ x : X, H ((), tw i₀, x) = y then (1 : ℝ) else 0) := by
    have hmap := Probability.PMF.sum_map_mul (PMF.uniformOfFintype (Fin m → R)) (fun ys => ys i₀)
      (fun y => if ∃ x : X, H ((), tw i₀, x) = y then (1 : ℝ) else 0)
    have hproj : (PMF.uniformOfFintype (Fin m → R)).map (fun ys => ys i₀) =
        PMF.uniformOfFintype R := by
      simpa [Function.comp_def] using
        Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin m => R) i₀
    rw [hproj] at hmap
    simpa only [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] using hmap.symm
  rw [← havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∃ x : X, H ((), tw i₀, x) = ys i₀
  · rw [ite_eq_left h, Finset.sum_eq_single (some (i₀, unsaltedPreimgTable (tw i₀) H (ys i₀)))]
    · have hspec : H ((), tw i₀, unsaltedPreimgTable (tw i₀) H (ys i₀)) = ys i₀ := by
        simpa [unsaltedPreimgTable, i₀, h] using Classical.choose_spec h
      simp [i₀, hspec]
    · intro x _ hne
      simp only [i₀] at hne ⊢
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right (t := (1 : ℝ)) (e := (0 : ℝ)) h]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Unsalted multi-target preimage break.** Whenever `1 ≤ m` and `|R → X| ≤ 2 ^ S`, the
zero-query `unsaltedMtPreimageAdversary` succeeds with probability at least
`1 - (1 - 1 / |R|) ^ |X|`. -/
public theorem succProbability_unsaltedMtPreimage_ge {Tweak X R : Type}
    [Fintype Tweak] [DecidableEq Tweak] [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (R → X) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card X ≤
      (Game.succProbability (saltedTweakMtPreimageGame tw
        (unsaltedMtPreimageAdversary hm tw hS)) : ℝ) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  let e : X ↪ Unit × Tweak × X :=
    ⟨fun x => ((), tw ⟨0, hm⟩, x), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  have hsum :
      ∑ H : Unit × Tweak × X → R, (uniformOracle (Unit × Tweak × X) R H).toReal *
          ((Fintype.card R : ℝ)⁻¹ * ∑ y : R, (if ∃ x : X, H (e x) = y then (1 : ℝ) else 0)) =
        1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card X := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpull (y : R) :
        ∑ H : Unit × Tweak × X → R, (uniformOracle (Unit × Tweak × X) R H).toReal *
            ((Fintype.card R : ℝ)⁻¹ * (if ∃ x : X, H (e x) = y then (1 : ℝ) else 0)) =
          (Fintype.card R : ℝ)⁻¹ * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card X) := by
      rw [← prob_uniformOracle_exists_eq e y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => by ring
    simp_rw [hpull, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hR_pos.ne', one_mul]
  rw [← hsum, Game.coe_succProbability, saltedTweakMtPreimageGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  exact Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (prob_unsaltedMtPreimage_inner hm tw hS H) ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Multi-Target Preimage Separation.** At `m = 4`, `X = R = BitString 6`,
`Tweak = Fin 4`, `S = 384`, and `T = 0`: the unsalted (`Salt = Unit`) zero-query adversary
succeeds with probability `≥ 1 / 2`, whereas every `(384, 0)`-`AI-ROM` adversary with
`Salt = BitString 12` succeeds with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_mtPreimage_separation :
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedMtPreimageAdversary (Tweak := Fin 4) (by decide : 1 ≤ 4) id hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedTweakMtPreimageGame (id : Fin 4 → Fin 4)
          (unsaltedMtPreimageAdversary (by decide : 1 ≤ 4) id hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 12 × Fin 4 × BitString 6) (BitString 6) 384
        (BitString 12 × (Fin 4 → BitString 6)) (Option (Fin 4 × BitString 6))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTweakMtPreimageGame (id : Fin 4 → Fin 4) A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
      rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
        show 6 * 2 ^ 6 = 384 by norm_num]
    refine ⟨hS, isQueryBounded_unsaltedMtPreimageAdversary (by decide : 1 ≤ 4) id hS, ?_⟩
    have hpre := succProbability_unsaltedMtPreimage_ge (Tweak := Fin 4) (by decide : 1 ≤ 4) id hS
    have hpow : (1 - 1 / (Fintype.card (BitString 6) : ℝ)) ^ Fintype.card (BitString 6) ≤
        1 / 2 := by
      refine one_sub_pow_le_half ?_ (by simp [BitString])
      rw [show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString]]
      norm_num
    linarith
  · intro A hA
    have h := airom_saltedTweakMtPreimage_le_two (tw := (id : Fin 4 → Fin 4))
      Function.injective_id A hA (P := 388) (slack := 4) (by norm_num) (by norm_num)
    have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hR : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK, hR, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end UnsaltedPreimage

/-! ### Salted vs. Unsalted Multi-Target Second-Preimage Separation -/

section UnsaltedSecondPreimage

private noncomputable def unsaltedSecEmb {X : Type} [Fintype X] [DecidableEq X] {S : ℕ}
    (hS : Fintype.card (X → X) ≤ 2 ^ S) : (X → X) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def unsaltedSecTable {Tweak X R : Type}
    (tw₀ : Tweak) (H : Unit × Tweak × X → R) : X → X :=
  open scoped Classical in
  fun x =>
    if h : ∃ x' : X, x' ≠ x ∧ H ((), tw₀, x') = H ((), tw₀, x) then Classical.choose h
    else x

/-- Zero-query preprocessing adversary against unsalted (`Salt = Unit`) multi-target
second-preimage resistance: stores a sibling map `X → X` for `H ((), tw₀, ·)`. -/
public noncomputable def unsaltedMtSecPreimageAdversary {Tweak X R : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Tweak × X) R S (Unit × (Fin m → X)) (Option (Fin m × X)) where
  preprocess H := unsaltedSecEmb hS (unsaltedSecTable (tw ⟨0, hm⟩) H)
  online σ c :=
    pure (some (⟨0, hm⟩, Function.invFun (unsaltedSecEmb hS) σ (c.2 ⟨0, hm⟩)))

/-- `unsaltedMtSecPreimageAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedMtSecPreimageAdversary {Tweak X R : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    (unsaltedMtSecPreimageAdversary (R := R) hm tw hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_unsaltedMtSecPreimage_inner {Tweak X R : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq R] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (X → X) ≤ 2 ^ S) (H : Unit × Tweak × X → R) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
        (if ∃ x' : X, x' ≠ x ∧ H ((), tw ⟨0, hm⟩, x') = H ((), tw ⟨0, hm⟩, x)
          then (1 : ℝ) else 0) ≤
      Pr[(saltedTweakMtSecPreimageExperiment tw
        ((unsaltedMtSecPreimageAdversary (R := R) hm tw hS).online
          ((unsaltedMtSecPreimageAdversary (R := R) hm tw hS).preprocess H))).run
        fun q => pure (H q)] := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  simp only [saltedTweakMtSecPreimageExperiment, unsaltedMtSecPreimageAdversary, run_bind,
    run_sample, run_query, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
    Nat.cast_one, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  rw [Function.leftInverse_invFun (unsaltedSecEmb hS).injective]
  have havg :
      (Fintype.card (Fin m → X) : ℝ)⁻¹ * ∑ xs : Fin m → X,
          (if ∃ x' : X, x' ≠ xs i₀ ∧ H ((), tw i₀, x') = H ((), tw i₀, xs i₀)
            then (1 : ℝ) else 0) =
        (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          (if ∃ x' : X, x' ≠ x ∧ H ((), tw i₀, x') = H ((), tw i₀, x) then (1 : ℝ) else 0) := by
    have hmap := Probability.PMF.sum_map_mul (PMF.uniformOfFintype (Fin m → X)) (fun xs => xs i₀)
      (fun x => if ∃ x' : X, x' ≠ x ∧ H ((), tw i₀, x') = H ((), tw i₀, x)
        then (1 : ℝ) else 0)
    have hproj : (PMF.uniformOfFintype (Fin m → X)).map (fun xs => xs i₀) =
        PMF.uniformOfFintype X := by
      simpa [Function.comp_def] using
        Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin m => X) i₀
    rw [hproj] at hmap
    simpa only [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] using hmap.symm
  rw [← havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∃ x' : X, x' ≠ xs i₀ ∧ H ((), tw i₀, x') = H ((), tw i₀, xs i₀)
  · rw [ite_eq_left h]
    have hspec : unsaltedSecTable (tw i₀) H (xs i₀) ≠ xs i₀ ∧
        H ((), tw i₀, unsaltedSecTable (tw i₀) H (xs i₀)) = H ((), tw i₀, xs i₀) := by
      simpa [unsaltedSecTable, h] using Classical.choose_spec h
    simp [i₀, hspec]
  · rw [ite_eq_right (t := (1 : ℝ)) (e := (0 : ℝ)) h]
    exact ENNReal.toReal_nonneg

private theorem prob_uniformOracle_exists_sibling {Tweak X R : Type}
    [Fintype Tweak] [DecidableEq Tweak] [Fintype X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] (tw₀ : Tweak) (x : X) :
    ∑ H : Unit × Tweak × X → R, (uniformOracle (Unit × Tweak × X) R H).toReal *
        (if ∃ x' : X, x' ≠ x ∧ H ((), tw₀, x') = H ((), tw₀, x) then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card R : ℝ)) ^ (Fintype.card X - 1) := by
  classical
  let e : {x' : X // x' ≠ x} ↪ Unit × Tweak × X :=
    ⟨fun z => ((), tw₀, z.val), fun _ _ h => Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let O₀ : BitFixingOracle (Unit × Tweak × X) R 0 :=
    ⟨∅, Nat.zero_le 0, fun _ => Classical.choice ‹Nonempty R›⟩
  let pred (H : Unit × Tweak × X → R) : ℝ :=
    if ∃ x' : X, x' ≠ x ∧ H ((), tw₀, x') = H ((), tw₀, x) then 1 else 0
  have hres := congrArg (fun ν : PMF (Unit × Tweak × X → R) => ∑ H, (ν H).toReal * pred H)
    (O₀.toPMF_bind_update_uniform (x := ((), tw₀, x)) (Finset.notMem_empty _)).symm
  rw [emptyBitFixingOracle_toPMF] at hres
  have hupd_eq (H : Unit × Tweak × X → R) (y : R) :
      pred (Function.update H ((), tw₀, x) y) =
        if ∃ z : {x' : X // x' ≠ x}, H (e z) = y then 1 else 0 :=
    if_congr
      ⟨fun ⟨x', hne, hEq⟩ => ⟨⟨x', hne⟩, by
          change H ((), tw₀, x') = y
          simpa [hne] using hEq⟩,
       fun ⟨⟨x', hne⟩, hEq⟩ => ⟨x', hne, by
          change H ((), tw₀, x') = y at hEq
          simpa [hne] using hEq⟩⟩ rfl rfl
  have hR_ne : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  have hinner (H₀ : Unit × Tweak × X → R) :
      ∑ H, ((PMF.uniformOfFintype R).map (Function.update H₀ ((), tw₀, x)) H).toReal * pred H =
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R, pred (Function.update H₀ ((), tw₀, x) y) := by
    simpa only [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] using
      Probability.PMF.sum_map_mul (PMF.uniformOfFintype R) (Function.update H₀ ((), tw₀, x)) pred
  change ∑ H, (uniformOracle (Unit × Tweak × X) R H).toReal * pred H = _
  rw [hres]
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hinner, hupd_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ y : R, ∑ H₀, (uniformOracle (Unit × Tweak × X) R H₀).toReal *
        ((Fintype.card R : ℝ)⁻¹ * if ∃ z : {x' : X // x' ≠ x}, H₀ (e z) = y then 1 else 0) =
      (Fintype.card R : ℝ)⁻¹ * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ (Fintype.card X - 1)) from
    fun y => by
      have hy := prob_uniformOracle_exists_eq e y
      simp only [Fintype.card_subtype_compl, Fintype.card_unique] at hy
      rw [← hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hR_ne, one_mul]

/-- **Unsalted multi-target second-preimage break.** Whenever `1 ≤ m` and `|X → X| ≤ 2 ^ S`,
the zero-query `unsaltedMtSecPreimageAdversary` succeeds with probability at least
`1 - (1 - 1 / |R|) ^ (|X| - 1)`. -/
public theorem succProbability_unsaltedMtSecPreimage_ge {Tweak X R : Type}
    [Fintype Tweak] [DecidableEq Tweak] [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S m : ℕ} (hm : 1 ≤ m)
    (tw : Fin m → Tweak) (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card R : ℝ)) ^ (Fintype.card X - 1) ≤
      (Game.succProbability (saltedTweakMtSecPreimageGame tw
        (unsaltedMtSecPreimageAdversary (R := R) hm tw hS)) : ℝ) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let i₀ : Fin m := ⟨0, hm⟩
  have hsum :
      ∑ H : Unit × Tweak × X → R, (uniformOracle (Unit × Tweak × X) R H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            if ∃ x' : X, x' ≠ x ∧ H ((), tw i₀, x') = H ((), tw i₀, x) then (1 : ℝ) else 0) =
        1 - (1 - 1 / (Fintype.card R : ℝ)) ^ (Fintype.card X - 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hX_pos.ne', one_mul])
    rw [← prob_uniformOracle_exists_sibling (tw i₀) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← hsum, Game.coe_succProbability, saltedTweakMtSecPreimageGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  exact Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (prob_unsaltedMtSecPreimage_inner hm tw hS H) ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Multi-Target Second-Preimage Separation.** At `m = 4`,
`X = R = BitString 6`, `Tweak = Fin 4`, `S = 384`, and `T = 0`: the unsalted (`Salt = Unit`)
zero-query adversary succeeds with probability `≥ 1 / 2`, whereas every `(384, 0)`-`AI-ROM`
adversary with `Salt = BitString 12` succeeds with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_mtSecPreimage_separation :
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedMtSecPreimageAdversary (Tweak := Fin 4) (R := BitString 6)
        (by decide : 1 ≤ 4) id hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedTweakMtSecPreimageGame (id : Fin 4 → Fin 4)
          (unsaltedMtSecPreimageAdversary (R := BitString 6) (by decide : 1 ≤ 4) id hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 12 × Fin 4 × BitString 6) (BitString 6) 384
        (BitString 12 × (Fin 4 → BitString 6)) (Option (Fin 4 × BitString 6))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTweakMtSecPreimageGame (id : Fin 4 → Fin 4) A) : ℝ) <
        1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
      rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
        show 6 * 2 ^ 6 = 384 by norm_num]
    refine ⟨hS, isQueryBounded_unsaltedMtSecPreimageAdversary (by decide : 1 ≤ 4) id hS, ?_⟩
    have hsec := succProbability_unsaltedMtSecPreimage_ge (Tweak := Fin 4) (R := BitString 6)
      (by decide : 1 ≤ 4) id hS
    have hcard : Fintype.card (BitString 6) = 64 := by simp [BitString]
    rw [hcard] at hsec
    have hpow : (1 - 1 / (64 : ℝ)) ^ 63 ≤ 1 / 2 := by
      have hexp : (1 - 1 / (64 : ℝ)) ^ 63 ≤ Real.exp (-(63 / 64 : ℝ)) := by
        calc (1 - 1 / (64 : ℝ)) ^ 63
            ≤ (Real.exp (-(1 / 64 : ℝ))) ^ 63 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]) _
          _ = Real.exp (-(63 / 64 : ℝ)) := by
                rw [← Real.exp_natCast_mul]
                congr 1
                norm_num
      have hge : (2 : ℝ) ≤ Real.exp (63 / 64 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 63 / 64) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hsum
        norm_num at hsum
        linarith
      refine hexp.trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos hge
    linarith
  · intro A hA
    have h := airom_saltedTweakMtSecPreimage_le_two (tw := (id : Fin 4 → Fin 4))
      Function.injective_id A hA (P := 776) (slack := 4) (by norm_num) (by norm_num)
    have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hX : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK, hX, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end UnsaltedSecondPreimage

/-! ### Non-Vacuity and Boundary Witnesses -/

private example :
    Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 2 × Fin 1 × Fin 4) (Fin 4) 0)
      (saltedTweakMtPreimageExperiment Fin.elim0) fun _ => pure none) = 0 :=
  bfrom_saltedTweakMtPreimage_zero_targets _ _ _

private example :
    Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 2 × Fin 1 × Fin 4) (Fin 4) 0)
      (saltedTweakMtSecPreimageExperiment Fin.elim0) fun _ => pure none) = 0 :=
  bfrom_saltedTweakMtSecPreimage_zero_targets _ _ _

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 2 × Fin 4 × Fin 4) (Fin 4) 0)
      (saltedTweakMtPreimageExperiment (id : Fin 4 → Fin 4)) fun _ => pure none) : ℝ) ≤ 1 / 4 :=
  (bfrom_saltedTweakMtPreimage_le _ Function.injective_id _ fun _ => .pure _ 0).trans_eq (by simp)

private example
    (A : AIROMAdversary (BitString 12 × Fin 64 × BitString 9) (BitString 9) 4
      (BitString 12 × (Fin 64 → BitString 9)) (Option (Fin 64 × BitString 9)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedTweakMtPreimageGame (id : Fin 64 → Fin 64) A) : ℝ) < 1 := by
  have h := airom_saltedTweakMtPreimage_le_two (tw := (id : Fin 64 → Fin 64))
    Function.injective_id A hA (P := 16) (slack := 4) (by norm_num) (by norm_num)
  have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hR : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hK, hR, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (BitString 12 × Fin 64 × BitString 9) (BitString 9) 4
      (BitString 12 × (Fin 64 → BitString 9)) (Option (Fin 64 × BitString 9)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedTweakMtSecPreimageGame (id : Fin 64 → Fin 64) A) : ℝ) < 1 := by
  have h := airom_saltedTweakMtSecPreimage_le_two (tw := (id : Fin 64 → Fin 64))
    Function.injective_id A hA (P := 24) (slack := 4) (by norm_num) (by norm_num)
  have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hR : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hK, hR, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (BitString 12 × Fin 4 × BitString 9) (BitString 9) 4
      (BitString 12 × (Fin 4 → BitString 9) × (Fin 4 → BitString 9))
      (Option (Fin 4 × BitString 9)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability
      (saltedTweakMtSecPreimageWithDigestsGame (id : Fin 4 → Fin 4) A) : ℝ) < 1 := by
  have h := airom_saltedTweakMtSecPreimageWithDigests_le_two (tw := (id : Fin 4 → Fin 4))
    Function.injective_id A hA (P := 48) (slack := 4) (by norm_num) (by norm_num)
  have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hR : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hK, hR, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (Fin 1 × Fin 64 × BitString 9) (BitString 9) 0
      (Fin 1 × (Fin 64 → BitString 9)) (Option (Fin 64 × BitString 9)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedTweakMtPreimageGame (id : Fin 64 → Fin 64) A) : ℝ) < 1 := by
  have h := airom_saltedTweakMtPreimage_zero_advice Function.injective_id A hA
  have hR : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  rw [hR] at h
  exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM.SaltedTweakHash
