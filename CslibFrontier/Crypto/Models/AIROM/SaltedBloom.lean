/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Engine
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Bloom Filter Security in the `AI-ROM`

This module lifts the `BF-ROM` false-positive bound from
`CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Engine` to the auxiliary-input random oracle model
(`AI-ROM`), derives an asymptotic `Negligible` security theorem, proves the zero-query unsalted
preprocessing attack lower bound, and exhibits a concrete salted-vs-unsalted separation witness.

## Main results

* `Cslib.Crypto.AIROM.SaltedBloom.airom_saltedBloom_le`: concrete `(S, T)`-`AI-ROM` bound for
  arbitrary real `slack` and `1 <= P`.
* `Cslib.Crypto.AIROM.SaltedBloom.airom_saltedBloom_le_two`: standard-regime bound under
  `(S + slack) * (T + (D.card + 1) * k) <= P`, valid for arbitrary real `slack`.
* `Cslib.Crypto.AIROM.SaltedBloom.negligible_airom_saltedBloom`: asymptotic `Negligible` corollary
  with eventual hypotheses (`Filter.Eventually`) on `D`, `k`, `m`, `Salt`, and `A`.
* `Cslib.Crypto.AIROM.SaltedBloom.succProbability_unsaltedBloomAdversary_ge`: zero-query unsalted
  attack lower bound `1 - (1 - 1 / m ^ k) ^ (|X| - D.card)`.
* `Cslib.Crypto.AIROM.SaltedBloom.salted_vs_unsalted_bloom_separation`: concrete separation on
  `X = BitString 10`, `D = {0}`, `k = 3`, `m = 8`, `S = 10`, `T = 0` (`>= 1/2` unsalted vs `< 1/4`
  with `Salt = BitString 20`).
-/

public section

namespace Cslib.Crypto.AIROM.SaltedBloom

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### `AI-ROM` Presampling Lifts -/

section AIROM

variable {Salt X : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X]

/-- **AI-ROM Salted Bloom Filter Bound.** For any `1 <= P` and arbitrary real `slack`, every
`(S, T)`-`AI-ROM` adversary finds an accepted non-member `x not in D` with probability at most
`exp(log 2 * (S + slack) * (T + (D.card + 1) * k) / P) *
  (P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k) + 2 ^ (-slack)`. -/
theorem airom_saltedBloom_le {k m S T P : ℕ} [Nonempty (Fin m)] (D : Finset X)
    (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + (D.card + 1) * k : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · unfold saltedBloomGame
    exact airom_to_bfrom_search_of_le (saltedBloomExp k m D)
      (fun _ hB => isQueryBounded_saltedBloomExp D hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedBloom_le D O (A.online σ) (hA.online_bounded σ)
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hprob : (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one (saltedBloomGame k m D A)
    have hnn : 0 ≤ Real.exp
        (Real.log 2 * ((S : ℝ) + slack) * ((T + (D.card + 1) * k : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) := by
      positivity
    linarith

/-- **AI-ROM Salted Bloom Filter Bound in the Standard Regime.** For arbitrary real `slack` and
`(S + slack) * (T + (D.card + 1) * k) <= P` (including `T = k = P = 0`), every `(S, T)`-`AI-ROM`
adversary finds an accepted non-member `x not in D` with probability at most
`2 * (P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k) + 2 ^ (-slack)`. -/
theorem airom_saltedBloom_le_two {k m S T P : ℕ} [Nonempty (Fin m)] (D : Finset X)
    (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) (hA : A.IsQueryBounded T)
    (slack : ℝ) (hregime : ((S : ℝ) + slack) * ((T + (D.card + 1) * k : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card Salt : ℝ≥0) +
      (T + 1 : ℝ≥0) * (min (1 : ℝ≥0) (((D.card * k : ℕ) : ℝ≥0) / (m : ℝ≥0))) ^ k
    have hbf : (bfromMaxSucc (Salt × Fin k × X) (Fin m) P T (saltedBloomExp k m D) : ℝ) ≤
        (P : ℝ) / (Fintype.card Salt : ℝ) +
          (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
      have hle : bfromMaxSucc (Salt × Fin k × X) (Fin m) P T (saltedBloomExp k m D) ≤ bound :=
        bfromMaxSucc_le fun O B hB => by
          rw [← NNReal.coe_le_coe]
          simpa [bound] using bfrom_saltedBloom_le D O B hB
      simpa [bound] using NNReal.coe_le_coe.mpr hle
    unfold saltedBloomGame
    exact (airom_to_bfrom_search_two (saltedBloomExp k m D)
      (fun _ hB => isQueryBounded_saltedBloomExp D hB) A hA hslack hregime).trans
      (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hprob : (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one (saltedBloomGame k m D A)
    have hnn : 0 ≤ 2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
        (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) := by
      positivity
    linarith

end AIROM

/-! ### Asymptotic `AI-ROM` Security -/

/-- **Asymptotic `AI-ROM` Salted Bloom Filter Security.** For polynomially bounded `n, k, T`,
eventual bounds `D.card <= n`, `lam <= k`, `2 * n * k <= m`, `2 ^ lam <= |Salt|`, negligible
advice-to-salt ratio `S / |Salt|`, and eventually `T`-query adversaries `A`, the false-positive
probability is negligible. -/
theorem negligible_airom_saltedBloom {Salt X : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, Fintype (X lam)] [∀ lam, DecidableEq (X lam)]
    {k m n S T : ℕ → ℕ} [∀ lam, Nonempty (Fin (m lam))]
    (D : ∀ lam, Finset (X lam))
    (hn : PolynomiallyBounded n) (hk : PolynomiallyBounded k) (hT : PolynomiallyBounded T)
    (hD : ∀ᶠ lam in Filter.atTop, (D lam).card ≤ n lam)
    (hk_lb : ∀ᶠ lam in Filter.atTop, lam ≤ k lam)
    (hm_lb : ∀ᶠ lam in Filter.atTop, 2 * n lam * k lam ≤ m lam)
    (hSalt : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (Salt lam))
    (hS : Negligible (fun lam => (S lam : ℝ≥0) / (Fintype.card (Salt lam) : ℝ≥0)))
    (A : ∀ lam, AIROMAdversary (Salt lam × Fin (k lam) × X lam) (Fin (m lam)) (S lam)
      (Salt lam) (X lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability
      (saltedBloomGame (k lam) (m lam) (D lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam => T lam + (n lam + 1) * k lam
  have hpoly : PolynomiallyBounded poly := hT.add ((hn.add (.const 1)).mul hk)
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedBloomGame (k lam) (m lam) (D lam) (A lam)) : ℝ) ≤
        2 * ((poly lam : ℝ) * ((S lam : ℝ) / (Fintype.card (Salt lam) : ℝ)) +
            (poly lam : ℝ) * (((lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) +
            ((T lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) +
          ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hD, hk_lb, hm_lb, hSalt, hA] with lam hDn hkL hmL hSaltL hAL
    set P : ℕ := (S lam + (lam + 1)) * (T lam + ((D lam).card + 1) * k lam)
    have hb := airom_saltedBloom_le_two (P := P) (D lam) (A lam) hAL ((lam + 1 : ℕ) : ℝ)
      (by
        dsimp only [P]
        push_cast
        exact le_rfl)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have htexp : ((T lam + ((D lam).card + 1) * k lam : ℕ) : ℝ) ≤ (poly lam : ℝ) := by
      dsimp only [poly]
      exact_mod_cast (by gcongr : T lam + ((D lam).card + 1) * k lam ≤ T lam + (n lam + 1) * k lam)
    have hSalt' : (2 : ℝ) ^ lam ≤ (Fintype.card (Salt lam) : ℝ) := by exact_mod_cast hSaltL
    have ht1 : (P : ℝ) / (Fintype.card (Salt lam) : ℝ) ≤
        (poly lam : ℝ) * ((S lam : ℝ) / (Fintype.card (Salt lam) : ℝ)) +
          (poly lam : ℝ) * (((lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) := by
      calc _ = ((T lam + ((D lam).card + 1) * k lam : ℕ) : ℝ) *
              ((S lam : ℝ) / (Fintype.card (Salt lam) : ℝ) +
                ((lam + 1 : ℕ) : ℝ) / (Fintype.card (Salt lam) : ℝ)) := by
            dsimp only [P]
            push_cast
            ring
        _ ≤ (poly lam : ℝ) * ((S lam : ℝ) / (Fintype.card (Salt lam) : ℝ) +
              ((lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) := by gcongr
        _ = _ := by ring
    have hm_pos : (0 : ℝ) < (m lam : ℝ) := by
      exact_mod_cast (by simpa using Fintype.card_pos (α := Fin (m lam)) : 0 < m lam)
    have hfrac : min 1 ((((D lam).card * k lam : ℕ) : ℝ) / (m lam : ℝ)) ≤ (1 / 2 : ℝ) :=
      (min_le_right _ _).trans <| (div_le_iff₀ hm_pos).mpr <| by
        have hnat : 2 * ((D lam).card * k lam) ≤ m lam :=
          (by ring : _ = 2 * (D lam).card * k lam).trans_le
            ((by gcongr : _ ≤ 2 * n lam * k lam).trans hmL)
        linarith [show (2 : ℝ) * (((D lam).card * k lam : ℕ) : ℝ) ≤ (m lam : ℝ) by
          exact_mod_cast hnat]
    have hpow : (min 1 ((((D lam).card * k lam : ℕ) : ℝ) / (m lam : ℝ))) ^ k lam ≤
        ((2 : ℝ) ^ lam)⁻¹ :=
      (pow_le_pow_left₀ (by positivity) hfrac _).trans <|
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkL).trans_eq (by rw [one_div, inv_pow])
    have ht2 : (T lam + 1 : ℝ) * (min 1 ((((D lam).card * k lam : ℕ) : ℝ) / (m lam : ℝ))) ^ k lam ≤
        ((T lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
      rw [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  negligible eventually hle

/-! ### Unsalted Zero-Query Preprocessing Attack and Separation -/

/-- Under a uniform oracle `g : Fin k x X -> Fin m` and a target bit set `S` (with `k = 0` or
`1 <= S.card`), some non-member `x not in D` has all `k` probes in `S` with probability at least
`1 - (1 - 1 / m ^ k) ^ (|X| - D.card)`. -/
theorem prob_exists_accepted_ge {X : Type} [Fintype X] [DecidableEq X]
    {k m : ℕ} [Nonempty (Fin m)] (D : Finset X) (S : Finset (Fin m))
    (hS : k = 0 ∨ 1 ≤ S.card) :
    1 - (1 - 1 / (m : ℝ) ^ k) ^ (Fintype.card X - D.card) ≤
      Pr[uniformOracle (Fin k × X) (Fin m),
        {g | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ S}] := by
  let e : ↥(Dᶜ) × Fin k ↪ Fin k × X :=
    ⟨fun p => (p.2, p.1.val), fun _ _ h =>
      Prod.ext (Subtype.ext (Prod.mk.inj h).2) (Prod.mk.inj h).1⟩
  let eqv : (↥(Dᶜ) × Fin k → Fin m) ≃ (Fin Dᶜ.card → Fin k → Fin m) :=
    (Equiv.curry ↥(Dᶜ) (Fin k) (Fin m)).trans
      (Equiv.piCongrLeft' (fun _ => Fin k → Fin m) (Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)))
  let E : Set (Fin k → Fin m) := {v | ∀ i : Fin k, v i ∈ (S : Set (Fin m))}
  have hpre : {g : Fin k × X → Fin m | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ S} =
      (fun g => eqv fun p => g (e p)) ⁻¹' {w | ∃ j : Fin Dᶜ.card, w j ∈ E} := by
    ext g
    refine ⟨fun ⟨x, hx, hg⟩ => ⟨Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ) ⟨x, hx⟩,
      fun i => ?_⟩, fun ⟨j, hj⟩ =>
        ⟨((Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)).symm j).val,
          ((Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)).symm j).property, fun i => hj i⟩⟩
    change g (e (((Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)).symm
      (Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ) ⟨x, hx⟩)), i)) ∈ S
    rw [Equiv.symm_apply_apply]
    exact hg i
  have hE_eq : (PMF.uniformOfFintype (Fin k → Fin m)).toOuterMeasure E =
      ((S.card : ℝ≥0∞) / (m : ℝ≥0∞)) ^ k := by
    have h1 := Probability.PMF.toOuterMeasure_iid_forall (PMF.uniformOfFintype (Fin m)) S k
    rw [Probability.PMF.iid_uniformOfFintype] at h1
    rw [h1, Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin]
    congr 2
    exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun r => by simp))
  have hmap : (uniformOracle (Fin k × X) (Fin m)).map (fun g => eqv fun p => g (e p)) =
      Probability.PMF.iid (PMF.uniformOfFintype (Fin k → Fin m)) Dᶜ.card := by
    change (PMF.uniformOfFintype (Fin k × X → Fin m)).map (eqv ∘ fun g p => g (e p)) = _
    rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
      Probability.PMF.uniformOfFintype_map_equiv eqv, Probability.PMF.iid_uniformOfFintype]
  have hex := Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype (Fin k → Fin m)) E Dᶜ.card
  rw [← hmap, PMF.toOuterMeasure_map_apply, ← hpre, hE_eq] at hex
  have hle1 : ((S.card : ℝ≥0∞) / (m : ℝ≥0∞)) ^ k ≤ 1 := pow_le_one₀ (by positivity)
    (ENNReal.div_le_of_le_mul (by
      rw [one_mul]
      exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)))
  have hsub : 1 - (1 - ((S.card : ℝ) / (m : ℝ)) ^ k) ^ Dᶜ.card =
      Pr[uniformOracle (Fin k × X) (Fin m), {g | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ S}] := by
    ennreal_to_real using hex.symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)
  have hp_lb : 1 / (m : ℝ) ^ k ≤ ((S.card : ℝ) / (m : ℝ)) ^ k :=
    hS.elim (fun hk => by simp [hk]) fun hS1 =>
      (by rw [one_div, ← inv_pow, ← one_div] : _ = (1 / (m : ℝ)) ^ k).trans_le
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hS1)
          hm_pos.le) k)
  have hp_ub : ((S.card : ℝ) / (m : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one hm_pos).mpr
      (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)))
  rw [← hsub, ← Finset.card_compl]
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr hp_ub) (by linarith :
    1 - ((S.card : ℝ) / (m : ℝ)) ^ k ≤ 1 - 1 / (m : ℝ) ^ k) Dᶜ.card]

/-- Whenever an unsalted oracle `H` admits a false positive outside `D`, the zero-query
`unsaltedBloomAdversary` outputs an accepted non-member with probability `1`. -/
theorem unsaltedBloomAdversary_wins_of_exists {X : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {k m S : ℕ}
    (D : Finset X) (hS : Fintype.card X ≤ 2 ^ S) (H : Unit × Fin k × X → Fin m)
    (hex : ∃ x ∈ Dᶜ, bloomAccepts H () D x) :
    ProbComp.eval ((saltedBloomExp k m D ((unsaltedBloomAdversary D hS).online
      ((unsaltedBloomAdversary D hS).preprocess H))).run fun q => pure (H q)) =
      PMF.pure true := by
  classical
  let emb : X ↪ BitString S := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))
  obtain ⟨x, hxD, hacc⟩ := hex
  have hx : ∃ y : X, y ∉ D ∧ bloomAccepts H () D y := ⟨x, Finset.mem_compl.mp hxD, hacc⟩
  obtain ⟨hnot, hacc'⟩ := Classical.choose_spec hx
  unfold saltedBloomExp
  simp only [run_bind, run_sample, run_bloomCheck, unsaltedBloomAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
    (PMF.bind_const _ _)
  rw [Function.leftInverse_invFun emb.injective, dite_eq_left hx]
  simp [hnot, hacc']

private theorem empty_bfrom_eq_uniform {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (O : BitFixingOracle D R 0) (he : O.fixed = ∅) :
    O.toPMF = uniformOracle D R := by
  ext H
  have hcyl := O.toPMF_cylinder_toReal (J := Finset.univ) (by simp [he]) H
  have hset : {H' : D → R | ∀ x ∈ Finset.univ, H' x = H x} = {H} :=
    Set.ext fun H' => by simp [funext_iff]
  rw [hset, PMF.toOuterMeasure_apply_singleton] at hcyl
  have hreal : (O.toPMF H).toReal = (uniformOracle D R H).toReal := by
    rw [hcyl, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_fun, Nat.cast_pow, one_div, Finset.card_univ]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal

/-- **Unsalted Bloom Filter Fixed-Advice Break.** Without salt (`Salt = Unit`), whenever
`|X| <= 2 ^ S` and either `k = 0` or `D` is nonempty, the zero-query `unsaltedBloomAdversary`
finds an accepted non-member `x not in D` with probability at least
`1 - (1 - 1 / m ^ k) ^ (|X| - D.card)`. -/
theorem succProbability_unsaltedBloomAdversary_ge {X : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {k m S : ℕ} [Nonempty (Fin m)]
    (D : Finset X) (hS : Fintype.card X ≤ 2 ^ S) (hnonempty : k = 0 ∨ D.Nonempty) :
    1 - (1 - 1 / (m : ℝ) ^ k) ^ (Fintype.card X - D.card) ≤
      (Game.succProbability (saltedBloomGame (Salt := Unit) k m D
        (unsaltedBloomAdversary D hS)) : ℝ) := by
  classical
  let O₀ : BitFixingOracle (Unit × Fin k × X) (Fin m) 0 :=
    ⟨∅, le_rfl, fun _ =>
      ⟨0, by exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)⟩⟩
  have hO₀ : O₀.toPMF = uniformOracle (Unit × Fin k × X) (Fin m) :=
    empty_bfrom_eq_uniform O₀ rfl
  have hgame_ge : Pr[uniformOracle (Unit × Fin k × X) (Fin m),
      {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x}] ≤
      (Game.succProbability (saltedBloomGame (Salt := Unit) k m D
        (unsaltedBloomAdversary D hS)) : ℝ) := by
    have henn : (uniformOracle (Unit × Fin k × X) (Fin m)).toOuterMeasure
        {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x} ≤
        saltedBloomGame (Salt := Unit) k m D (unsaltedBloomAdversary D hS) true := by
      rw [PMF.toOuterMeasure_apply, saltedBloomGame, airomGame]
      refine (Probability.PMF.bind_apply_mono_on_support
        (f := fun H => if ∃ x ∈ Dᶜ, bloomAccepts H () D x then PMF.pure true else PMF.pure false)
        _ true fun H _ => ?_).trans_eq' ?_
      · by_cases hx : ∃ x ∈ Dᶜ, bloomAccepts H () D x
        · rw [unsaltedBloomAdversary_wins_of_exists D hS H hx, ite_eq_left hx]
        · rw [ite_eq_right hx]
          simp
      · rw [PMF.bind_apply]
        refine tsum_congr fun H => ?_
        by_cases hx : ∃ x ∈ Dᶜ, bloomAccepts H () D x
        · have hx' : H ∈ {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x} := hx
          rw [Set.indicator_of_mem hx', ite_eq_left hx, PMF.pure_apply_self, mul_one]
        · have hx' : H ∉ {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x} := hx
          rw [Set.indicator_of_notMem hx', ite_eq_right hx,
            PMF.pure_apply_of_ne _ _ (by decide), mul_zero]
    ennreal_to_real using henn
  have hplant := congrArg (fun ν : PMF (Unit × Fin k × X → Fin m) =>
    Pr[ν, {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x}])
    (toPMF_bind_plantNonMembers O₀ () D (fun _ h => by simp [O₀] at h)).symm
  rw [hO₀] at hplant
  refine le_trans ?_ hgame_ge
  rw [hplant, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Probability.PMF.toOuterMeasure_ne_top _ _),
    tsum_fintype]
  refine (Finset.sum_le_sum fun H _ => ?_).trans_eq'
    (by
      rw [← Finset.sum_mul,
        Probability.PMF.sum_toReal (uniformOracle (Unit × Fin k × X) (Fin m)), one_mul])
  rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply,
    show (plantNonMembers () D H) ⁻¹' {H' | ∃ x ∈ Dᶜ, bloomAccepts H' () D x} =
      {g | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ bloomBits H () D} by
      ext g
      exact exists_congr fun x => and_congr_right fun hx => forall_congr' fun i => by
        simp [bloomBits_plantNonMembers, plantNonMembers, Finset.mem_compl.mp hx]]
  exact mul_le_mul_of_nonneg_left (prob_exists_accepted_ge D (bloomBits H () D) <|
    hnonempty.elim Or.inl fun ⟨y, hy⟩ =>
      if hk0 : k = 0 then Or.inl hk0
      else Or.inr (Finset.card_pos.mpr ⟨H ((), ⟨0, Nat.pos_of_ne_zero hk0⟩, y),
        bloomAccepts_of_mem H () hy ⟨0, Nat.pos_of_ne_zero hk0⟩⟩)) ENNReal.toReal_nonneg

/-! ### Concrete Separation Witness -/

/-- **Salted vs. Unsalted Bloom Filter Separation.** On `X = BitString 10`, `D = {0}`, `k = 3`,
`m = 8`, `S = 10`, and `T = 0` online queries: the zero-query `unsaltedBloomAdversary` breaks the
unsalted (`Salt = Unit`) Bloom filter with probability at least `1 / 2`, whereas every
`(10, 0)`-`AI-ROM` adversary against the salted filter with `Salt = BitString 20` succeeds with
probability strictly below `1 / 4`. -/
theorem salted_vs_unsalted_bloom_separation :
    let D : Finset (BitString 10) := {fun _ => false}
    (∃ (hS : Fintype.card (BitString 10) ≤ 2 ^ 10),
      (unsaltedBloomAdversary (k := 3) (m := 8) D hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedBloomGame (Salt := Unit) 3 8 D
          (unsaltedBloomAdversary (k := 3) (m := 8) D hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 20 × Fin 3 × BitString 10) (Fin 8) 10
        (BitString 20) (BitString 10)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedBloomGame 3 8 D A) : ℝ) < 1 / 4) := by
  intro D
  constructor
  · have hS : Fintype.card (BitString 10) ≤ 2 ^ 10 := by simp
    refine ⟨hS, isQueryBounded_unsaltedBloomAdversary D hS, ?_⟩
    have h := succProbability_unsaltedBloomAdversary_ge (k := 3) (m := 8) D hS
      (Or.inr (Finset.singleton_nonempty _))
    have hcard : Fintype.card (BitString 10) - D.card = 1023 := by simp [D]
    rw [hcard] at h
    rw [Game.coe_succProbability]
    push_cast at h
    have hhalf := one_sub_pow_le_half (p := (1 : ℝ) / (8 : ℝ) ^ 3) (k := 1023)
      (by norm_num) (by norm_num)
    exact (by norm_num : (1 / 2 : ℝ) = 1 - 1 / 2).trans_le
      ((sub_le_sub_left hhalf 1).trans (by simpa using h))
  · intro A hA
    have hD_card : D.card = 1 := Finset.card_singleton _
    have h := airom_saltedBloom_le_two (k := 3) (m := 8) (S := 10) (T := 0) (P := 84)
      D A hA 4 (by
        rw [hD_card]
        norm_num)
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card (n := 20)
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hD_card, h2pow] at h
    have hmin : min (1 : ℝ) (((1 * 3 : ℕ) : ℝ) / (8 : ℝ)) ≤ 3 / 8 := by
      exact (min_le_right _ _).trans_eq (by norm_num)
    have hpow : (min (1 : ℝ) (((1 * 3 : ℕ) : ℝ) / (8 : ℝ))) ^ 3 ≤ (3 / 8 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hmin 3
    linarith

/-! ### Non-Vacuity and Cheating-Satisfiability Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (BitString 4 × Fin 2 × BitString 4) (Fin 8) 0)
      (saltedBloomExp 2 8 (∅ : Finset (BitString 4)))
      (fun _ => pure (fun _ => false))) : ℝ) ≤ 0 :=
  (bfrom_saltedBloom_le _ _ _ fun _ => .pure _ 0).trans_eq (by simp)

private example
    (A : AIROMAdversary (BitString 4 × Fin 0 × BitString 4) (Fin 8) 0
      (BitString 4) (BitString 4))
    (hA : A.IsQueryBounded 0) :
    (Game.succProbability (saltedBloomGame 0 8 (∅ : Finset (BitString 4)) A) : ℝ) ≤
      2 * (0 + 1) + (2 : ℝ) ^ (-(-1 : ℝ)) := by
  have h := airom_saltedBloom_le_two (P := 0) (∅ : Finset (BitString 4)) A hA (-1) (by simp)
  simpa using h

private example :
    ∃ A : ∀ lam, AIROMAdversary (BitString lam × Fin lam × BitString (lam + 1))
        (Fin (2 * lam ^ 2 + 1)) lam (BitString lam) (BitString (lam + 1)),
      (∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam) ∧
      Negligible (fun lam => Game.succProbability
        (saltedBloomGame lam (2 * lam ^ 2 + 1)
          ({fun _ => false} : Finset (BitString (lam + 1))) (A lam))) := by
  let A : ∀ lam, AIROMAdversary (BitString lam × Fin lam × BitString (lam + 1))
      (Fin (2 * lam ^ 2 + 1)) lam (BitString lam) (BitString (lam + 1)) :=
    fun _ => { preprocess := fun _ _ => false, online := fun _ _ => pure fun _ => false }
  have hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam :=
    Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ _
  have hS : Negligible (fun lam => (lam : ℝ≥0) / (Fintype.card (BitString lam) : ℝ≥0)) := by
    have hle : ∀ (lam : ℕ), (lam : ℝ≥0) / (Fintype.card (BitString lam) : ℝ≥0) ≤
        (lam : ℝ≥0) / (2 : ℝ≥0) ^ lam := fun lam => by
      simp
    negligible using hle
  refine ⟨A, hA, negligible_airom_saltedBloom
    (n := fun lam => lam) (k := fun lam => lam) (m := fun lam => 2 * lam ^ 2 + 1)
    (S := fun lam => lam) (T := fun lam => lam)
    (fun _ => {fun _ => false})
    PolynomiallyBounded.id PolynomiallyBounded.id PolynomiallyBounded.id
    (Filter.eventually_atTop.mpr ⟨1, fun _ h => by simpa using h⟩)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun lam => by
      have : 2 * lam * lam = 2 * lam ^ 2 := by ring
      omega)
    (Filter.Eventually.of_forall fun _ => by simp)
    hS A hA⟩

private example :
    let D : Finset (BitString 4) := {fun _ => false}
    let A : AIROMAdversary (BitString 4 × Fin 2 × BitString 4) (Fin 8) 0
        (BitString 4) (BitString 4) :=
      { preprocess := fun _ i => i.elim0, online := fun _ _ => pure fun _ => false }
    (∀ (H : BitString 4 × Fin 2 × BitString 4 → Fin 8) (a : BitString 4),
      bloomAccepts H a D (fun _ => false)) ∧
    Game.succProbability (saltedBloomGame 2 8 D A) = 0 := by
  intro D A
  refine ⟨fun H a => bloomAccepts_of_mem H a (Finset.mem_singleton_self _), ?_⟩
  have hgame : saltedBloomGame 2 8 D A = PMF.pure false := by
    unfold saltedBloomGame airomGame saltedBloomExp A
    simp only [run_bind, run_sample, run_bloomCheck, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    simp [D]
  rw [hgame]
  simp [Game.succProbability]

end Cslib.Crypto.AIROM.SaltedBloom
