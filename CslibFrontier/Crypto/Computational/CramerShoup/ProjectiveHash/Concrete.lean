/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash.Games
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete bounds and tightness attacks for universal and $\text{universal}_2$ projective hashes

Packages `universalDistExperiment` (Attack Game 12.4 / Exercise 12.26(a)) and `universal2GuessGame`
(Attack Game 12.5 / Exercise 12.26(b)) into resource-indexed `Game.IndistinguishableWithin` and
`Game.SuccWithin` bounds, paired with tight non-admissible and `Q`-tuple attacks:

1. **Exact `0`-error hiding (`universalDist_indistinguishableWithin`) vs. DH-triple break
   (`not_universalDist_indistinguishableWithin_of_dhTriple`):**
   Every admissible `UniversalDistAdversary` has exact `0` distinguishing advantage between
   `universalDistExperiment F d A false` and `true`. Conversely, omitting the `(v, w) ∉ L_u`
   admissibility guard lets `dhTripleDistinguisher` (`(v, w) = (g, u)`) achieve advantage
   `1 - (F.order (d n))⁻¹`, refuting `IndistinguishableWithin` below `1 - (F.order (d n))⁻¹`
   over any `Within` predicate admitting `dhTripleDistinguisher`.
2. **`Q / F.order (d n)` $\text{universal}_2$ bound (`universal2GuessGame_succWithin`) vs. tight
   `Q`-tuple attack (`succProbability_universal2TightGuesser_eq`,
   `not_universal2GuessGame_succWithin_lt`):**
   Admissible `Q`-tuple adversaries win `universal2GuessGame` with probability at most
   `Q / F.order (d n)`. For every `Q ≤ F.order (d n)`, the explicit `0`-query attacker
   `universal2TightGuesser` guesses `Q` distinct offsets `(z + i • g, 0, g, 1)` on `(v, w, ρ) =
   (0, g, 0)` and wins with exact probability `Q / F.order (d n)`.

## Scope

Information-theoretic bounds for arbitrary adversaries satisfying the stated admissibility
predicates; no polynomial-time Turing bounds (`IsPPT`) or `CostedIR` are claimed.

## Main definitions

* `Cslib.Crypto.ProjectiveHash.universalDistGame`,
  `Cslib.Crypto.ProjectiveHash.dhTripleDistinguisher`: game wrapper and DH-triple distinguisher
  showing necessity of `(v, w) ∉ L_u`.
* `Cslib.Crypto.ProjectiveHash.universal2TightGuesser`: explicit `Q`-tuple `0`-query attacker
  achieving exact success probability `Q / F.order (d n)`.

## Main results

* `Cslib.Crypto.ProjectiveHash.universalDist_indistinguishableWithin`: `0`-error concrete hiding
  for admissible adversaries.
* `Cslib.Crypto.ProjectiveHash.advantage_universalDistGame_dhTripleDistinguisher`,
  `Cslib.Crypto.ProjectiveHash.not_universalDist_indistinguishableWithin_of_dhTriple`: exact
  `1 - (F.order (d n))⁻¹` DH-triple separation.
* `Cslib.Crypto.ProjectiveHash.universal2GuessGame_succWithin`: `Q / F.order (d n)` `SuccWithin`
  bound.
* `Cslib.Crypto.ProjectiveHash.universal2TightGuesser_admissible`,
  `Cslib.Crypto.ProjectiveHash.succProbability_universal2TightGuesser_eq`,
  `Cslib.Crypto.ProjectiveHash.not_universal2GuessGame_succWithin_lt`: exact tightness of
  Lemma 12.8.
-/

@[expose] public section

namespace Cslib.Crypto.ProjectiveHash

open Probability
open scoped ENNReal NNReal

section ProjectiveHashConcrete

/-- Security-parameter-indexed `universalDistExperiment` game wrapper. -/
noncomputable def universalDistGame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type} (b : Bool)
    (A : ∀ n, UniversalDistAdversary F (d n) (State₀ n) (State₁ n)) (n : ℕ) : Game :=
  universalDistExperiment F (d n) (A n) b

/-- Security-parameter-indexed `universal2GuessGame` wrapper. -/
noncomputable def universal2GuessGameFamily (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type}
    (A : ∀ n, Universal2GuessAdversary F (d n) (State₀ n) (State₁ n)) (n : ℕ) : Game :=
  universal2GuessGame F (d n) (A n)

/-- Exact `0`-error concrete `Game.IndistinguishableWithin` hiding of `universalDistExperiment`
for any `Within` predicate enforcing `UniversalDistAdversary.Admissible`. -/
theorem universalDist_indistinguishableWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, UniversalDistAdversary F (d n) (State₀ n) (State₁ n)) → Prop)
    (hadm : ∀ n r A, Within n r A → (A n).Admissible) :
    Game.IndistinguishableWithin (universalDistGame F d false) (universalDistGame F d true)
      Within (fun _ _ => 0) := by
  intro n r A hw
  dsimp only [universalDistGame]
  rw [universalDistExperiment_false_eq_true F (d n) (A n) (hadm n r A hw), Game.advantage_self]

/-- Non-admissible distinguisher returning the DH challenge `(g, u) ∈ L_u` and checking
`z == h` (`projHash F d σ τ g u = h`). -/
noncomputable def dhTripleDistinguisher (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) : UniversalDistAdversary F (d n) Unit (F.Carrier (d n)) where
  chooseU := pure (F.generator (d n), ())
  chooseChallenge := fun _ h => pure (F.generator (d n), F.generator (d n), h)
  guess := fun h z => by
    classical
    exact pure (decide (z = h))

private theorem eval_universalDist_dhTriple_false (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) :
    universalDistGame F d false (dhTripleDistinguisher F d) n = PMF.pure true := by
  dsimp only [universalDistGame, universalDistExperiment, dhTripleDistinguisher]
  simp only [PMF.monad_bind_eq_bind, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  have heq : ∀ σ τ : ZMod (F.order (d n)),
      decide (projHash F (d n) σ τ (F.generator (d n)) (F.generator (d n)) =
        projHashAux F (d n) σ τ (F.generator (d n))) = true := fun σ τ =>
    decide_eq_true rfl
  simp only [heq, PMF.bind_const]

private theorem tsum_inv_zmod_order_eq_one (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (∑' _ : ZMod (F.order d), (F.order d : ℝ≥0∞)⁻¹) = 1 := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
    (ENNReal.natCast_ne_top _)

private theorem eval_universalDist_dhTriple_true (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) :
    (universalDistGame F d true (dhTripleDistinguisher F d) n) true =
      (F.order (d n) : ℝ≥0∞)⁻¹ := by
  dsimp only [universalDistGame, universalDistExperiment, dhTripleDistinguisher]
  simp only [PMF.monad_bind_eq_bind, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.pure_bind, ↓reduceIte, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
    ZMod.card]
  have hinner : ∀ σ τ : ZMod (F.order (d n)),
      (∑' ζ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ *
        if true = decide (ζ • F.generator (d n) =
          projHashAux F (d n) σ τ (F.generator (d n))) then 1 else 0) =
      (F.order (d n) : ℝ≥0∞)⁻¹ := fun σ τ => by
    have hbij := F.smul_generator_bijective (d n)
    rw [tsum_eq_single (σ + τ)]
    · have hproj : (σ + τ) • F.generator (d n) =
          projHashAux F (d n) σ τ (F.generator (d n)) := by
        simp [projHashAux, projHash, add_smul]
      simp [hproj]
    · intro ζ hne
      have hnot : ζ • F.generator (d n) ≠ projHashAux F (d n) σ τ (F.generator (d n)) := by
        have hproj : (σ + τ) • F.generator (d n) =
            projHashAux F (d n) σ τ (F.generator (d n)) := by
          simp [projHashAux, projHash, add_smul]
        rw [← hproj]
        exact fun h => hne (hbij.1 h)
      simp [hnot]
  trans (∑' _ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ *
      ∑' _ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ * (F.order (d n) : ℝ≥0∞)⁻¹)
  · refine tsum_congr fun σ => congrArg _ (tsum_congr fun τ => congrArg _ ?_)
    convert hinner σ τ
  · simp only [ENNReal.tsum_mul_left, tsum_inv_zmod_order_eq_one F (d n), mul_one]

/-- Exact distinguishing advantage `1 - (F.order (d n))⁻¹` attained by `dhTripleDistinguisher`. -/
theorem advantage_universalDistGame_dhTripleDistinguisher (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (n : ℕ) :
    Game.advantage (universalDistGame F d false (dhTripleDistinguisher F d) n)
      (universalDistGame F d true (dhTripleDistinguisher F d) n) =
      1 - (F.order (d n) : ℝ≥0)⁻¹ := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have h0 := eval_universalDist_dhTriple_false F d n
  have h1 := eval_universalDist_dhTriple_true F d n
  have hsucc0 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hsucc1 : Game.succProbability (universalDistGame F d true (dhTripleDistinguisher F d) n) =
      (F.order (d n) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, h1, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hle : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Nat.cast_pos.mpr (F.prime_order (d n)).pos)]
    exact_mod_cast (F.prime_order (d n)).pos
  rw [Game.advantage, Game.succProbability, h0, ← Game.succProbability, hsucc0, hsucc1]
  rw [← NNReal.coe_inj, coe_nndist, NNReal.dist_eq, NNReal.coe_sub hle, NNReal.coe_one,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]

/-- Necessity of `(v, w) ∉ L_u`: any `Within` predicate admitting `dhTripleDistinguisher` fails
`Game.IndistinguishableWithin` below `1 - (F.order (d n))⁻¹`. -/
theorem not_universalDist_indistinguishableWithin_of_dhTriple {Resource : Type*}
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Within : ℕ → Resource →
      (∀ n, UniversalDistAdversary F (d n) Unit (F.Carrier (d n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r (dhTripleDistinguisher F d))
    (hε : ε n r < 1 - (F.order (d n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (universalDistGame F d false) (universalDistGame F d true)
      Within ε := by
  intro h
  have hadv := h n r (dhTripleDistinguisher F d) hw
  rw [advantage_universalDistGame_dhTripleDistinguisher] at hadv
  exact hadv.not_gt hε

/-- Concrete `Q / F.order (d n)` `Game.SuccWithin` bound for `universal2GuessGame`. -/
theorem universal2GuessGame_succWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type} {Resource : Type*} (Q : ℕ → Resource → ℕ)
    (Within : ℕ → Resource →
      (∀ n, Universal2GuessAdversary F (d n) (State₀ n) (State₁ n)) → Prop)
    (hadm : ∀ n r A, Within n r A → (A n).Admissible (Q n r)) :
    Game.SuccWithin (universal2GuessGameFamily F d) Within
      (fun n r => (Q n r : ℝ≥0) / (F.order (d n) : ℝ≥0)) := by
  intro n r A hw
  exact succProbability_universal2GuessGame_le F (d n) (A n) (hadm n r A hw)

/-- Explicit `0`-query `Q`-tuple attacker on `universal2GuessGame`: picks `u = g`, challenge
`(v, w, ρ) = (0, g, 0)`, and outputs `Q n` shifted candidate guesses
`(z + i • g, 0, g, 1)` covering `Q n` distinct values of `τ₂`. -/
noncomputable def universal2TightGuesser (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Q : ℕ → ℕ) (n : ℕ) : Universal2GuessAdversary F (d n) Unit Unit where
  chooseU := pure (F.generator (d n), ())
  chooseChallenge := fun _ _ => pure (0, F.generator (d n), 0, ())
  guess := fun _ z =>
    pure (List.ofFn fun i : Fin (Q n) =>
      (z + (i.val : ZMod (F.order (d n))) • F.generator (d n), 0, F.generator (d n), 1))

/-- `universal2TightGuesser` satisfies `Admissible (Q n)` with zero oracle queries. -/
theorem universal2TightGuesser_admissible (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Q : ℕ → ℕ) (n : ℕ) :
    (universal2TightGuesser F d Q n).Admissible (Q n) := by
  intro u st₀ hu
  refine ⟨fun _ => OracleComp.QueriesSatisfy.pure _, fun σ₁ τ₁ σ₂ τ₂ v w ρ st₁ hchal z => ?_⟩
  refine ⟨OracleComp.QueriesSatisfy.pure _, fun σ₁' τ₁' σ₂' τ₂' guesses hg => ?_⟩
  simp only [universal2TightGuesser, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hg
  rw [hg, List.length_ofFn]

private theorem universal2TightGuesser_wins_iff (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Q : ℕ → ℕ) (n : ℕ) (σ₁ τ₁ σ₂ τ₂ : ZMod (F.order (d n))) :
    universal2Wins F (d n) σ₁ τ₁ σ₂ τ₂ 0 (F.generator (d n))
        (List.ofFn fun i : Fin (Q n) =>
          (projHash2 F (d n) σ₁ τ₁ σ₂ τ₂ 0 0 (F.generator (d n)) +
            (i.val : ZMod (F.order (d n))) • F.generator (d n), 0,
            F.generator (d n), 1)) =
      decide (∃ i : Fin (Q n), (i.val : ZMod (F.order (d n))) = τ₂) := by
  have : Fact (1 < F.order (d n)) := ⟨(F.prime_order (d n)).one_lt⟩
  have h10 : (1 : ZMod (F.order (d n))) ≠ 0 := one_ne_zero
  have hnot : ¬ IsDHTriple F (d n) (F.generator (d n)) 0 (F.generator (d n)) := by
    rintro ⟨β, hβ0, hβg⟩
    have h0 : β = 0 := F.smul_generator_bijective (d n) |>.1 (by simpa using hβ0.symm)
    rw [h0, zero_smul] at hβg
    exact F.generator_ne_zero (d n) hβg
  rw [universal2Wins, Bool.eq_iff_iff, List.any_eq_true]
  simp only [decide_eq_true_eq, List.mem_ofFn, exists_exists_eq_and, hnot,
    not_false_eq_true, projHash2, smul_zero, zero_add, zero_mul, add_zero, one_mul, true_and]
  constructor
  · rintro ⟨i, heq⟩
    have heq' : (τ₁ + (i.val : ZMod (F.order (d n)))) • F.generator (d n) =
        (τ₁ + τ₂) • F.generator (d n) := by
      simpa [add_smul] using heq.2
    exact ⟨i, add_left_cancel (F.smul_generator_bijective (d n) |>.1 heq')⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, h10, by rw [hi, add_smul]⟩

/-- Exact tightness: when `Q n ≤ F.order (d n)`, `universal2TightGuesser` wins
`universal2GuessGame` with exact probability `(Q n : ℝ≥0) / (F.order (d n) : ℝ≥0)`. -/
theorem succProbability_universal2TightGuesser_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Q : ℕ → ℕ) (n : ℕ) (hQ : Q n ≤ F.order (d n)) :
    Game.succProbability (universal2GuessGameFamily F d (universal2TightGuesser F d Q) n) =
      (Q n : ℝ≥0) / (F.order (d n) : ℝ≥0) := by
  have hprob : (universal2GuessGameFamily F d (universal2TightGuesser F d Q) n) true =
      (Q n : ℝ≥0∞) / (F.order (d n) : ℝ≥0∞) := by
    dsimp only [universal2GuessGameFamily, universal2GuessGame, universal2TightGuesser]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbOracleComp.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply,
      PMF.uniformOfFintype_apply, ZMod.card]
    have hinner : ∀ σ₁ τ₁ σ₂ : ZMod (F.order (d n)),
        (∑' τ₂ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ *
          if true = universal2Wins F (d n) σ₁ τ₁ σ₂ τ₂ 0 (F.generator (d n))
            (List.ofFn fun i : Fin (Q n) =>
              (projHash2 F (d n) σ₁ τ₁ σ₂ τ₂ 0 0 (F.generator (d n)) +
                (i.val : ZMod (F.order (d n))) • F.generator (d n), 0,
                F.generator (d n), 1)) then 1 else 0) =
        (Q n : ℝ≥0∞) / (F.order (d n) : ℝ≥0∞) := fun σ₁ τ₁ σ₂ => by
      simp_rw [universal2TightGuesser_wins_iff F d Q n σ₁ τ₁ σ₂, eq_comm (a := true),
        decide_eq_true_eq, mul_boole, tsum_fintype, Finset.sum_ite, Finset.sum_const_zero,
        add_zero]
      have hcard : (Finset.univ.filter fun τ₂ : ZMod (F.order (d n)) =>
          ∃ i : Fin (Q n), (i.val : ZMod (F.order (d n))) = τ₂).card = Q n := by
        have himg : (Finset.univ.filter fun τ₂ : ZMod (F.order (d n)) =>
            ∃ i : Fin (Q n), (i.val : ZMod (F.order (d n))) = τ₂) =
            Finset.univ.image (fun i : Fin (Q n) => (i.val : ZMod (F.order (d n)))) := by
          ext τ₂
          simp
        rw [himg, Finset.card_image_of_injective _ (fun i j hij => by
          have hi : i.val < F.order (d n) := lt_of_lt_of_le i.isLt hQ
          have hj : j.val < F.order (d n) := lt_of_lt_of_le j.isLt hQ
          have hv : i.val = j.val := by
            simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
              congrArg ZMod.val hij
          exact Fin.ext hv)]
        simp
      rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    trans (∑' _ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ *
        ∑' _ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ *
          ∑' _ : ZMod (F.order (d n)), (F.order (d n) : ℝ≥0∞)⁻¹ *
            ((Q n : ℝ≥0∞) / (F.order (d n) : ℝ≥0∞)))
    · refine tsum_congr fun σ₁ => congrArg _ (tsum_congr fun τ₁ =>
        congrArg _ (tsum_congr fun σ₂ => congrArg _ ?_))
      convert hinner σ₁ τ₁ σ₂
    · simp only [ENNReal.tsum_mul_right, tsum_inv_zmod_order_eq_one F (d n), one_mul]
  simp only [Game.succProbability, hprob, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast]

/-- Sharpness refutation of Lemma 12.8: any `Within` predicate admitting `universal2TightGuesser`
cannot satisfy `Game.SuccWithin` below `(Q n) / (F.order (d n))` when `Q n ≤ F.order (d n)`. -/
theorem not_universal2GuessGame_succWithin_lt {Resource : Type*}
    (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (Q : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ n, Universal2GuessAdversary F (d n) Unit Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hQ : Q n ≤ F.order (d n)) (hw : Within n r (universal2TightGuesser F d Q))
    (hε : ε n r < (Q n : ℝ≥0) / (F.order (d n) : ℝ≥0)) :
    ¬ Game.SuccWithin (universal2GuessGameFamily F d) Within ε := by
  intro h
  have hsucc := h n r (universal2TightGuesser F d Q) hw
  rw [succProbability_universal2TightGuesser_eq F d Q n hQ] at hsucc
  exact hsucc.not_gt hε

end ProjectiveHashConcrete

end Cslib.Crypto.ProjectiveHash
