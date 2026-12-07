/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash.Games
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete bounds and tightness attacks for universal and $\text{universal}_2$ projective hashes

Packages `universalDistExperiment` (Attack Game 12.4 / Exercise 12.26(a)) and `universal2GuessGame`
(Attack Game 12.5 / Exercise 12.26(b)) from
`CslibFrontier/Crypto/Computational/CramerShoup/ProjectiveHash/Games.lean` into resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements, paired with single-descriptor
sharpness attacks:

1. **Exact `0`-error hiding (`universalDist_indistinguishableWithin`) vs. DH-triple break
   (`advantage_universalDistGame_dhTripleDistinguisher`):**
   Every admissible `UniversalDistAdversary` has exact `0` distinguishing advantage between
   `universalDistExperiment F d A false` and `true`. Conversely, omitting the `(v, w) ∉ L_u`
   admissibility guard lets the zero-query single-descriptor attacker `dhTripleDistinguisher F d`
   (`u = g`, `(v, w) = (g, g)`) achieve exact advantage `1 - (F.order d)⁻¹`. Compose with
   `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt` to refute `Game.IndistinguishableWithin`
   below `1 - (F.order (d n))⁻¹`.
2. **`Q / F.order (d n)` $\text{universal}_2$ bound (`universal2GuessGame_succWithin`) vs. tight
   `Q`-tuple attack (`universal2TightGuesser_admissible`,
   `succProbability_universal2TightGuesser_eq`):**
   Admissible `Q`-tuple adversaries win `universal2GuessGame` with probability at most
   `Q / F.order (d n)`. For every single descriptor `d : F.Desc` and `Q ≤ F.order d`, the explicit
   zero-query attacker `universal2TightGuesser F d Q` outputs `Q` distinct offsets
   `(z + i • g, 0, g, 1)` on `(v, w, ρ) = (0, g, 0)` and wins with exact probability
   `Q / F.order d`.

## Scope

* Purely information-theoretic statements for arbitrary computationally unbounded adversaries
  satisfying the stated admissibility predicates; no efficiency or Turing-machine runtime claims
  are made.
* `dhTripleDistinguisher` and `universal2TightGuesser` are computable definitions (using
  `F.instDecidableEqCarrier d`); `universalDistGame` and `universal2GuessGameFamily` inherit
  `noncomputable` from `universalDistExperiment` and `universal2GuessGame`.

## Main definitions

* `Cslib.Crypto.ProjectiveHash.universalDistGame`,
  `Cslib.Crypto.ProjectiveHash.universal2GuessGameFamily`: security-parameter-indexed `Game`
  wrappers (with `@[simp]` lemmas `universalDistGame_apply` and `universal2GuessGameFamily_apply`).
* `Cslib.Crypto.ProjectiveHash.dhTripleDistinguisher`: zero-query non-admissible DH-triple
  distinguisher showing necessity of `(v, w) ∉ L_u`.
* `Cslib.Crypto.ProjectiveHash.universal2TightGuesser`: zero-query `Q`-tuple attacker achieving
  exact success probability `Q / F.order d` for `Q ≤ F.order d`.

## Main results

* `Cslib.Crypto.ProjectiveHash.universalDist_indistinguishableWithin`: `0`-error concrete hiding
  for admissible adversaries.
* `Cslib.Crypto.ProjectiveHash.advantage_universalDistGame_dhTripleDistinguisher`: exact
  `1 - (F.order d)⁻¹` DH-triple distinguishing advantage.
* `Cslib.Crypto.ProjectiveHash.universal2GuessGame_succWithin`: `Q / F.order (d n)` `SuccWithin`
  bound.
* `Cslib.Crypto.ProjectiveHash.universal2TightGuesser_admissible`,
  `Cslib.Crypto.ProjectiveHash.succProbability_universal2TightGuesser_eq`: exact tightness of
  Lemma 12.8 / Exercise 12.26(b).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 12.5.1–12.5.2 (printed pp. 484–488) and Exercise 12.26
  (printed p. 521).
-/

public section

namespace Cslib.Crypto.ProjectiveHash

open Probability
open scoped ENNReal NNReal

section ProjectiveHashConcrete

/-- Security-parameter-indexed `universalDistExperiment` game wrapper. -/
@[expose] noncomputable def universalDistGame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type} (b : Bool)
    (A : ∀ n, UniversalDistAdversary F (d n) (State₀ n) (State₁ n)) (n : ℕ) : Game :=
  universalDistExperiment F (d n) (A n) b

/-- Unfolding lemma for `universalDistGame`. -/
@[simp] theorem universalDistGame_apply (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type} (b : Bool)
    (A : ∀ n, UniversalDistAdversary F (d n) (State₀ n) (State₁ n)) (n : ℕ) :
    universalDistGame F d b A n = universalDistExperiment F (d n) (A n) b :=
  rfl

/-- Security-parameter-indexed `universal2GuessGame` wrapper. -/
@[expose] noncomputable def universal2GuessGameFamily (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type}
    (A : ∀ n, Universal2GuessAdversary F (d n) (State₀ n) (State₁ n)) (n : ℕ) : Game :=
  universal2GuessGame F (d n) (A n)

/-- Unfolding lemma for `universal2GuessGameFamily`. -/
@[simp] theorem universal2GuessGameFamily_apply (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {State₀ State₁ : ℕ → Type}
    (A : ∀ n, Universal2GuessAdversary F (d n) (State₀ n) (State₁ n)) (n : ℕ) :
    universal2GuessGameFamily F d A n = universal2GuessGame F (d n) (A n) :=
  rfl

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

/-- Zero-query non-admissible distinguisher picking `u = g`, returning the DH challenge
`(v, w) = (g, g) ∈ L_u`, and testing `z = h` (`projHash F d σ τ g g = h`). -/
@[expose] def dhTripleDistinguisher (F : PrimeOrderGroupFamily) (d : F.Desc) :
    UniversalDistAdversary F d Unit (F.Carrier d) where
  chooseU := pure (F.generator d, ())
  chooseChallenge := fun _ h => pure (F.generator d, F.generator d, h)
  guess := fun h z => pure (decide (z = h))

private theorem eval_universalDist_dhTriple_false (F : PrimeOrderGroupFamily) (d : F.Desc) :
    universalDistExperiment F d (dhTripleDistinguisher F d) false = PMF.pure true := by
  dsimp only [universalDistExperiment, dhTripleDistinguisher]
  simp only [PMF.monad_bind_eq_bind, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  have heq : ∀ σ τ : ZMod (F.order d),
      decide (projHash F d σ τ (F.generator d) (F.generator d) =
        projHashAux F d σ τ (F.generator d)) = true := fun _ _ =>
    decide_eq_true rfl
  simp only [heq, PMF.bind_const]

private theorem eval_universalDist_dhTriple_true (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (universalDistExperiment F d (dhTripleDistinguisher F d) true) true =
      (F.order d : ℝ≥0∞)⁻¹ := by
  dsimp only [universalDistExperiment, dhTripleDistinguisher]
  simp only [PMF.monad_bind_eq_bind, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.pure_bind, ↓reduceIte]
  refine PMF.bind_apply_of_forall _ fun σ => PMF.bind_apply_of_forall _ fun τ => ?_
  have hbij := F.smul_generator_bijective d
  have hproj : (σ + τ) • F.generator d = projHashAux F d σ τ (F.generator d) := by
    simp [projHashAux, projHash, add_smul]
  have hiff : ∀ ζ : ZMod (F.order d),
      (ζ • F.generator d = projHashAux F d σ τ (F.generator d)) ↔ ζ = σ + τ :=
    fun ζ => ⟨fun h => hbij.1 (h.trans hproj.symm), fun h => h ▸ hproj⟩
  simp only [PMF.bind_apply, PMF.pure_apply, hiff]
  rw [tsum_eq_single (σ + τ) (fun ζ hne => by simp [hne])]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- Exact distinguishing advantage `1 - (F.order d)⁻¹` attained by `dhTripleDistinguisher F d`. -/
theorem advantage_universalDistGame_dhTripleDistinguisher (F : PrimeOrderGroupFamily)
    (d : F.Desc) :
    Game.advantage (universalDistExperiment F d (dhTripleDistinguisher F d) false)
      (universalDistExperiment F d (dhTripleDistinguisher F d) true) =
      1 - (F.order d : ℝ≥0)⁻¹ := by
  have hsucc0 : Game.succProbability
      (universalDistExperiment F d (dhTripleDistinguisher F d) false) = 1 := by
    simp [Game.succProbability, eval_universalDist_dhTriple_false]
  have hsucc1 : Game.succProbability
      (universalDistExperiment F d (dhTripleDistinguisher F d) true) = (F.order d : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, eval_universalDist_dhTriple_true, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  have hle : (F.order d : ℝ≥0)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Nat.cast_pos.mpr (F.prime_order d).pos)]
    exact_mod_cast (F.prime_order d).pos
  rw [Game.advantage, hsucc0, hsucc1, ← NNReal.coe_inj, coe_nndist, NNReal.dist_eq,
    NNReal.coe_sub hle, NNReal.coe_one, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]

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

/-- Explicit zero-query `Q`-tuple attacker on `universal2GuessGame`: picks `u = g`, challenge
`(v, w, ρ) = (0, g, 0)`, and outputs `Q` shifted candidate guesses `(z + i • g, 0, g, 1)` covering
`Q` offsets of `τ₂` (distinct whenever `Q ≤ F.order d`). -/
@[expose] def universal2TightGuesser (F : PrimeOrderGroupFamily) (d : F.Desc)
    (Q : ℕ) : Universal2GuessAdversary F d Unit Unit where
  chooseU := pure (F.generator d, ())
  chooseChallenge := fun _ _ => pure (0, F.generator d, 0, ())
  guess := fun _ z =>
    pure (List.ofFn fun i : Fin Q =>
      (z + (i.val : ZMod (F.order d)) • F.generator d, 0, F.generator d, 1))

/-- `universal2TightGuesser F d Q` satisfies `Admissible Q` with zero oracle queries. -/
theorem universal2TightGuesser_admissible (F : PrimeOrderGroupFamily) (d : F.Desc) (Q : ℕ) :
    (universal2TightGuesser F d Q).Admissible Q := by
  intro u st₀ _
  refine ⟨fun _ => OracleComp.QueriesSatisfy.pure _, fun _ _ _ _ _ _ _ _ _ _ => ?_⟩
  refine ⟨OracleComp.QueriesSatisfy.pure _, fun _ _ _ _ guesses hg => ?_⟩
  simp only [universal2TightGuesser, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hg
  rw [hg, List.length_ofFn]

private theorem universal2TightGuesser_wins_iff (F : PrimeOrderGroupFamily) (d : F.Desc) (Q : ℕ)
    (σ₁ τ₁ σ₂ τ₂ : ZMod (F.order d)) :
    universal2Wins F d σ₁ τ₁ σ₂ τ₂ 0 (F.generator d)
        (List.ofFn fun i : Fin Q =>
          (projHash2 F d σ₁ τ₁ σ₂ τ₂ 0 0 (F.generator d) +
            (i.val : ZMod (F.order d)) • F.generator d, 0, F.generator d, 1)) =
      decide (∃ i : Fin Q, (i.val : ZMod (F.order d)) = τ₂) := by
  have : Fact (1 < F.order d) := ⟨(F.prime_order d).one_lt⟩
  have h10 : (1 : ZMod (F.order d)) ≠ 0 := one_ne_zero
  have hnot : ¬ IsDHTriple F d (F.generator d) 0 (F.generator d) := by
    have hiff := isDHTriple_generator_smul_iff F d 1 0 1
    simpa only [one_smul, zero_smul] using hiff.not.mpr (by simpa only [mul_zero] using h10)
  rw [universal2Wins, Bool.eq_iff_iff, List.any_eq_true]
  simp only [decide_eq_true_eq, List.mem_ofFn, exists_exists_eq_and, hnot,
    not_false_eq_true, projHash2, smul_zero, zero_add, zero_mul, add_zero, one_mul, true_and]
  constructor
  · rintro ⟨i, -, heq⟩
    have heq' : (τ₁ + (i.val : ZMod (F.order d))) • F.generator d = (τ₁ + τ₂) • F.generator d := by
      simpa [add_smul] using heq
    exact ⟨i, add_left_cancel ((F.smul_generator_bijective d).1 heq')⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, h10, by rw [hi, add_smul]⟩

/-- Exact tightness of Lemma 12.8 / Exercise 12.26(b): whenever `Q ≤ F.order d`,
`universal2TightGuesser F d Q` wins `universal2GuessGame` with exact probability
`(Q : ℝ≥0) / (F.order d : ℝ≥0)`. -/
theorem succProbability_universal2TightGuesser_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (Q : ℕ)
    (hQ : Q ≤ F.order d) :
    Game.succProbability (universal2GuessGame F d (universal2TightGuesser F d Q)) =
      (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
  have hprob : (universal2GuessGame F d (universal2TightGuesser F d Q)) true =
      (Q : ℝ≥0∞) / (F.order d : ℝ≥0∞) := by
    dsimp only [universal2GuessGame, universal2TightGuesser]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbOracleComp.run_pure,
      ProbComp.eval_pure, PMF.pure_bind]
    refine PMF.bind_apply_of_forall _ fun σ₁ => PMF.bind_apply_of_forall _ fun τ₁ =>
      PMF.bind_apply_of_forall _ fun σ₂ => ?_
    simp only [PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card,
      universal2TightGuesser_wins_iff, eq_comm (a := true), decide_eq_true_eq, mul_boole,
      tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have himg : (Finset.univ.filter fun τ₂ : ZMod (F.order d) =>
        ∃ i : Fin Q, (i.val : ZMod (F.order d)) = τ₂) =
        Finset.univ.image (fun i : Fin Q => (i.val : ZMod (F.order d))) := by
      ext τ₂
      simp
    have hinj : Function.Injective (fun i : Fin Q => (i.val : ZMod (F.order d))) := by
      intro i j hij
      have hi : i.val < F.order d := lt_of_lt_of_le i.isLt hQ
      have hj : j.val < F.order d := lt_of_lt_of_le j.isLt hQ
      have hv := congrArg ZMod.val hij
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
      exact Fin.ext hv
    rw [himg, Finset.sum_const, Finset.card_image_of_injective _ hinj, Finset.card_fin,
      nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  simp only [Game.succProbability, hprob, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast]

end ProjectiveHashConcrete

end Cslib.Crypto.ProjectiveHash
