/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Positivity

/-!
# Concrete Query-Bounded ROM Forking and Forgery Boundaries for `SelfTargetMSIS`

This module wraps the classical random-oracle forking reduction of
`CslibFrontier/Crypto/Computational/SIS/SelfTargetFork.lean` (`[BaiEtAl2021Dilithium]`, §6.1)
in `Game.SuccWithin` and adaptive query bounds (`SelfTargetWithinQueries`), together with
assumption-free lower-bound refutations pinning the `(Q + 1) / |C|` zero-query floor and digest
collision mass.

## Model and scope (`#5285`, `#11120`)

* `selfTargetDigest_succWithin_of_reduction_le` and `selfTarget_succWithin_of_reduction_le` are
  **conditional concrete forking step helpers** (`#5285`, `#11120`): they bound a `Q`-query ROM
  self-target solver's winning probability by `(Q + 1) / |C| + √((Q + 1) · (εMSIS + collMass))`
  given an explicit `ModuleSIS` success bound `εMSIS` for the extracted forking distribution
  `reductionLaw`. They make no computational runtime or description-size claim on `reductionLaw`.
* The two boundary refutations are **unconditional**, verifying exact `1 / |C|` `0`-query
  guessing and exact `collisionMass` bounds on colliding digest expansions.

## Main definitions

* `Cslib.Crypto.ModuleSIS.SelfTarget.selfTargetGame`: the `Q`-query ROM self-target experiment
  packaged as a `Game`.
* `Cslib.Crypto.ModuleSIS.SelfTarget.SelfTargetWithinQueries`: query-count admissibility predicate
  requiring `(adv A s).IsQueryBounded Q` for all matrices `A` and coins `s`.

## Main results

* `Cslib.Crypto.ModuleSIS.SelfTarget.selfTargetDigest_succWithin_of_reduction_le`,
  `Cslib.Crypto.ModuleSIS.SelfTarget.selfTarget_succWithin_of_reduction_le`: conditional concrete
  `Q`-query ROM forking step helpers for general digest maps and injective ring encodings.
* `Cslib.Crypto.ModuleSIS.SelfTarget.not_selfTarget_zeroQuery_succWithin`: unconditional `0`-query
  `1 / |C|` lower-bound refutation.
* `Cslib.Crypto.ModuleSIS.SelfTarget.not_selfTarget_collisionMass_lt`: concrete collision-mass
  lower bound `1 / |C| ≤ collisionMass expand` for colliding digest pairs.

## References

* [S. Bai et al., *CRYSTALS-Dilithium Algorithm Specifications and Supporting
  Documentation*][BaiEtAl2021Dilithium] (§6.1, Classical Hardness of SelfTargetMSIS)
-/

public section

namespace Cslib.Crypto.ModuleSIS.SelfTarget

open Probability OracleComp Protocols Protocols.SigmaProtocol
open scoped ENNReal NNReal

section ConcreteGames

/-- The `SelfTargetMSIS` ROM experiment packaged as a `Game`: draw a public matrix `A ← matrices`,
run `game expand radius coins adv A` against a lazy random oracle, and verify `accepts`. -/
@[expose] noncomputable def selfTargetGame {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C] (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (adv : Adversary d k n q C Coins) (_ : ℕ) : Game :=
  matrices.bind (game expand radius coins adv)

/-- Adaptive `Q`-query ROM admissibility predicate for `SelfTarget.Adversary`: every matrix `A`
and coin outcome `s` makes at most `Q` oracle queries. -/
@[expose] def SelfTargetWithinQueries {d k n q : ℕ} {C Coins : Type}
    (_ Q : ℕ) (adv : Adversary d k n q C Coins) : Prop :=
  ∀ A s, (adv A s).IsQueryBounded Q

end ConcreteGames

/-! ### Conditional ROM forking step helpers -/

section ConcreteForking

/-- Conditional concrete ROM forking step helper (`[BaiEtAl2021Dilithium]`, §6.1, partial digest
expansion): bounds any `Q`-query self-target solver's winning probability by
`Real.toNNReal ((Q + 1) / |C| + √((Q + 1) · (εMSIS Q + collisionMass expand)))`, assuming `hMSIS`
bounds the extracted `reductionLaw` `ModuleSIS` success probability for `Q`-query adversaries. Makes
no runtime or description-size claim (`#5285`, `#11120`). -/
theorem selfTargetDigest_succWithin_of_reduction_le {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C] [DecidableEq C]
    (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (fallback : C := Classical.arbitrary C) (εMSIS : ℕ → ℝ≥0)
    (hMSIS : ∀ (Q : ℕ) (adv : Adversary d k n q C Coins),
      (∀ A s, (adv A s).IsQueryBounded Q) →
      Game.succProbability (matrices.bind fun A =>
        (reductionLaw fallback expand radius Q coins adv A).map
          fun w => decide (ModuleSIS.IsSolution A (2 * radius) w)) ≤ εMSIS Q) :
    Game.SuccWithin (selfTargetGame expand radius matrices coins) SelfTargetWithinQueries
      (fun _ Q => Real.toNNReal ((Q + 1 : ℕ) / (Fintype.card C : ℝ) + Real.sqrt ((Q + 1 : ℕ) *
        ((εMSIS Q : ℝ) + (collisionMass expand).toReal)))) := by
  intro κ Q adv hQ
  have hfork := success_le_fork_digest expand radius Q matrices coins adv hQ fallback
  have hsucc : (Game.succProbability (selfTargetGame expand radius matrices coins adv κ) : ℝ) =
      ((matrices.bind (game expand radius coins adv)) true).toReal := by
    rw [selfTargetGame, Game.succProbability]
    rfl
  have hmsis_real : ((matrices.bind fun A => (reductionLaw fallback expand radius Q coins adv A).map
      fun w => decide (ModuleSIS.IsSolution A (2 * radius) w)) true).toReal ≤ (εMSIS Q : ℝ) := by
    have hnn := hMSIS Q adv hQ
    rw [Game.succProbability] at hnn
    exact_mod_cast hnn
  have hadd : ((matrices.bind fun A => (reductionLaw fallback expand radius Q coins adv A).map
      fun w => decide (ModuleSIS.IsSolution A (2 * radius) w)) true +
      collisionMass expand).toReal ≤ (εMSIS Q : ℝ) + (collisionMass expand).toReal := by
    have htop1 : (matrices.bind fun A => (reductionLaw fallback expand radius Q coins adv A).map
        fun w => decide (ModuleSIS.IsSolution A (2 * radius) w)) true ≠ ⊤ := PMF.apply_ne_top _ _
    have htop2 : collisionMass expand ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [collisionMass_eq_card]
      refine Finset.sup_le fun c _ => (ENNReal.div_le_iff (by positivity)
        (ENNReal.natCast_ne_top _)).mpr ?_
      rw [one_mul, Nat.card_eq_fintype_card]
      exact_mod_cast Fintype.card_le_of_injective
        (Subtype.val : {c' : C // c ≠ c' ∧ (expand c).isSome ∧ expand c = expand c'} → C)
        Subtype.coe_injective
    rw [ENNReal.toReal_add htop1 htop2]
    exact add_le_add hmsis_real le_rfl
  have hcomb : (Game.succProbability (selfTargetGame expand radius matrices coins adv κ) : ℝ) ≤
      (Q + 1 : ℕ) / (Fintype.card C : ℝ) + Real.sqrt ((Q + 1 : ℕ) *
        ((εMSIS Q : ℝ) + (collisionMass expand).toReal)) := by
    rw [hsucc]
    exact hfork.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hadd (by positivity) |>
      Real.sqrt_le_sqrt))
  rw [← NNReal.coe_le_coe]
  exact hcomb.trans (Real.le_coe_toNNReal _)

/-- Conditional concrete ROM forking step helper for injective ring encodings `encode : C ↪
(Fin n → ZMod q)` (`collisionMass = 0`). Makes no runtime or description-size claim (`#5285`,
`#11120`). -/
theorem selfTarget_succWithin_of_reduction_le {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C] [DecidableEq C]
    (encode : C ↪ (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (fallback : C := Classical.arbitrary C) (εMSIS : ℕ → ℝ≥0)
    (hMSIS : ∀ (Q : ℕ) (adv : Adversary d k n q C Coins),
      (∀ A s, (adv A s).IsQueryBounded Q) →
      Game.succProbability (matrices.bind fun A =>
        (reductionLaw fallback (some ∘ encode) radius Q coins adv A).map
          fun w => decide (ModuleSIS.IsSolution A (2 * radius) w)) ≤ εMSIS Q) :
    Game.SuccWithin (selfTargetGame (some ∘ encode) radius matrices coins)
      SelfTargetWithinQueries
      (fun _ Q => Real.toNNReal ((Q + 1 : ℕ) / (Fintype.card C : ℝ) +
        Real.sqrt ((Q + 1 : ℕ) * (εMSIS Q : ℝ)))) := by
  have hm : collisionMass (some ∘ encode) = 0 := by
    rw [collisionMass_eq_card]
    refine le_antisymm (Finset.sup_le fun c _ => ?_) bot_le
    have hcard : Nat.card {c' : C // c ≠ c' ∧ ((some ∘ encode) c).isSome ∧
        (some ∘ encode) c = (some ∘ encode) c'} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨c', hne, _, heq⟩ => hne (encode.injective (Option.some.inj heq))⟩
    rw [hcard]
    simp
  simpa only [hm, ENNReal.toReal_zero, add_zero] using
    selfTargetDigest_succWithin_of_reduction_le (some ∘ encode) radius matrices coins fallback
      εMSIS hMSIS

end ConcreteForking

/-! ### Unconditional query and degeneracy boundary refutations -/

section BoundaryRefutations

/-- **`0`-query guessing tightness refutation:** whenever `expand c₀ = some 0`, the trivial
`0`-query solver `fun _ _ => pure ([], 0)` wins with probability at least `|C|⁻¹`, refuting any
bound `< |C|⁻¹` at `Q = 0`. -/
theorem not_selfTarget_zeroQuery_succWithin {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C]
    (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (c₀ : C) (hc₀ : expand c₀ = some 0)
    {ε : ℝ≥0} (hε : ε < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (selfTargetGame expand radius matrices coins)
        (fun κ Q adv => Q = 0 ∧ SelfTargetWithinQueries κ Q adv) (fun _ _ => ε) := by
  intro h
  classical
  let y0 : Fin (k + 1) → Fin n → ℤ := 0
  let adv : Adversary d k n q C Coins := fun _ _ => pure ([], y0)
  have hQ : SelfTargetWithinQueries 0 0 adv := fun _ _ => .pure _ 0
  have hle := h 0 0 adv ⟨rfl, hQ⟩
  have hpt : ∀ A, game expand radius coins adv A true ≥ ((Fintype.card C : ℝ≥0∞)⁻¹) := by
    intro A
    let pt : Point d n q := ([], product A y0)
    simp only [game, adv, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_pure, StateT.run_pure, PMF.pure_bind]
    have hfresh : Protocols.ROMSignature.oracle C pt [] =
        (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, [(pt, c)]) :=
      Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl
    have hconst : ((Protocols.ROMSignature.oracle C pt []).bind
        fun r => PMF.pure (accepts expand radius y0 r.1)) true ≥ ((Fintype.card C : ℝ≥0∞)⁻¹) := by
      rw [hfresh, PMF.bind_bind]
      simp only [PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
      refine le_trans ?_ (le_tsum _ c₀)
      have hacc : accepts expand radius y0 c₀ = true := by
        simp [accepts, y0, hc₀, Pi.zero_def]
      simp [hacc, PMF.uniformOfFintype_apply]
    change ((Fintype.card C : ℝ≥0∞)⁻¹) ≤
      (coins.bind fun _ => (Protocols.ROMSignature.oracle C pt []).bind
        fun r => PMF.pure (accepts expand radius y0 r.1)) true
    rw [PMF.bind_apply]
    calc ((Fintype.card C : ℝ≥0∞)⁻¹)
        = (∑' s, coins s) * ((Fintype.card C : ℝ≥0∞)⁻¹) := by simp
      _ = ∑' s, coins s * ((Fintype.card C : ℝ≥0∞)⁻¹) := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' s, coins s * ((Protocols.ROMSignature.oracle C pt []).bind
          fun r => PMF.pure (accepts expand radius y0 r.1)) true :=
        tsum_le_tsum fun s => by gcongr
  have htot : ((Fintype.card C : ℝ≥0∞)⁻¹) ≤
      (selfTargetGame expand radius matrices coins adv 0) true := by
    rw [selfTargetGame, PMF.bind_apply]
    calc ((Fintype.card C : ℝ≥0∞)⁻¹)
        = (∑' A, matrices A) * ((Fintype.card C : ℝ≥0∞)⁻¹) := by simp
      _ = ∑' A, matrices A * ((Fintype.card C : ℝ≥0∞)⁻¹) := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' A, matrices A * game expand radius coins adv A true :=
        tsum_le_tsum fun A => by
          gcongr
          exact hpt A
  have hc0 : (Fintype.card C : ℝ≥0) ≠ 0 := by positivity
  have hge_nn : (Fintype.card C : ℝ≥0)⁻¹ ≤
      Game.succProbability (selfTargetGame expand radius matrices coins adv 0) := by
    rw [Game.succProbability]
    have htot' : (((Fintype.card C : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        (selfTargetGame expand radius matrices coins adv 0) true := by
      simpa only [ENNReal.coe_inv hc0, ENNReal.coe_natCast] using htot
    simpa only [ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) htot'
  exact not_lt_of_ge (hge_nn.trans hle) hε

/-- **Digest collision-mass lower bound:** if two distinct digests `c₀ ≠ c₁` map to the same valid
polynomial `some v`, then `collisionMass expand ≥ |C|⁻¹`. -/
theorem not_selfTarget_collisionMass_lt {n q : ℕ} {C : Type}
    [Fintype C] [Nonempty C] [DecidableEq C]
    (expand : C → Option (Fin n → ZMod q)) {c₀ c₁ : C} (hne : c₀ ≠ c₁) {v : Fin n → ZMod q}
    (h₀ : expand c₀ = some v) (h₁ : expand c₁ = some v) :
    (Fintype.card C : ℝ≥0∞)⁻¹ ≤ collisionMass expand := by
  rw [collisionMass_eq_card]
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ c₀))
  have hc : 1 ≤ Nat.card {c' : C // c₀ ≠ c' ∧ (expand c₀).isSome ∧ expand c₀ = expand c'} :=
    Nat.card_pos_iff.mpr ⟨⟨c₁, hne, by simp [h₀], h₀.trans h₁.symm⟩, inferInstance⟩
  have hne' : (1 : ℝ≥0∞) / Fintype.card C ≤
      (Nat.card {c' : C // c₀ ≠ c' ∧ (expand c₀).isSome ∧ expand c₀ = expand c'} : ℝ≥0∞) /
        Fintype.card C := by
    gcongr
    exact_mod_cast hc
  simpa only [one_div] using hne'

end BoundaryRefutations

end Cslib.Crypto.ModuleSIS.SelfTarget
