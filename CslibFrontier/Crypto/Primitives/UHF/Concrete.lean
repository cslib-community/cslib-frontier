/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.UHF.Computational
public import CslibFrontier.Crypto.Primitives.UHF.Finite
public import CslibFrontier.Crypto.Primitives.UHF.PairwiseUnpredictability
public import CslibFrontier.Crypto.Primitives.UHF.PolynomialPrediction
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete universal-hash bounds, reductions, and boundary refutations

This module lifts the finite and computational universal-hash results in
`CslibFrontier.Crypto.Primitives.UHF.Finite`, `.Computational`, and `.PolynomialPrediction` into
`Game.SuccWithin`, together with genuine concrete threshold and pigeonhole refutations:

* **Multi-query `ε`-UHF bound** (`succWithin_multiQueryExperiment`): against an `ε n`-UHF with
  uniform keys, any adversary whose supported message lists have length at most `Q n r` wins
  `multiQueryExperiment` with probability at most `(Nat.choose (Q n r) 2 : ℝ≥0) * ε n`.
* **Multi-query reduction step helper** (`succWithin_multiQueryGame_of_reduction_le`): conditional
  step helper lifting `succProbability_multiQueryGame_le_collisionPairReduction` to transfer
  `(SourceWithin, ε)` collision security of `collisionGame` into
  `(TargetWithin, fun n r => ((Q n r : ℝ≥0) ^ 2 / 2) * ε n (mapRes n r))`-security of
  `multiQueryGame` (without claiming a runtime bound unless `SourceWithin` enforces it).
* **Exhaustive-search threshold refutation** (`not_succWithin_collisionExperiment_of_exists_gt`):
  via `bestCollisionGuess_wins` (Exercise 7.3), if any distinct pair collides with probability
  strictly above `ε n₀ r₀` on a finite enumerated message space, exhaustive search refutes
  `Game.SuccWithin`.
* **Digest-cardinality pigeonhole refutation**
  (`not_succWithin_multiQueryExperiment_of_pigeonhole`): any `Nodup` list of length strictly
  exceeding `Fintype.card (Y n₀)` collides with probability `1`, refuting `Game.SuccWithin` for
  every `ε n₀ r₀ < 1`.
* **Polynomial hash unpredictability break** (`not_succWithin_predictionExperiment_xpolyHash`):
  `xpolyPrediction` breaks `xpolyHash` in `predictionExperiment` with probability `1`, refuting
  `Game.SuccWithin` for every `ε n₀ r₀ < 1`.
-/

public section

namespace Cslib.Crypto.UHF

open Cslib.Probability
open scoped ENNReal NNReal

section ConcreteBounds

/-- Concrete multi-query `Game.SuccWithin` bound for `ε`-universal hashes (`IsUniversalHash` with
uniform finite keys): every adversary supported on lists of length at most `Q n r` wins
`multiQueryExperiment` with probability at most `(Nat.choose (Q n r) 2 : ℝ≥0) * ε n`. -/
theorem succWithin_multiQueryExperiment {K M Y : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (H : ∀ n, K n → M n → Y n) (ε : ℕ → ℝ≥0)
    (hH : ∀ n, IsUniversalHash (PMF.uniformOfFintype (K n)) (H n) (ε n))
    {Within : ℕ → Resource → (∀ n, ProbComp (List (M n))) → Prop}
    (Q : ℕ → Resource → ℕ)
    (hQ : ∀ n r A, Within n r A → ∀ ms ∈ (ProbComp.eval (A n)).support, ms.length ≤ Q n r) :
    Game.SuccWithin
      (fun (A : ∀ n, ProbComp (List (M n))) n => ProbComp.eval (multiQueryExperiment (H n) (A n)))
      Within (fun n r => (Nat.choose (Q n r) 2 : ℝ≥0) * ε n) := by
  intro n r A hw
  have hle := eval_multiQueryExperiment_le (hH n) (hQ n r A hw)
  have hfin : (((Nat.choose (Q n r) 2 : ℕ) : ℝ≥0∞) * (ε n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  rw [Game.succProbability]
  refine (ENNReal.toNNReal_mono hfin hle).trans_eq ?_
  simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, ENNReal.toNNReal_coe]

/-- Step helper lifting `succProbability_multiQueryGame_le_collisionPairReduction`: conditional on
`(SourceWithin, ε)` single-pair collision security of `collisionGame`, any multi-query adversary
family satisfying `TargetWithin` (with supported output lists of length `≤ Q n r` mapped into
`SourceWithin` via `collisionPairReduction`) satisfies `Game.SuccWithin` for `multiQueryGame` with
bound `((Q n r : ℝ≥0) ^ 2 / 2) * ε n (mapRes n r)`. Because `SourceWithin` and `TargetWithin` are
arbitrary, meaningful computational security holds only when `SourceWithin` charges runtime or
description budgets rather than transitions alone. -/
theorem succWithin_multiQueryGame_of_reduction_le {D M : Type} {K Y : D → Type}
    {SourceResource TargetResource : Type*}
    [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)] [DecidableEq M] [∀ d, DecidableEq (Y d)]
    {setup : ℕ → ProbComp D} {valid : ℕ → D → M → Bool} {H : ℕ → (d : D) → K d → M → Y d}
    {SourceWithin : ℕ → SourceResource → (ℕ × D → ProbComp (CollisionGuess M)) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ × D → ProbComp (List M)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (collisionGame setup valid H) SourceWithin ε)
    (fallback : M) (mapRes : ℕ → TargetResource → SourceResource) (Q : ℕ → TargetResource → ℕ)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) fun p => collisionPairReduction fallback (A p))
    (hlen : ∀ n r A, TargetWithin n r A →
      ∀ d ∈ (ProbComp.eval (setup n)).support,
        ∀ ms ∈ (ProbComp.eval (A (n, d))).support, ms.length ≤ Q n r) :
    Game.SuccWithin (multiQueryGame setup valid H) TargetWithin
      (fun n r => ((Q n r : ℝ≥0) ^ 2 / 2) * ε n (mapRes n r)) := by
  refine (Game.SuccWithin.of_reduction hsource
    (fun (A : ℕ × D → ProbComp (List M)) p => collisionPairReduction fallback (A p)) mapRes
    (fun n r => (Q n r : ℝ≥0) ^ 2 / 2) (fun _ _ => 0) hwithin
    fun n r A hw => ?_).mono fun _ _ => by simp
  simpa only [add_zero] using
    succProbability_multiQueryGame_le_collisionPairReduction setup valid H fallback A n
      (hlen n r A hw)

end ConcreteBounds

section Refutations

/-- **Exercise 7.3 threshold refutation:** if `messages` enumerates `M n₀` and some distinct pair
`(m, m')` collides with probability strictly above `ε n₀ r₀`, `bestCollisionGuess` yields an
explicit pure guess witnessing `¬ Game.SuccWithin`. -/
theorem not_succWithin_collisionExperiment_of_exists_gt {K M Y : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, Nonempty (M n)] [∀ n, DecidableEq (Y n)]
    (H : ∀ n, K n → M n → Y n)
    (Within : ℕ → Resource → (∀ n, ProbComp (CollisionGuess (M n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (messages : List (M n₀))
    (complete : ∀ m : M n₀, m ∈ messages) {m m' : M n₀} (hne : m ≠ m')
    (hgt : (ε n₀ r₀ : ℝ≥0∞) <
      (PMF.uniformOfFintype (K n₀)).toOuterMeasure {k | H n₀ k m = H n₀ k m'})
    (hw : ∀ guess : CollisionGuess (M n₀),
      bestCollisionGuess (H n₀) messages = some guess →
      Within n₀ r₀ fun n =>
        if hn : n = n₀ then hn ▸ pure guess
        else let d := Classical.arbitrary (M n); pure ⟨d, d⟩) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbComp (CollisionGuess (M n))) n =>
        ProbComp.eval (collisionExperiment (H n) (A n)))
      Within ε := by
  intro hsucc
  obtain ⟨guess, hbest, hwin⟩ := bestCollisionGuess_wins (H n₀) messages complete hne hgt
  let A : ∀ n, ProbComp (CollisionGuess (M n)) := fun n =>
    if hn : n = n₀ then hn ▸ pure guess
    else let d := Classical.arbitrary (M n); pure ⟨d, d⟩
  have hlt : ε n₀ r₀ <
      Game.succProbability (ProbComp.eval (collisionExperiment (H n₀) (A n₀))) := by
    rw [Game.succProbability, ← ENNReal.coe_lt_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
    simpa [A] using hwin
  exact not_le_of_gt hlt (hsucc n₀ r₀ A (hw guess hbest))

/-- **Digest-cardinality pigeonhole refutation:** when `messages : List (M n₀)` is `Nodup` and
longer than `Fintype.card (Y n₀)`, `messages` wins `multiQueryExperiment (H n₀)` with probability
`1`, refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`. -/
theorem not_succWithin_multiQueryExperiment_of_pigeonhole {K M Y : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)] [∀ n, Fintype (Y n)]
    (H : ∀ n, K n → M n → Y n)
    (Within : ℕ → Resource → (∀ n, ProbComp (List (M n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (messages : List (M n₀))
    (hnodup : messages.Nodup) (hlt : Fintype.card (Y n₀) < messages.length)
    (hw : Within n₀ r₀ fun n => if hn : n = n₀ then hn ▸ pure messages else pure [])
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbComp (List (M n))) n => ProbComp.eval (multiQueryExperiment (H n) (A n)))
      Within ε := by
  intro hsucc
  have hcol : ∀ k : K n₀,
      ∃ m ∈ messages, ∃ m' ∈ messages, m ≠ m' ∧ H n₀ k m = H n₀ k m' := by
    intro k
    have hcard : Fintype.card (Y n₀) < Fintype.card (Fin messages.length) := by
      simpa [Fintype.card_fin] using hlt
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin messages.length => H n₀ k messages[idx])
        hcard
    refine ⟨messages[i], List.getElem_mem _, messages[j], List.getElem_mem _, ?_, heq⟩
    exact fun h => hij (Fin.ext (hnodup.getElem_inj_iff.mp h))
  let A : ∀ n, ProbComp (List (M n)) := fun n =>
    if hn : n = n₀ then hn ▸ pure messages else pure []
  have h1 : Game.succProbability (ProbComp.eval (multiQueryExperiment (H n₀) (A n₀))) = 1 := by
    have htrue : ProbComp.eval (multiQueryExperiment (H n₀) (A n₀)) = PMF.pure true := by
      suffices hmap : (PMF.uniformOfFintype (K n₀)).map (fun _ => true) = PMF.pure true by
        simpa [A, multiQueryExperiment, hcol] using hmap
      refine PMF.ext fun b => ?_
      cases b
      · simp only [PMF.map_apply, Bool.false_eq_true, ↓reduceIte, tsum_zero, PMF.pure_apply]
      · simp only [PMF.map_apply, ↓reduceIte, tsum_fintype, PMF.uniformOfFintype_apply,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PMF.pure_apply]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
    rw [htrue, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ A hw)

/-- **Exercise 7.29 break on `xpolyHash`:** when one-block messages are allowed (`1 ≤ ℓ`),
`xpolyPrediction hℓ` wins `predictionExperiment` against `xpolyHash` over any finite field `F n₀`
with probability `1`, refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`. -/
theorem not_succWithin_predictionExperiment_xpolyHash {F : ℕ → Type} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (Within : ℕ → Resource →
      (∀ n, PredictionAdversary {m : List (F n) // m.length ≤ ℓ} (F n) Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (fun n => xpolyPrediction (F := F n) hℓ)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, PredictionAdversary {m : List (F n) // m.length ≤ ℓ} (F n) Unit) n =>
        ProbComp.eval
          (predictionExperiment (fun k m => xpolyHash k m.val) (A n)))
      Within ε := by
  intro hsucc
  have h1 : Game.succProbability (ProbComp.eval
      (predictionExperiment (fun k (m : {m : List (F n₀) // m.length ≤ ℓ}) => xpolyHash k m.val)
        (xpolyPrediction hℓ))) = 1 := by
    rw [Game.succProbability, eval_predictionExperiment_xpolyHash hℓ, ENNReal.toNNReal_one]
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ (fun n => xpolyPrediction (F := F n) hℓ) hw)

end Refutations

end Cslib.Crypto.UHF
