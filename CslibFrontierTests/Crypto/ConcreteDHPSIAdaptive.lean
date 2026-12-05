/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.DHPSI.AdaptiveConcrete
import Mathlib.NumberTheory.LucasLehmer

/-!
# Tests of DH-PSI correctness against adaptive adversaries

The tests are proved in the additive group of `ZMod p` for any prime `p` and are then read at
`p = 7` and at the Mersenne prime `p = 2 ^ 127 - 1`. Every parameter is instantiated and no
security hypothesis is assumed: the group, its primality (by `decide` for `7`, by the Lucas–Lehmer
test for `2 ^ 127 - 1`), the input universe `ZMod p`, the blinding keys `1`, and the points
`0, …, k - 1` that the birthday adversary queries.

With a uniform hash function `ZMod p → ZMod p`, an adversary with at most `queries` hash queries
and at most `pairs` cross pairs wins with probability at most `(queries.choose 2 + pairs) / p`
(`psi_adaptive_correct`). The birthday adversary on `k ≤ p` points has budget `k` queries and one
cross pair and wins with probability at least `min (k * (k - 1) / (4 * p)) 0.63`
(`psi_birthday`). So for `p ≥ 5` the bound `pairs / p` of adversaries without hash queries fails
(`psi_pairs_bound_fails`), and at `p = 2 ^ 127 - 1` even `pairs / 2` fails, by `2 ^ 65` queries.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteDHPSIAdaptive

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open scoped NNReal

/-! ### Parameters -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ^ 127 - 1` is prime, by the Lucas–Lehmer test. -/
local instance : Fact (Nat.Prime (2 ^ 127 - 1)) :=
  ⟨lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)⟩

/-- Adversaries with a hash oracle `ZMod p → ZMod p` that output the two input sets. -/
private abbrev PsiAdversary (p : ℕ) : Type :=
  ProbOracleComp (fun _ : ZMod p => ZMod p) (Finset (ZMod p) × Finset (ZMod p))

/-- The adaptive DH-PSI correctness game with inputs and hash values in `ZMod p` and both keys
`1`. -/
private noncomputable abbrev psiFamily (p : ℕ) [Fact p.Prime] (A : ℕ → PsiAdversary p) (κ : ℕ) :
    Game :=
  DHPSI.adaptiveCorrectnessGame (ZMod p) (1 : (ZMod p)ˣ) 1 (A κ)

/-- The adversaries with at most `r.queries` hash queries and at most `r.pairs` cross pairs. -/
private abbrev PsiWithin (p : ℕ) (κ : ℕ) (r : DHPSI.AdaptiveBudget)
    (A : ℕ → PsiAdversary p) : Prop :=
  (A κ).IsQueryBounded r.queries ∧ ∀ H : ZMod p → ZMod p,
    ∀ s ∈ ((A κ).run fun x => pure (H x)).eval.support, s.1.card * s.2.card ≤ r.pairs

/-- The residues `0, …, k - 1` modulo `p`, for `k ≤ p`. -/
private def points (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ p) : Fin k ↪ ZMod p :=
  (Fin.castLEEmb hk).trans (ZMod.finEquiv p).toEquiv.toEmbedding

/-! ### Adaptive correctness and the birthday attack -/

/-- An adversary with at most `queries` hash queries and at most `pairs` cross pairs wins with
probability at most `(queries.choose 2 + pairs) / p`. -/
theorem psi_adaptive_correct (p : ℕ) [Fact p.Prime] :
    Game.SuccWithin
      (fun (A : ℕ → ProbOracleComp (fun _ : ZMod p => ZMod p)
          (Finset (ZMod p) × Finset (ZMod p))) κ =>
        DHPSI.adaptiveCorrectnessGame (ZMod p) (1 : (ZMod p)ˣ) 1 (A κ))
      (fun κ (r : DHPSI.AdaptiveBudget) A => (A κ).IsQueryBounded r.queries ∧
        ∀ H : ZMod p → ZMod p,
          ∀ s ∈ ((A κ).run fun x => pure (H x)).eval.support, s.1.card * s.2.card ≤ r.pairs)
      (fun _ r => ((r.queries.choose 2 + r.pairs : ℕ) : ℝ≥0) / p) :=
  (DHPSI.adaptiveCorrectnessGame_succWithin (G := fun _ => ZMod p) (X := fun _ => ZMod p)
    (q := fun _ => p) (fun _ => 1) (fun _ => 1)).mono fun _ _ => by simp [ZMod.card]

/-- No error below `min (k * (k - 1) / (4 * p)) 0.63` holds at the budget of `k ≤ p` queries and
one cross pair, by the birthday adversary on the points `0, …, k - 1`. -/
private theorem psi_birthday (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ p)
    {ε : ℕ → DHPSI.AdaptiveBudget → ℝ≥0}
    (hε : (ε 0 ⟨k, 1⟩ : ℝ) < min ((k : ℝ) * (k - 1) / (4 * p)) 0.63) :
    ¬ Game.SuccWithin (psiFamily p) (PsiWithin p) ε := fun H => by
  have hadv := DHPSI.min_le_succProbability_adaptiveCorrectnessGame_birthdayAdversary
    (G := ZMod p) (1 : (ZMod p)ˣ) 1 (points p hk)
  rw [ZMod.card] at hadv
  have hle := H 0 ⟨k, 1⟩ (fun _ => DHPSI.birthdayAdversary (points p hk))
    ⟨DHPSI.isQueryBounded_birthdayAdversary _, fun Hf _ hs =>
      DHPSI.card_mul_card_le_one_of_mem_support_birthdayAdversary _ Hf hs⟩
  exact absurd (hadv.trans (NNReal.coe_le_coe.mpr hle)) (not_le.mpr hε)

/-- For `p ≥ 5` the bound `pairs / p` of adversaries without hash queries fails for adaptive
adversaries: three queries and one cross pair win with probability more than `1 / p`. -/
private theorem psi_pairs_bound_fails (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ¬ Game.SuccWithin (psiFamily p) (PsiWithin p) (fun _ r => (r.pairs : ℝ≥0) / p) := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  refine psi_birthday p (k := 3) (by omega) (lt_min ?_ ?_)
  · rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_one,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_num
    linarith
  · rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_one,
      div_lt_iff₀ (by positivity)]
    linarith

/-! ### The instances `p = 7` and `p = 2 ^ 127 - 1` -/

example :
    Game.SuccWithin (psiFamily 7) (PsiWithin 7)
      (fun _ r => ((r.queries.choose 2 + r.pairs : ℕ) : ℝ≥0) / 7) := by
  simpa only [Nat.cast_ofNat] using psi_adaptive_correct 7

example : ¬ Game.SuccWithin (psiFamily 7) (PsiWithin 7) (fun _ r => (r.pairs : ℝ≥0) / 7) := by
  simpa using psi_pairs_bound_fails 7 (by norm_num)

example :
    Game.SuccWithin (psiFamily (2 ^ 127 - 1)) (PsiWithin (2 ^ 127 - 1))
      (fun _ r => ((r.queries.choose 2 + r.pairs : ℕ) : ℝ≥0) / ((2 ^ 127 - 1 : ℕ) : ℝ≥0)) :=
  psi_adaptive_correct _

example :
    ¬ Game.SuccWithin (psiFamily (2 ^ 127 - 1)) (PsiWithin (2 ^ 127 - 1))
      (fun _ r => (r.pairs : ℝ≥0) / ((2 ^ 127 - 1 : ℕ) : ℝ≥0)) :=
  psi_pairs_bound_fails _ (by norm_num)

/-- With `2 ^ 65` hash queries and one cross pair, the adversary wins with probability at least
`0.63`, so not even the bound `pairs / 2` holds. -/
example :
    ¬ Game.SuccWithin (psiFamily (2 ^ 127 - 1)) (PsiWithin (2 ^ 127 - 1))
      (fun _ r => (r.pairs : ℝ≥0) / 2) :=
  psi_birthday _ (k := 2 ^ 65) (by norm_num) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteDHPSIAdaptive
