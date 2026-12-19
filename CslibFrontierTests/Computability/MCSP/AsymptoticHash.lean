/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.SharpMagnification.AsymptoticHash
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Executable & Non-Vacuity Tests for CLY22 Constructions 4–5 and Theorem 3.9

Tests the explicit binary-seeded hash modules introduced for Issue #14011:

1. Executable kernel checks (`decide`) for `greedyHighGirthEdges`, `lazyShearWalkVertices`,
   `expwHashEval`, `feistelWalkPermEval`, and `kwiseBitsCoordEval`.
2. Concrete non-vacuity of `explicitExpanderWalkHashB2` (CLY22 Construction 4 / Lemma 3.5)
   including exact seed-length formula and pointwise evaluator agreement.
3. Concrete non-vacuity of `clyFinalHashB2` and `asymptotic_clyFinalHashB2_theorem39`
   (CLY22 Construction 5 / Theorem 3.9) at `n = 2 ^ (2 ^ 15)` (`L = 32768`, `LL = 15`,
   `ℓ = 55924`) with collision probability `< 1`, `O(ℓ * L ^ 3)` binary seed length, and
   `2 * n + n / (32 * LL) + 1` circuit size.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.MCSP.AsymptoticHash

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.SharpMagnification Turing.MultiTapeTM

-- 1. Executable deterministic greedy high-girth edge list (`m = 10, d = 2, g = 3, E = 5`).
example :
    (greedyHighGirthEdges 10 2 3 5).length = 5 ∧
    (greedyHighGirthEdges 10 2 3 5).all (fun e => decide (e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2)) =
      true := by
  decide

-- 2. Executable lazy shear-translation walk vertices (`w = 2, t = 2`).
example :
    let seed : List Bool := [true, false, false, true, false, false, false, false, true, false,
      true, false]
    let verts := lazyShearWalkVertices 2 4 seed (decodePairNat 2 seed) 2
    verts.length = 3 ∧ verts.all (fun v => decide (v.1 < 4 ∧ v.2 < 4)) = true := by
  decide

-- 3. Executable Construction 4 evaluator `expwHashEval` (`n = 4, ℓ = 3`).
example :
    let s := expwSeedLen 4 3
    (expwHashEval 4 3 (List.replicate s false) [true, false, true, true]).length = 3 := by
  decide

-- 4. Executable expander-walk Feistel permutation evaluator (`p = 5, rPoly = 2, chunk = 2, t = 1`).
example :
    let s := feistelWalkSeedLen 2 2 1
    let uv := feistelWalkPermEval 5 2 2 1 (List.replicate s true) (2, 3)
    uv.1 < 5 ∧ uv.2 < 5 := by
  decide

-- 5. Executable binary-seeded k-wise coordinate sampler (`n = 8, q = 11, k = 4, chunk = 4`).
example :
    kwiseBitsCoordEval 8 11 4 4 (List.replicate 16 true) 3 < 8 := by
  decide

-- 6. Explicit Construction 4 / Lemma 3.5 witness: exact binary seed type and evaluator agreement.
example (s : BitString (expwSeedLen 16 4)) (x : BitString 16) :
    expwSeedLen 16 4 = 2 * smallBiasDegree 16 10 + 12 ∧
    ofList 4 (expwHashEval 16 4 (List.ofFn s) (List.ofFn x)) =
      ((explicitExpanderWalkHashB2 16 4 (by decide)).circuit s).eval fullInterpretation x :=
  ⟨rfl, ofList_expwHashEval_eq_eval (by decide) s x⟩

-- 7. Concrete non-vacuity witness for CLY22 Theorem 3.9 (`clyFinalHashB2`) at `n = 2 ^ (2 ^ 15)`:
-- `L = 32768`, `LL = 15`, `ℓ = 55924`, collision bound `3 * exp (-ℓ / 20480) < 1`,
-- explicit `O(ℓ * L ^ 3)` binary seed length, and `B₂` size `≤ 2 * n + n / (32 * LL) + 1`.
example (n : ℕ) (hn_eq : n = 2 ^ (2 ^ 15)) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := clyPolylogMaxOutputLength n
    ℓ = 55924 ∧
    3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * L ^ 3 ∧
    2 * n + 2 * clyModerateWidth n * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 ∧
    Nonempty (ExplicitHashB2 n ℓ (clyFinalSeedLen n ℓ)
      (2 * n + 2 * clyModerateWidth n * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  intro L LL ℓ
  have hL : L = 2 ^ 15 := by
    dsimp only [L]
    rw [hn_eq]
    exact Nat.log_pow (by decide : 1 < 2) (2 ^ 15)
  have hLL : LL = 15 := by
    dsimp only [LL]
    rw [hL]
    exact Nat.log_pow (by decide : 1 < 2) 15
  have hℓ : ℓ = 55924 := by
    dsimp only [ℓ, clyPolylogMaxOutputLength]
    change L ^ 2 / (1280 * LL) = 55924
    rw [hL, hLL]
    decide
  have hn128 : 2 ^ 128 ≤ n := by
    rw [hn_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide : 128 ≤ 2 ^ 15)
  have hlt : 3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 := by
    rw [hℓ, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have he : (3 : ℝ) < Real.exp 2 := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
      nlinarith only [Real.exp_one_gt_d9]
    have h2le : (2 : ℝ) ≤ (55924 : ℝ) / 20480 := by norm_num
    exact he.trans_le (Real.exp_le_exp.mpr h2le)
  have hmul : ℓ * (64 * LL) ≤ L ^ 2 := by
    rw [hℓ, hL, hLL]; decide
  have hsize : 2 * n + 2 * clyModerateWidth n * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hdiv := sharp_hash_overhead_le n (by rw [hLL]; decide) hmul
    exact Nat.add_le_add_right (Nat.add_le_add_left hdiv _) 1
  refine ⟨hℓ, hlt, clyFinalSeedLen_le hn128 (by omega) le_rfl, hsize,
    ⟨clyFinalHashB2 n ℓ hn128 (by omega) le_rfl⟩⟩

-- 8. Instantiation of the full asymptotic Theorem 3.9 statement on `clyPolylogMaxOutputLength`.
example :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyFinalHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBits ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun n => (clyFinalSeedLen n (clyPolylogMaxOutputLength n) : ℝ))
      (fun n => ((Nat.log 2 n : ℝ) ^ 5)) := by
  have hℓ : ∀ᶠ n in Filter.atTop,
      1 ≤ clyPolylogMaxOutputLength n ∧
        clyPolylogMaxOutputLength n ≤ clyPolylogMaxOutputLength n := by
    let k : ℕ := 16384
    filter_upwards [Filter.eventually_ge_atTop (2 ^ k)] with n hn
    refine ⟨?_, le_rfl⟩
    have hL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    clear hn
    have hL' : 16384 ≤ Nat.log 2 n := hL
    have hLL : 14 ≤ Nat.log 2 (Nat.log 2 n) :=
      Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 14 ≤ Nat.log 2 n)
    have hpow : 1024 * Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := by
      have grow (m : ℕ) (hm : 14 ≤ m) : 1024 * m ≤ 2 ^ m := by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m _ ih => rw [pow_succ]; omega
      exact (grow _ hLL).trans (Nat.pow_log_le_self _ (by omega))
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hL', hLL, hpow])
  have h := asymptotic_clyFinalHashB2_theorem39 hℓ
  exact ⟨h.1, h.2.1⟩

end CslibFrontierTests.Computability.MCSP.AsymptoticHash
