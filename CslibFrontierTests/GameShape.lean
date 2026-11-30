/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of unified extensive-form bit-block games)

public import CslibFrontier.Computability.Complexity.Classes.IP.Games.PolyRounds

/-!
# Unified extensive-form bit-block games (`GameShape`) clients

Concrete clients exercising:
* `GameShape.evalNat`, `GameShape.evalRat` (maximizing and minimizing prover), and move-order
  sensitivity on matching-bit games;
* deterministic prover strategies (`GameShape.evalNatWithProver`,
  `GameShape.exists_evalNatWithProver_eq`);
* parallel repetition multiplicativity (`GameShape.evalNat_repeatShape_prod`,
  `GameShape.evalRat_repeatShape_prod`) on concrete two-copy shapes;
* uniform-width padding elimination (`GameShape.evalRat_stripPad`,
  `GameShape.evalNat_stripPad_isPadded`);
* constant-pattern equalities `AMGameClass_eq_AMPolyGameClass`, `AMk_eq_AMPolyRounds`,
  `IPGameClass_eq_IPPolyGameClass`, and `IPk_eq_IPPolyRounds`.
-/

public section

namespace CslibFrontierTests.GameShape

open Cslib Cslib.Complexity GameShape

/-- Payoff `1` when the first two bits match, `0` otherwise. -/
@[expose] def matchNat (t : List Bool) : ℕ :=
  if t.getD 0 false = t.getD 1 false then 1 else 0

/-- Rational version of `matchNat`. -/
@[expose] def matchRat (t : List Bool) : ℚ := (matchNat t : ℚ)

private theorem evalRat_matchBit_vp :
    evalRat true [(.verifier, 1), (.prover, 1)] matchRat = 1 := by
  have h : (evalNat [(.verifier, 1), (.prover, 1)] matchNat : ℚ) = 2 := by
    exact_mod_cast (by decide : evalNat [(.verifier, 1), (.prover, 1)] matchNat = 2)
  rw [evalNat_eq_two_pow_mul_evalRat] at h
  change (2 : ℚ) ^ verifierBits [(.verifier, 1), (.prover, 1)] *
    evalRat true [(.verifier, 1), (.prover, 1)] matchRat = 2 at h
  norm_num [verifierBits] at h ⊢
  linarith

private theorem evalRat_matchBit_pv :
    evalRat true [(.prover, 1), (.verifier, 1)] matchRat = 1 / 2 := by
  have h : (evalNat [(.prover, 1), (.verifier, 1)] matchNat : ℚ) = 1 := by
    exact_mod_cast (by decide : evalNat [(.prover, 1), (.verifier, 1)] matchNat = 1)
  rw [evalNat_eq_two_pow_mul_evalRat] at h
  change (2 : ℚ) ^ verifierBits [(.prover, 1), (.verifier, 1)] *
    evalRat true [(.prover, 1), (.verifier, 1)] matchRat = 1 at h
  norm_num [verifierBits] at h ⊢
  linarith

/-- Order matters: `[V 1, P 1]` yields count `2` while `[P 1, V 1]` yields count `1`. -/
theorem evalNat_order_sensitive :
    evalNat [(.verifier, 1), (.prover, 1)] matchNat = 2 ∧
      evalNat [(.prover, 1), (.verifier, 1)] matchNat = 1 := by
  decide

/-- Minimizing vs maximizing rational value on `[V 1, P 1]`: a maximizing prover always matches
(`1`) while a minimizing prover always mismatches (`0`). -/
theorem evalRat_max_vs_min :
    evalRat true [(.verifier, 1), (.prover, 1)] matchRat = 1 ∧
      evalRat false [(.verifier, 1), (.prover, 1)] matchRat = 0 := by
  refine ⟨evalRat_matchBit_vp, ?_⟩
  rw [show matchRat = fun t => 1 - (1 - matchRat t) by funext t; ring, evalRat_one_sub]
  have hnot : evalRat true [(.verifier, 1), (.prover, 1)] (fun t => 1 - matchRat t) = 1 := by
    have h : (evalNat [(.verifier, 1), (.prover, 1)] (fun t => 1 - matchNat t) : ℚ) = 2 := by
      exact_mod_cast
        (by decide : evalNat [(.verifier, 1), (.prover, 1)] (fun t => 1 - matchNat t) = 2)
    rw [evalNat_eq_two_pow_mul_evalRat] at h
    have hcast : (fun t => ((1 - matchNat t : ℕ) : ℚ)) = fun t => 1 - matchRat t := by
      funext t
      dsimp only [matchRat, matchNat]
      split_ifs <;> norm_num
    rw [hcast] at h
    norm_num [verifierBits] at h ⊢
    linarith
  simp only [Bool.not_false, hnot]
  norm_num

/-- A concrete optimal strategy for `[V 1, P 1]` echoes the verifier's first bit, attaining `2`,
while the constant-`false` strategy attains only `1`. -/
theorem evalNatWithProver_strategies :
    evalNatWithProver (fun _ p => p) [(.verifier, 1), (.prover, 1)] 0 [] matchNat = 2 ∧
      evalNatWithProver (fun _ _ => [false]) [(.verifier, 1), (.prover, 1)] 0 [] matchNat = 1 := by
  decide

/-- Parallel repetition of `[V 1, P 1]` (`2` copies) multiplies counts: `2 * 2 = 4`. -/
theorem evalNat_repeatShape_vp :
    evalNat (repeatShape 2 [(.verifier, 1), (.prover, 1)])
        (fun w => ∏ i : Fin 2, matchNat (copyTranscript 2 i [(.verifier, 1), (.prover, 1)] w)) =
      4 := by
  rw [evalNat_repeatShape_prod]
  decide

/-- Parallel repetition of `[P 1, V 1]` (`2` copies) multiplies counts (`1 * 1 = 1`) and rational
values (`(1/2) * (1/2) = 1/4`). -/
theorem repeatShape_pv_multiplicative :
    evalNat (repeatShape 2 [(.prover, 1), (.verifier, 1)])
        (fun w => ∏ i : Fin 2, matchNat (copyTranscript 2 i [(.prover, 1), (.verifier, 1)] w)) =
        1 ∧
      evalRat true (repeatShape 2 [(.prover, 1), (.verifier, 1)])
        (fun w => ∏ i : Fin 2, matchRat (copyTranscript 2 i [(.prover, 1), (.verifier, 1)] w)) =
        1 / 4 := by
  constructor
  · rw [evalNat_repeatShape_prod]
    decide
  · rw [evalRat_repeatShape_prod true 2 [(.prover, 1), (.verifier, 1)] (fun _ => matchRat)
      (fun _ t => by dsimp only [matchRat, matchNat]; split_ifs <;> norm_num)]
    simp [evalRat_matchBit_pv]
    norm_num

/-- Uniform-width padding to width `3` preserves both `evalRat` (via `stripPad`) and `evalNat`
(via `stripPad` restricted to `isPadded`). -/
theorem stripPad_preserves_values :
    evalNat [(.verifier, 3), (.prover, 3)]
        (fun w => if isPadded 3 [(.verifier, 1), (.prover, 1)] w then
          matchNat (stripPad 3 [(.verifier, 1), (.prover, 1)] w) else 0) = 2 ∧
      evalRat true [(.verifier, 3), (.prover, 3)]
        (fun w => matchRat (stripPad 3 [(.verifier, 1), (.prover, 1)] w)) = 1 := by
  have hle : ∀ x ∈ ([(.verifier, 1), (.prover, 1)] : GameShape), x.2 ≤ 3 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  constructor
  · change evalNat ([(.verifier, 1), (.prover, 1)].map fun x => (x.1, 3))
      (fun w => if isPadded 3 [(.verifier, 1), (.prover, 1)] w then
        matchNat (stripPad 3 [(.verifier, 1), (.prover, 1)] w) else 0) = 2
    rw [evalNat_stripPad_isPadded 3 [(.verifier, 1), (.prover, 1)] hle matchNat]
    decide
  · change evalRat true ([(.verifier, 1), (.prover, 1)].map fun x => (x.1, 3))
      (fun w => matchRat (stripPad 3 [(.verifier, 1), (.prover, 1)] w)) = 1
    rw [evalRat_stripPad true 3 [(.verifier, 1), (.prover, 1)] hle matchRat]
    exact evalRat_matchBit_vp

/-- Constant-pattern dynamic AM and IP classes coincide with their fixed-polynomial-shape
classes. -/
theorem constant_pattern_poly_equalities {α : Type} (enc : α ↪ List Bool)
    (π : List GamePlayer) (k : ℕ) :
    AMGameClass enc π = AMPolyGameClass enc (fun _ => π) ∧
      AMk enc k = AMPolyRounds enc (fun _ => k) ∧
      IPGameClass enc π = IPPolyGameClass enc (fun _ => π) ∧
      IPk enc k = IPPolyRounds enc (fun _ => k) :=
  ⟨AMGameClass_eq_AMPolyGameClass π, AMk_eq_AMPolyRounds k,
    IPGameClass_eq_IPPolyGameClass π, IPk_eq_IPPolyRounds k⟩

end CslibFrontierTests.GameShape

end
