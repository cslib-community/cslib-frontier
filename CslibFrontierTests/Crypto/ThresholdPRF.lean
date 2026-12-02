/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.ThresholdPRF
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Tests for Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

Executable `decide` checks, Shamir quorum-independence and Chaum–Pedersen fork-verification
instantiations, joint `(U-shares, eval)` `PMF` uniformity, and negative boundary witnesses for
`Cslib.Crypto.Protocols.ThresholdPRF`:

1. **`(2, 3)` threshold over `ZMod 7` and `(3, 5)` threshold over `ZMod 11`:**
   quorum independence across all `2`-subsets `{0, 1}`, `{0, 2}`, `{1, 2}` over `ZMod 7` and two
   `3`-subsets `{0, 1, 2}`, `{1, 3, 4}` over `ZMod 11`, plus key-additive combination
   `combine_partialEval_add_eq_eval_add`.
2. **Chaum–Pedersen partial-evaluation verification and corrupted-share shift:**
   concrete accepting forks certified by `decide` force `partialEval_eq_of_chaumPedersen_fork`,
   `combine_eq_eval_of_verified_forks` reconstructs `eval` from certified forks on `{0, 1}`, and
   a nonzero shift `δ = 1` strictly corrupts `combine` (`combine_corrupted_shift`).
3. **Joint `(U-shares, eval)` `PMF` secrecy and uniformity:**
   for `|U| = 1 ≤ 1` in `ZMod 7`, `(U-shares, eval k H x)` matches `PMF.uniformOfFintype` with
   exact point mass `49⁻¹`.
4. **Negative degenerate boundaries:**
   `g = 0` makes `vkShare 7 0 2 = vkShare 7 0 5 = 0` while
   `partialEval 7 2 hMap7 0 ≠ partialEval 7 5 hMap7 0`, and `H x = 0` (`hMap7 1 = 0`) collapses all
   evaluations to `0`.
-/

namespace CslibFrontierTests.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ThresholdPRF
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

public section

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Distinct nonzero evaluation points `i ↦ i.val + 1` on `Fin n` in `ZMod q` when `n < q`. -/
@[expose] def pointSucc (q n : ℕ) (i : Fin n) : ZMod q :=
  (i.val : ZMod q) + 1

/-- Shamir parameters `(2, 3)` (`threshold = 1`) over `ZMod 7` with points `1, 2, 3`. -/
@[expose] noncomputable def params7 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := pointSucc 7 3
  point_injective := by
    have hinj : ∀ a b : Fin 3, pointSucc 7 3 a = pointSucc 7 3 b → a.val = b.val := by decide
    exact fun a b hab => Fin.ext (hinj a b hab)
  point_nonzero := by decide

/-- Shamir parameters `(3, 5)` (`threshold = 2`) over `ZMod 11` with points `1, 2, 3, 4, 5`. -/
@[expose] noncomputable def params11 : Shamir.Params (ZMod 11) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point := pointSucc 11 5
  point_injective := by
    have hinj : ∀ a b : Fin 5, pointSucc 11 5 a = pointSucc 11 5 b → a.val = b.val := by decide
    exact fun a b hab => Fin.ext (hinj a b hab)
  point_nonzero := by decide

/-- Sample hash output map `Fin 2 → ZMod 7` mapping `0 ↦ 3`, `1 ↦ 0` (degenerate zero slot). -/
@[expose] def hMap7 : Fin 2 → ZMod 7
  | 0 => 3
  | 1 => 0

/-- Sample hash output map `Fin 2 → ZMod 11` mapping `0 ↦ 4`, `1 ↦ 0`. -/
@[expose] def hMap11 : Fin 2 → ZMod 11
  | 0 => 4
  | 1 => 0

/-- Concrete `(2, 3)` quorum independence over `ZMod 7` across `{0, 1}`, `{0, 2}`, and `{1, 2}`,
and key-additive homomorphic combination for secrets `k₁ = 5`, `k₂ = 3`. -/
theorem zmod7_quorum_independence_and_add (r₁ r₂ : Shamir.Randomness params7) :
    combine params7 ({0, 1} : Finset (Fin 3))
        (fun i => partialEval 7 (Shamir.share params7 r₁ 5 i) hMap7 0) = eval 7 5 hMap7 0 ∧
      combine params7 ({0, 2} : Finset (Fin 3))
          (fun i => partialEval 7 (Shamir.share params7 r₁ 5 i) hMap7 0) = eval 7 5 hMap7 0 ∧
      combine params7 ({1, 2} : Finset (Fin 3))
          (fun i => partialEval 7 (Shamir.share params7 r₁ 5 i) hMap7 0) = eval 7 5 hMap7 0 ∧
      combine params7 ({0, 2} : Finset (Fin 3))
          (fun i =>
            partialEval 7 (Shamir.share params7 r₁ 5 i) hMap7 0 +
              partialEval 7 (Shamir.share params7 r₂ 3 i) hMap7 0) =
        eval 7 (5 + 3) hMap7 0 := by
  have h01 : Shamir.authorized params7 ({0, 1} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  have h02 : Shamir.authorized params7 ({0, 2} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  have h12 : Shamir.authorized params7 ({1, 2} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  refine ⟨combine_partialEval_eq_eval params7 r₁ 5 h01 hMap7 0,
    combine_partialEval_eq_eval params7 r₁ 5 h02 hMap7 0,
    combine_partialEval_eq_eval params7 r₁ 5 h12 hMap7 0,
    combine_partialEval_add_eq_eval_add params7 r₁ r₂ 5 3 h02 hMap7 0⟩

/-- Concrete `(3, 5)` quorum independence over `ZMod 11` across `{0, 1, 2}` and `{1, 3, 4}`. -/
theorem zmod11_quorum_independence (r : Shamir.Randomness params11) :
    combine params11 ({0, 1, 2} : Finset (Fin 5))
        (fun i => partialEval 11 (Shamir.share params11 r 6 i) hMap11 0) =
      combine params11 ({1, 3, 4} : Finset (Fin 5))
        (fun i => partialEval 11 (Shamir.share params11 r 6 i) hMap11 0) := by
  have hs1 : Shamir.authorized params11 ({0, 1, 2} : Finset (Fin 5)) := by
    rw [Shamir.authorized]
    decide
  have hs2 : Shamir.authorized params11 ({1, 3, 4} : Finset (Fin 5)) := by
    rw [Shamir.authorized]
    decide
  exact combine_quorum_independent params11 r 6 hs1 hs2 hMap11 0

/-- Chaum–Pedersen fork verification, verified threshold combination, and corrupted-share shift
over `ZMod 7`: concrete accepting transcripts for `g = 2`, `skShare = 4`, `(vk = 1, y = 5)` at
challenges `1, 2` force `y = partialEval 7 4 hMap7 0`; certified forks across `{0, 1}` reconstruct
`eval 7 5 hMap7 0` even when party `2` deviates; and shifting member `0` by `δ = 1` strictly alters
`combine`. -/
theorem zmod7_chaumPedersen_and_corrupted_shift (r : Shamir.Randomness params7)
    (bad2 : ZMod 7) :
    ((SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, vkShare 7 (2 : ZMod 7) 4, (5 : ZMod 7)) (2, 3) 1 5 ∧
      (SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, vkShare 7 (2 : ZMod 7) 4, (5 : ZMod 7)) (2, 3) 2 2 ∧
      (5 : ZMod 7) = partialEval 7 4 hMap7 0) ∧
      combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => partialEval 7 (Shamir.share params7 r 5 i) hMap7 0) 2 bad2) =
        eval 7 5 hMap7 0 ∧
      combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => partialEval 7 (Shamir.share params7 r 5 i) hMap7 0) 0
            (partialEval 7 (Shamir.share params7 r 5 0) hMap7 0 + 1)) ≠
        eval 7 5 hMap7 0 := by
  have hacc1 :
      (SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, vkShare 7 (2 : ZMod 7) 4, (5 : ZMod 7)) (2, 3) 1 5 := by
    rw [SigmaProtocol.chaumPedersen_accepts_iff]
    decide
  have hacc2 :
      (SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, vkShare 7 (2 : ZMod 7) 4, (5 : ZMod 7)) (2, 3) 2 2 := by
    rw [SigmaProtocol.chaumPedersen_accepts_iff]
    decide
  have hfork : (5 : ZMod 7) = partialEval 7 4 hMap7 0 :=
    partialEval_eq_of_chaumPedersen_fork (Equiv.refl (ZMod 7)).toEmbedding
      (by decide : (2 : ZMod 7) ≠ 0) hMap7 0 4 (by decide : (1 : ZMod 7) ≠ 2) hacc1 hacc2
  have hauth : Shamir.authorized params7 ({0, 1} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  have hcomb :
      combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => partialEval 7 (Shamir.share params7 r 5 i) hMap7 0) 2 bad2) =
        eval 7 5 hMap7 0 := by
    refine combine_eq_eval_of_verified_forks (Equiv.refl (ZMod 7)).toEmbedding params7 r 5
      (by decide : (2 : ZMod 7) ≠ 0) hMap7 0 hauth _ fun i hi => ?_
    have hne : i ≠ 2 := (by decide : ∀ j ∈ ({0, 1} : Finset (Fin 3)), j ≠ 2) i hi
    refine ⟨(0, 0), 1, 2, Shamir.share params7 r 5 i, 2 * Shamir.share params7 r 5 i,
      by decide, ?_, ?_⟩
    · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
        Function.Embedding.refl_apply, one_smul, zero_add, Function.update_of_ne hne,
        vkShare, partialEval, true_and]
    · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
        Function.Embedding.refl_apply, zero_add, Function.update_of_ne hne,
        vkShare, partialEval, mul_smul, true_and]
  exact ⟨⟨hacc1, hacc2, hfork⟩, hcomb,
    combine_corrupted_shift params7 r 5 hauth hMap7 0
      (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) (by decide : (1 : ZMod 7) ≠ 0)⟩

/-- Joint `(U-shares, eval)` `PMF` uniformity over `ZMod 7` for unauthorized coalition
`U = {0}` (`|U| = 1 ≤ 1`): the joint distribution equals `PMF.uniformOfFintype` with exact
point mass `49⁻¹`. -/
theorem zmod7_joint_coalition_eval_uniform :
    (PMF.uniformOfFintype (ZMod 7 × Shamir.Randomness params7)).map
        (fun ⟨k, r⟩ =>
          (fun i : ({0} : Finset (Fin 3)) => Shamir.share params7 r k i, eval 7 k hMap7 0)) =
      PMF.uniformOfFintype ((({0} : Finset (Fin 3)) → ZMod 7) × ZMod 7) ∧
      ((PMF.uniformOfFintype (ZMod 7 × Shamir.Randomness params7)).map
          (fun ⟨k, r⟩ =>
            (fun i : ({0} : Finset (Fin 3)) => Shamir.share params7 r k i, eval 7 k hMap7 0)))
          (fun (_ : ({0} : Finset (Fin 3))) => (2 : ZMod 7), (6 : ZMod 7)) = (49 : ℝ≥0∞)⁻¹ := by
  have hunif := map_coalitionShares_eval_uniform params7 ({0} : Finset (Fin 3))
    (by decide) hMap7 0 (by decide : hMap7 0 ≠ 0) (by rw [ZMod.card])
  refine ⟨hunif, ?_⟩
  rw [hunif, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, show ({0} : Finset (Fin 3)).card = 1 by decide,
    pow_one, ZMod.card]
  norm_num

/-- Negative degenerate boundaries over `ZMod 7`:
`g = 0` identifies `vkShare 7 0 2 = vkShare 7 0 5 = 0` while
`partialEval 7 2 hMap7 0 ≠ partialEval 7 5 hMap7 0` (witnessing why `g ≠ 0` is required in
`partialEval_eq_of_chaumPedersen_fork`), and `hMap7 1 = 0` collapses all evaluations to `0` while
distinct keys stay distinct under `vkShare`. -/
example :
    vkShare 7 (0 : ZMod 7) 2 = vkShare 7 (0 : ZMod 7) 5 ∧
      partialEval 7 2 hMap7 0 ≠ partialEval 7 5 hMap7 0 ∧
      eval 7 5 hMap7 1 = 0 ∧
      eval 7 3 hMap7 1 = 0 ∧
      vkShare 7 (2 : ZMod 7) 5 ≠ vkShare 7 (2 : ZMod 7) 3 := by
  decide

end

end CslibFrontierTests.Crypto.Protocols.ThresholdPRF
