/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Units

/-!
# Tests for Pietrzak Recursive Halving Verifiable Delay Function

Executable `decide` checks (zero `native_decide`) and soundness/extraction instantiations for
`CslibFrontier.Crypto.Protocols.PietrzakVDF`:

1. **Concrete evaluation, iterative squaring, and completeness (`(ZMod 23)ˣ`, `(ZMod 15)ˣ`):**
   `iterSquare` matches `eval` and `verifyBool` accepts `prove k x r` for `k = 0, 1, 2`
   (`T = 1, 2, 4` squarings).
2. **Concrete low-order forgery and extraction (`u = -1` of order `2` in `(ZMod 23)ˣ`):**
   for `y = (-1) * eval g23 4` (`≠ eval g23 4`), dishonest midpoint `μ = (-1) * eval g23 2` fools
   odd challenges (`r₀ = 1, 3` with `r₁ = 5`) across `k = 2` rounds, and `exists_lowOrder_of_fork`
   + `one_lt_orderOf_and_dvd_of_pow_eq_one` extract `u ≠ 1` with `1 < orderOf u` dividing `3 - 1`.
3. **Negative honest-midpoint and coprime-group soundness boundaries:**
   `halving_sound_honest_mid` blocks any challenge when `μ = eval x t` and `y ≠ eval x (2 * t)`,
   and `eq_one_of_pow_eq_one_of_coprime` rules out any challenge gap coprime to `22` (such as
   `1 < 4`) in `(ZMod 23)ˣ`.
-/

namespace CslibFrontierTests.Crypto.PietrzakVDF

open Cslib.Crypto.Protocols.PietrzakVDF

public section

/-- Generator `2 : (ZMod 23)ˣ` (`2 * 12 ≡ 1 mod 23`, generating the order-`11` subgroup). -/
@[expose] def g23 : (ZMod 23)ˣ := ⟨2, 12, by decide, by decide⟩

/-- Element `3 : (ZMod 23)ˣ` (`3 * 8 ≡ 1 mod 23`) used as a wrong output witness. -/
@[expose] def h23 : (ZMod 23)ˣ := ⟨3, 8, by decide, by decide⟩

/-- Element `2 : (ZMod 15)ˣ` (`2 * 8 ≡ 1 mod 15`, order `4`). -/
@[expose] def g15 : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩

/-- Negative-identity element `-1 : (ZMod 23)ˣ` of order `2`. -/
@[expose] def negOne23 : (ZMod 23)ˣ := -1

/-- Concrete `iterSquare` matches `eval`, and `verifyBool` accepts `prove` for `k = 0, 1, 2` in
both `(ZMod 23)ˣ` and `(ZMod 15)ˣ`. -/
example :
    iterSquare g23 1 = eval g23 1 ∧
      iterSquare g23 2 = eval g23 2 ∧
      iterSquare g23 4 = eval g23 4 ∧
      verifyBool 0 ⟨g23, eval g23 (2 ^ 0)⟩ Fin.elim0 (prove 0 g23 Fin.elim0) = true ∧
      verifyBool 1 ⟨g23, eval g23 (2 ^ 1)⟩ ![3] (prove 1 g23 ![3]) = true ∧
      verifyBool 2 ⟨g23, eval g23 (2 ^ 2)⟩ ![3, 5] (prove 2 g23 ![3, 5]) = true ∧
      verifyBool 0 ⟨g15, eval g15 (2 ^ 0)⟩ Fin.elim0 (prove 0 g15 Fin.elim0) = true ∧
      verifyBool 1 ⟨g15, eval g15 (2 ^ 1)⟩ ![3] (prove 1 g15 ![3]) = true ∧
      verifyBool 2 ⟨g15, eval g15 (2 ^ 2)⟩ ![3, 5] (prove 2 g15 ![3, 5]) = true := by
  decide

/-- False 2-round claim in `(ZMod 23)ˣ` with output flipped by `-1 : (ZMod 23)ˣ`. -/
@[expose] def forgedInst23 : VdfInstance (ZMod 23)ˣ :=
  ⟨g23, negOne23 * eval g23 (2 ^ 2)⟩

/-- Dishonest round-0 midpoint `-eval g23 2` paired with an honest continuation after folding at
challenge `r₀ = 1`. -/
@[expose] def forgedProof23 : Fin 2 → (ZMod 23)ˣ :=
  Fin.cases (negOne23 * eval g23 2)
    (prove 1 (g23 ^ 1 * (negOne23 * eval g23 2)) ![5])

/-- Concrete low-order forgery in `(ZMod 23)ˣ`: `forgedInst23.y ≠ eval g23 4`, yet `verifyBool`
accepts `forgedProof23` at `![1, 5]`, and the dishonest midpoint `-eval g23 2` passes the folded
claim at both `r₀ = 1` and `r₀ = 3` because `u = -1` satisfies `u ≠ 1` and `u ^ 2 = 1`. -/
example :
    forgedInst23.y ≠ eval forgedInst23.x (2 ^ 2) ∧
      verifyBool 2 forgedInst23 ![1, 5] forgedProof23 = true ∧
      (foldInstance forgedInst23 (forgedProof23 0) 1).y =
        eval (foldInstance forgedInst23 (forgedProof23 0) 1).x (2 ^ 1) ∧
      (foldInstance forgedInst23 (forgedProof23 0) 3).y =
        eval (foldInstance forgedInst23 (forgedProof23 0) 3).x (2 ^ 1) ∧
      negOne23 ≠ 1 ∧
      negOne23 ^ (3 - 1) = 1 := by
  decide

/-- Single-step soundness and multi-round `exists_lowOrder_of_fork` instantiation on
`(forgedInst23, forgedProof23)`: extracts `j = 0`, `u = -1 ≠ 1`, `u ^ 2 = 1`, and `1 < orderOf u`
with `orderOf u ∣ 2`. -/
theorem concrete23_forged_lowOrder_extraction :
    let u := forgedProof23 0 * (eval forgedInst23.x 2)⁻¹
    u = negOne23 ∧
      u ≠ 1 ∧
      u ^ (3 - 1) = 1 ∧
      1 < orderOf u ∧
      orderOf u ∣ (3 - 1) ∧
      ∃ j : Fin 2,
        let instJ := stepInstance 2 forgedInst23 ![1, 5] forgedProof23 j.castSucc
        let uj := forgedProof23 j * (eval instJ.x (2 ^ (2 - 1 - j.val)))⁻¹
        uj ≠ 1 ∧ uj ^ Int.natAbs ((3 : ℤ) - (![1, 5] : Fin 2 → ℕ) j) = 1 := by
  have hver : verify 2 forgedInst23 ![1, 5] forgedProof23 :=
    (verifyBool_eq_true_iff 2 forgedInst23 ![1, 5] forgedProof23).mp (by decide)
  have hne : forgedInst23.y ≠ eval forgedInst23.x (2 ^ 2) := by decide
  have hsound := halving_soundness forgedInst23 2 (by decide) (by decide : 1 < 3)
    (by decide : (foldInstance forgedInst23 (forgedProof23 0) 1).y =
      eval (foldInstance forgedInst23 (forgedProof23 0) 1).x 2)
    (by decide : (foldInstance forgedInst23 (forgedProof23 0) 3).y =
      eval (foldInstance forgedInst23 (forgedProof23 0) 3).x 2)
  have hu_eq : forgedProof23 0 * (eval forgedInst23.x 2)⁻¹ = negOne23 := by decide
  have ⟨hord_gt, hord_dvd⟩ :=
    one_lt_orderOf_and_dvd_of_pow_eq_one hsound.right.left hsound.right.right
  obtain ⟨j, huj_ne, huj_fork⟩ := exists_lowOrder_of_fork 2 forgedInst23 ![1, 5] forgedProof23
    hver hne
  refine ⟨hu_eq, hsound.right.left, hsound.right.right, hord_gt, hord_dvd, j, huj_ne, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    exact huj_fork 3 (by decide) (by decide)
  · have hj1 : j = 1 := by
      have hval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      exact Fin.ext (by have := j.isLt; omega)
    subst hj1
    exact False.elim (huj_ne (by decide))

/-- Negative boundary witness: when `y ≠ eval g23 2` and the midpoint is honest (`eval g23 1`),
no challenge `r` makes the folded claim true, and challenges `1, 2, 3` fail `verifyBool`. -/
theorem honest_mid_blocks_forged_output :
    verifyBool 1 ⟨g23, h23⟩ ![1] ![eval g23 1] = false ∧
      verifyBool 1 ⟨g23, h23⟩ ![2] ![eval g23 1] = false ∧
      verifyBool 1 ⟨g23, h23⟩ ![3] ![eval g23 1] = false ∧
      ∀ r : ℕ, (foldInstance ⟨g23, h23⟩ (eval g23 1) r).y ≠
        eval (foldInstance ⟨g23, h23⟩ (eval g23 1) r).x 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact halving_sound_honest_mid ⟨g23, h23⟩ 1 (by decide) rfl

/-- Coprime challenge-gap boundary in `(ZMod 23)ˣ` (`card = 22`): because `Nat.Coprime 3 22`,
no single-step halving fork with challenges `1 < 4` can succeed on any false claim. -/
theorem no_fork_zmod23_gap_three (inst : VdfInstance (ZMod 23)ˣ) (t : ℕ)
    (hy_ne : inst.y ≠ eval inst.x (2 * t)) (μ : (ZMod 23)ˣ)
    (h₁ : (foldInstance inst μ 1).y = eval (foldInstance inst μ 1).x t)
    (h₄ : (foldInstance inst μ 4).y = eval (foldInstance inst μ 4).x t) :
    False := by
  have hsound := halving_soundness inst t hy_ne (by decide : 1 < 4) h₁ h₄
  have hcard : Fintype.card (ZMod 23)ˣ = 22 := by
    decide
  have hcop : Nat.Coprime (4 - 1) (Fintype.card (ZMod 23)ˣ) := by
    rw [hcard]
    decide
  exact hsound.right.left (eq_one_of_pow_eq_one_of_coprime hcop hsound.right.right)

end

end CslibFrontierTests.Crypto.PietrzakVDF
