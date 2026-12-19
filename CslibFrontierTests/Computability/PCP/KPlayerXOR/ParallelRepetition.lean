/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.PCP.KPlayerXOR.ParallelRepetition

/-!
# Concrete Game Witnesses for `KPlayerXOR.ParallelRepetition`

Non-vacuity witnesses exercising the top-level parallel repetition theorems of
[Braverman and Minzer][BravermanMinzer2026] on five concrete games:

1. **GHZ 3-player XOR game (`p = 2, k = 3`)** ([BravermanMinzer2026, §1.1]): uniform over the
   four even-parity bit triples `(x₁, x₂, x₃) ∈ 𝔽₂³` with target `x₁ ∨ x₂ ∨ x₃`.
2. **CHSH 2-player XOR game (`p = 2, k = 2`)** via the canonical `TwoProverGame.chsh` bridge.
3. **Levi–Civita 3-player XOR game (`p = 2, k = 3`)** ([BravermanMinzer2026, Appendix A]):
   uniform over `π ∈ S₃` with target `1_{sgn(π) = -1}`, together with the explicit length-6
   `OrderedContradiction` from Appendix A exercising Lemma 2.3, Lemma 3.5, and Claim 4.1 directly.
4. **3-player `𝔽₃` XOR game (`p = 3, k = 3`)**: non-binary prime field witness.
5. **Degenerate `0`-player `𝔽₃` XOR game (`p = 3, k = 0`)**: empty-player boundary witness.
-/

public section

namespace CslibFrontierTests.Computability.PCP.KPlayerXOR.ParallelRepetition

open Cslib.PCP Cslib.PCP.GeneralizedXORGame
open Cslib.Probability.PMF (uniformOfFintype)
open Filter

/-! ### 1. The 3-player GHZ XOR game (`p = 2, k = 3`) -/

/-- The four even-parity question triples of the 3-player GHZ game. -/
private def ghzTriple : Fin 4 → (Fin 3 → Bool)
  | ⟨0, _⟩ => ![false, false, false]
  | ⟨1, _⟩ => ![false, true, true]
  | ⟨2, _⟩ => ![true, false, true]
  | ⟨3, _⟩ => ![true, true, false]

/-- The **3-player GHZ XOR game** over `𝔽₂` ([Braverman and Minzer, §1.1][BravermanMinzer2026]):
sample `(x₁, x₂, x₃)` uniformly among bit triples with `x₁ + x₂ + x₃ = 0`, and require
`f₁(x₁) + f₂(x₂) + f₃(x₃) = x₁ ∨ x₂ ∨ x₃ (mod 2)`. -/
noncomputable def ghzGame : KPlayerXORGame 2 3 (fun _ => Bool) where
  questions := (uniformOfFintype (Fin 4)).map ghzTriple
  target q := if q 0 || q 1 || q 2 then 1 else 0

/-- The classical value of the 3-player GHZ game is strictly less than `1`. -/
theorem ghzGame_value_lt_one : ghzGame.value < 1 := by
  rw [KPlayerXORGame.value_lt_one_iff]
  intro f
  by_contra hall
  push Not at hall
  have hmem (i : Fin 4) : ghzTriple i ∈ ghzGame.questions.support := by
    rw [ghzGame, PMF.support_map]
    exact ⟨i, by simp, rfl⟩
  have h0 := hall (ghzTriple 0) (hmem 0)
  have h1 := hall (ghzTriple 1) (hmem 1)
  have h2 := hall (ghzTriple 2) (hmem 2)
  have h3 := hall (ghzTriple 3) (hmem 3)
  simp only [Fin.sum_univ_three, ghzGame, ghzTriple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3
  have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
  have hsum : (f 0 false + f 1 false + f 2 false) + (f 0 false + f 1 true + f 2 true) +
      (f 0 true + f 1 false + f 2 true) + (f 0 true + f 1 true + f 2 false) = 0 := by
    calc (f 0 false + f 1 false + f 2 false) + (f 0 false + f 1 true + f 2 true) +
          (f 0 true + f 1 false + f 2 true) + (f 0 true + f 1 true + f 2 false)
        = (f 0 false + f 0 false) + (f 0 true + f 0 true) +
          (f 1 false + f 1 false) + (f 1 true + f 1 true) +
          (f 2 false + f 2 false) + (f 2 true + f 2 true) := by ring
      _ = 0 := by simp only [h2z]
  rw [h0, h1, h2, h3] at hsum
  revert hsum
  decide

/-- Exponential parallel repetition decay, base-`2` exponential decay, and asymptotic vanishing
for the 3-player GHZ game ([Braverman and Minzer, Theorem 1.3][BravermanMinzer2026]). -/
theorem ghzGame_parallel_repetition :
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, ghzGame.powValue n ≤ (1 - ε) ^ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ghzGame.powValue n ≤ (2 : ℝ) ^ (-c * (n : ℝ))) ∧
    Tendsto (fun n => ghzGame.powValue n) atTop (nhds 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨ghzGame.exists_powValue_le_pow_of_value_lt_one ghzGame_value_lt_one,
    ghzGame.exists_powValue_le_two_rpow_neg_of_value_lt_one ghzGame_value_lt_one,
    ghzGame.tendsto_powValue_zero_of_value_lt_one ghzGame_value_lt_one⟩

/-! ### 2. The canonical 2-player CHSH game via `TwoProverGame.chsh` -/

/-- Exponential parallel repetition decay for `TwoProverGame.chsh` via the binary `KPlayerXORGame`
bridge. -/
theorem chsh_parallel_repetition :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, (TwoProverGame.chsh.pow n).value ≤ (1 - ε) ^ n := by
  rw [TwoProverGame.chsh_eq_xorGame]
  exact KPlayerXORGame.exists_pow_value_le_pow_of_xorGame_value_lt_one _ _ (by
    rw [← TwoProverGame.chsh_eq_xorGame, TwoProverGame.value_chsh]
    norm_num)

/-! ### 3. The 3-player Levi–Civita game and Appendix A length-6 ordered contradiction -/

/-- The six permutations in `S₃` listed in the order of
[Braverman and Minzer, Appendix A][BravermanMinzer2026]: `123, 132, 231, 321, 312, 213`. -/
private def leviCivitaTuple : Fin 6 → (Fin 3 → Fin 3)
  | ⟨0, _⟩ => ![0, 1, 2]
  | ⟨1, _⟩ => ![0, 2, 1]
  | ⟨2, _⟩ => ![1, 2, 0]
  | ⟨3, _⟩ => ![2, 1, 0]
  | ⟨4, _⟩ => ![2, 0, 1]
  | ⟨5, _⟩ => ![1, 0, 2]

/-- The **3-player Levi–Civita (permutation-sign) XOR game** over `𝔽₂`
([Braverman and Minzer, Appendix A][BravermanMinzer2026]): sample `π ∈ S₃` uniformly, send `π(i)`
to player `i`, and accept iff `f₁(π(1)) + f₂(π(2)) + f₃(π(3)) = 1_{sgn(π) = -1} (mod 2)`. -/
noncomputable def leviCivitaGame : KPlayerXORGame 2 3 (fun _ => Fin 3) where
  questions := (uniformOfFintype (Fin 6)).map leviCivitaTuple
  target q :=
    if q = ![0, 2, 1] ∨ q = ![2, 1, 0] ∨ q = ![1, 0, 2] then 1 else 0

private theorem freeGroup_cancel_tf {α : Type*} (x : α) :
    FreeGroup.mk [(x, true)] * FreeGroup.mk [(x, false)] = 1 := by
  simpa [FreeGroup.of, FreeGroup.invRev] using mul_inv_cancel (FreeGroup.of x)

private theorem freeGroup_cancel_ft {α : Type*} (x : α) :
    FreeGroup.mk [(x, false)] * FreeGroup.mk [(x, true)] = 1 := by
  simpa [FreeGroup.of, FreeGroup.invRev] using inv_mul_cancel (FreeGroup.of x)

/-- Explicit length-6 ordered contradiction for `leviCivitaGame` matching the table in
[Braverman and Minzer, Appendix A][BravermanMinzer2026]. -/
noncomputable def leviCivitaOrderedContradiction :
    OrderedContradiction leviCivitaGame.toGeneralized 6 where
  challenge r := (leviCivitaTuple r, leviCivitaGame.target (leviCivitaTuple r))
  sign r := r.val % 2 == 0
  mem_support r := by
    rw [KPlayerXORGame.toGeneralized_dist, PMF.support_map]
    refine ⟨leviCivitaTuple r, ?_, rfl⟩
    rw [leviCivitaGame, PMF.support_map]
    exact ⟨r, by simp, rfl⟩
  target_ne_zero := by decide
  word_eq_one i := by
    fin_cases i
    · change FreeGroup.mk
        [((0 : Fin 3), true), (0, false), (1, true), (2, false), (2, true), (1, false)] = 1
      calc FreeGroup.mk
            [((0 : Fin 3), true), (0, false), (1, true), (2, false), (2, true), (1, false)]
          = (FreeGroup.mk [((0 : Fin 3), true)] * FreeGroup.mk [(0, false)]) *
              (FreeGroup.mk [(1, true)] *
                ((FreeGroup.mk [(2, false)] * FreeGroup.mk [(2, true)]) *
                  FreeGroup.mk [(1, false)])) := by
            simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
        _ = 1 := by
            rw [freeGroup_cancel_tf (0 : Fin 3), freeGroup_cancel_ft (2 : Fin 3),
              one_mul, one_mul, freeGroup_cancel_tf (1 : Fin 3)]
    · change FreeGroup.mk
        [((1 : Fin 3), true), (2, false), (2, true), (1, false), (0, true), (0, false)] = 1
      calc FreeGroup.mk
            [((1 : Fin 3), true), (2, false), (2, true), (1, false), (0, true), (0, false)]
          = (FreeGroup.mk [((1 : Fin 3), true)] *
              ((FreeGroup.mk [(2, false)] * FreeGroup.mk [(2, true)]) *
                FreeGroup.mk [(1, false)])) *
              (FreeGroup.mk [(0, true)] * FreeGroup.mk [(0, false)]) := by
            simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
        _ = 1 := by
            rw [freeGroup_cancel_ft (2 : Fin 3), one_mul,
              freeGroup_cancel_tf (1 : Fin 3), freeGroup_cancel_tf (0 : Fin 3), mul_one]
    · change FreeGroup.mk
        [((2 : Fin 3), true), (1, false), (0, true), (0, false), (1, true), (2, false)] = 1
      calc FreeGroup.mk
            [((2 : Fin 3), true), (1, false), (0, true), (0, false), (1, true), (2, false)]
          = FreeGroup.mk [((2 : Fin 3), true)] *
              ((FreeGroup.mk [(1, false)] *
                ((FreeGroup.mk [(0, true)] * FreeGroup.mk [(0, false)]) *
                  FreeGroup.mk [(1, true)])) *
                FreeGroup.mk [(2, false)]) := by
            simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
        _ = 1 := by
            rw [freeGroup_cancel_tf (0 : Fin 3), one_mul,
              freeGroup_cancel_ft (1 : Fin 3), one_mul, freeGroup_cancel_tf (2 : Fin 3)]

/-- The Appendix A ordered contradiction directly witnesses no commuting embedding (Lemma 2.3),
support-size tensor-bias decay (Lemma 3.5), and exponential parallel repetition decay (Claim 4.1)
for `leviCivitaGame`. -/
theorem leviCivitaGame_witness :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V],
      IsEmpty (CommutingEmbedding leviCivitaGame.toGeneralized V)) ∧
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, leviCivitaGame.powValue n ≤ (1 - ε) ^ n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hno := leviCivitaGame.toGeneralized.no_commutingEmbedding_iff_exists_orderedContradiction.mpr
    ⟨6, ⟨leviCivitaOrderedContradiction⟩⟩
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ :=
    leviCivitaGame.toGeneralized.exists_powValue_le_pow_of_orderedContradiction
      leviCivitaOrderedContradiction
  exact ⟨hno, ε, hε_pos, hε_le, fun n => by
    simpa only [leviCivitaGame.powValue_toGeneralized n] using hdecay n⟩

/-! ### 4. Odd-prime `𝔽₃` 3-player XOR game (`p = 3, k = 3`) -/

/-- A 3-player XOR game over the odd prime field `𝔽₃` with uniform binary questions and target
`x₁ ∧ x₂ ∧ x₃`. -/
noncomputable def mod3XorGame : KPlayerXORGame 3 3 (fun _ => Bool) where
  questions := uniformOfFintype (Fin 3 → Bool)
  target q := if q 0 && q 1 && q 2 then 1 else 0

/-- `mod3XorGame` has classical value strictly less than `1`, hence decays exponentially under
parallel repetition. -/
theorem mod3XorGame_parallel_repetition :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, mod3XorGame.powValue n ≤ (1 - ε) ^ n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine mod3XorGame.exists_powValue_le_pow_of_value_lt_one ?_
  rw [KPlayerXORGame.value_lt_one_iff]
  intro f
  by_contra hall
  push Not at hall
  have h00 := hall ![false, false, true] (by simp [mod3XorGame])
  have h01 := hall ![false, true, true] (by simp [mod3XorGame])
  have h10 := hall ![true, false, true] (by simp [mod3XorGame])
  have h11 := hall ![true, true, true] (by simp [mod3XorGame])
  simp only [Fin.sum_univ_three, mod3XorGame, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
  have hsum : (f 0 false + f 1 false + f 2 true) - (f 0 false + f 1 true + f 2 true) -
      (f 0 true + f 1 false + f 2 true) + (f 0 true + f 1 true + f 2 true) = 0 := by ring
  rw [h00, h01, h10, h11] at hsum
  simp only [sub_zero, zero_add, one_ne_zero] at hsum

/-! ### 5. Degenerate `0`-player boundary case (`p = 3, k = 0`) -/

/-- A `0`-player XOR game over `𝔽₃` with constant nonzero target `1`. -/
noncomputable def emptyPlayerMod3Game : KPlayerXORGame 3 0 (fun _ => Unit) where
  questions := PMF.pure (fun _ => ())
  target _ := 1

/-- Boundary witness at `k = 0`: `emptyPlayerMod3Game` satisfies `value < 1`, exact repetition
identity `powValue n = value ^ n`, and exponential parallel-repetition decay. -/
theorem emptyPlayerMod3Game_witness (n : ℕ) :
    emptyPlayerMod3Game.toGeneralized.powValue n = emptyPlayerMod3Game.toGeneralized.value ^ n ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : ℕ, emptyPlayerMod3Game.powValue m ≤ (1 - ε) ^ m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlt : emptyPlayerMod3Game.value < 1 := by
    rw [KPlayerXORGame.value_lt_one_iff]
    intro f
    refine ⟨fun _ => (), by simp [emptyPlayerMod3Game], ?_⟩
    simp [emptyPlayerMod3Game]
  exact ⟨emptyPlayerMod3Game.toGeneralized.powValue_eq_value_pow_of_isEmpty n,
    emptyPlayerMod3Game.exists_powValue_le_pow_of_value_lt_one hlt⟩

end CslibFrontierTests.Computability.PCP.KPlayerXOR.ParallelRepetition
