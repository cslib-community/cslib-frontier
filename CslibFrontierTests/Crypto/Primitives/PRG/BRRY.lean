/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.BRRY
import Mathlib.Tactic.NormNum

/-!
# Tests for regular / permutation ROBPs and the BRRY / KNP PRG

Concrete non-vacuous regular (non-permutation) and permutation ROBP witnesses (`w = 2, 5`),
numerical checks of `Regular.totalWeight_le_half_sq`, read-once `S_5` permutation `MonoidProgram`
compilation (the read-once specialization of width-5 permutation programs), computable
`brryGenerator` spec checks, and expanding-regime `brryGenerator` security & seed-length witnesses.
-/

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.Crypto.PRG.BRRY
open scoped NNReal

/-! ### Concrete regular (non-permutation) ROBP attaining `totalWeight = w² / 2` -/

private example :
    ∃ P : ReadOnceProgram 1 (Fin 2) Bool,
      P.IsRegular ∧ ¬ P.IsPermutation ∧ Regular.totalWeight P = (2 : ℝ) ^ 2 / 2 := by
  let P : ReadOnceProgram 1 (Fin 2) Bool :=
    ⟨0, fun _ _ b => if b then 1 else 0, fun s => s == 1⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro t v
    fin_cases t; fin_cases v <;> decide
  · intro h
    have hinj := (h 0 false).1
    have : (0 : Fin 2) = 1 := hinj rfl
    exact absurd this (by decide)
  · rw [Regular.totalWeight_eq]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, P, Regular.valAt]
    norm_num

/-! ### Concrete permutation ROBP (`w = 2`, length `4` parity) -/

private example :
    let P : ReadOnceProgram 4 (Fin 2) Bool :=
      ReadOnceProgram.ofPerm 0
        (fun _ b => if b then Equiv.swap 0 1 else Equiv.refl _)
        (fun s => s == 1)
    P.IsPermutation ∧ P.IsRegular ∧ Regular.totalWeight P ≤ (2 : ℝ) ^ 2 / 2 ∧
      IsPermReadOnceTest 2 (fun x : BitString 4 => PMF.pure (P.eval x)) := by
  intro P
  have hperm : P.IsPermutation := ReadOnceProgram.isPermutation_ofPerm _ _ _
  exact ⟨hperm, hperm.isRegular, Regular.totalWeight_le_half_sq hperm.isRegular, ⟨P, hperm, rfl⟩⟩

/-! ### Concrete read-once `S_5` (`Equiv.Perm (Fin 5)`) `MonoidProgram` bridge -/

private example :
    let s5Cycle : Equiv.Perm (Fin 5) :=
      Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
    let M : MonoidProgram (Fin 4) Bool (Equiv.Perm (Fin 5)) :=
      FreeMonoid.ofList <| List.ofFn fun i : Fin 4 => Instruction.cond i.rev s5Cycle 1
    let accept : Fin 5 → Bool := fun s => s == 0
    (∃ P : ReadOnceProgram 4 (Fin 5) Bool,
        P.IsPermutation ∧ P.accept = accept ∧
          (∀ x : BitString 4, P.finalState x = M.eval x 0) ∧
          (∀ x : BitString 4, P.eval x = accept (M.eval x 0))) ∧
      IsPermReadOnceTest 5 (fun x : BitString 4 => PMF.pure (accept (M.eval x 0))) := by
  intro s5Cycle M accept
  obtain ⟨P, hperm, hacc, hfin⟩ :=
    ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram M
      (by simp [M]) (fun i => by fin_cases i <;> rfl) 0 accept
  have heval : ∀ x : BitString 4, P.eval x = accept (M.eval x 0) := fun x => by
    change P.accept (P.finalState x) = accept (M.eval x 0)
    rw [hacc, hfin]
  refine ⟨⟨P, hperm, hacc, hfin, heval⟩, P, hperm, ?_⟩
  funext x
  rw [heval]

/-! ### Computable `brryGenerator` transparency & expanding-regime witness -/

private example (z : BitString (seedLen 0 0)) :
    brryGenerator 0 0 z ⟨0, Nat.zero_lt_one⟩ = z ⟨0, Nat.zero_lt_one⟩ := by
  rw [brryGenerator_zero]

private example (j p : ℕ) (x : BitString (seedLen p j))
    (e : BitString (2 * stepHalfBits (seedLen p j) p)) :
    brryGenerator (j + 1) p (Fin.append x e) =
      fun i =>
        Fin.append (brryGenerator j p x)
          (brryGenerator j p (x + cayleyStepMap (seedLen p j) p e))
          (i.cast (by rw [pow_succ, mul_two])) :=
  brryGenerator_succ j p x e

private example :
    (brryGenerator 11 (brryParam 11 5 2)).IsExpanding ∧
      (brryGenerator 11 (brryParam 11 5 2)).Secure (IsRegularReadOnceTest 5) ((2 ^ 2)⁻¹) ∧
      (brryGenerator 11 (brryParam 11 5 2)).Secure (IsPermReadOnceTest 5) ((2 ^ 2)⁻¹) := by
  refine ⟨?_, secure_brryGenerator_regular_of_brryParam 11 5 2,
    secure_brryGenerator_permutation_of_brryParam 11 5 2⟩
  rw [Generator.IsExpanding, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin]
  refine Nat.pow_lt_pow_right one_lt_two ?_
  have hle := seedLen_brryParam_le 11 5 2
  have hlt : 1 + 11 * (8 * 2 + 24 * Nat.clog 2 6 + 14 * Nat.clog 2 13 + 10) < 2 ^ 11 := by
    have h6 : Nat.clog 2 6 = 3 := by decide
    have h13 : Nat.clog 2 13 = 4 := by decide
    omega
  exact hle.trans_lt hlt

/-! ### Concrete `brryGenerator` security & seed-length instantiations -/

private example :
    (brryGenerator 4 (brryParam 4 5 2)).Secure (IsRegularReadOnceTest 5) ((2 ^ 2)⁻¹) :=
  secure_brryGenerator_regular_of_brryParam 4 5 2

private example :
    (brryGenerator 4 (brryParam 4 5 2)).Secure (IsPermReadOnceTest 5) ((2 ^ 2)⁻¹) :=
  secure_brryGenerator_permutation_of_brryParam 4 5 2

private example :
    seedLen (brryParam 4 5 2) 4 ≤
      1 + 4 * (8 * 2 + 24 * Nat.clog 2 6 + 14 * Nat.clog 2 6 + 10) :=
  seedLen_brryParam_le 4 5 2
