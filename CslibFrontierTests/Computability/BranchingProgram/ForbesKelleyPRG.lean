/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG
import Mathlib.Tactic.NormNum

/-!
# Tests for Forbes–Kelley (2018) arbitrary-order ROBP PRGs

Strict-`module` client checks covering `ReadOnceProgram.evalPerm`, `fourierLevelL1`,
`fourierLevelL1_evalPerm_bitVal_le_one`, `fourierLevelL1_evalPerm_signVal_le_two`,
`isSmallBias_fools_widthTwo_evalPerm`, `fkStep`, `fkCompose`, `fkDist_fools_evalPerm`,
`fkSeedLen_le`, `fkGen_fools_evalPerm`, and `exists_forbesKelleyPRG_logBound`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.ForbesKelleyPRG

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Probability

/-- An order-sensitive width-2, length-3 ROBP: sets state to the input bit at step `0`, flips
state on `true` at step `1`, and accepts iff final state is `1` and step `2` reads `true`. -/
def orderSensitiveProg : ReadOnceProgram 3 (Fin 2) Bool where
  start := 0
  step i s b :=
    match i.val with
    | 0 => if b then 1 else 0
    | 1 => if b then 1 - s else s
    | _ => if s = 1 && b then 1 else 0
  accept s := s == 1

/-- Swapping coordinates `0` and `2` changes the output of `orderSensitiveProg` on `(true, true,
false)`, witnessing order-sensitivity of `ReadOnceProgram.evalPerm`. -/
theorem evalPerm_orderSensitive :
    orderSensitiveProg.eval (fun i => i.val < 2) = false ∧
      orderSensitiveProg.evalPerm (Equiv.swap (0 : Fin 3) 2) (fun i => i.val < 2) = true := by
  decide

/-- Concrete check of `fkStep` and 1-round `fkCompose`. -/
theorem fkStep_and_fkCompose_check :
    fkStep (fun i : Fin 2 => decide (i = 0)) (fun i : Fin 2 => decide (i = 1)) (fun _ => true) =
        (fun _ => true) ∧
      fkCompose 1 (fun (_ : Fin 1) (i : Fin 2) => decide (i = 0))
        (fun (_ : Fin 1) (i : Fin 2) => decide (i = 1)) (fun _ => true) = (fun _ => true) := by
  decide

/-- Level-1 and level-2 Fourier `ℓ₁` bounds and small-bias fooling for `orderSensitiveProg` under
a non-identity coordinate permutation. -/
theorem widthTwo_fourier_and_smallBias_check :
    fourierLevelL1 (fun x => bitVal ℝ (orderSensitiveProg.evalPerm (Equiv.swap 0 2) x)) 1 ≤ 1 ∧
      fourierLevelL1 (fun x => signVal (orderSensitiveProg.evalPerm (Equiv.swap 0 2) x)) 2 ≤ 2 ∧
      Fools (PMF.uniformOfFintype (BitString 3)) ((3 : ℝ) * 0)
        (fun x => bitVal ℝ (orderSensitiveProg.evalPerm (Equiv.swap 0 2) x)) :=
  ⟨fourierLevelL1_evalPerm_bitVal_le_one (by simp) orderSensitiveProg (Equiv.swap 0 2)
      (by decide),
    fourierLevelL1_evalPerm_signVal_le_two (by simp) orderSensitiveProg (Equiv.swap 0 2)
      (by decide),
    isSmallBias_fools_widthTwo_evalPerm le_rfl isSmallBias_uniformOfFintype (by simp)
      orderSensitiveProg (Equiv.swap 0 2)⟩

/-- Distribution-level Forbes–Kelley fooling applied to `orderSensitiveProg` under `Equiv.swap 0 2`
with `t = 3` rounds and `k = 2`. -/
theorem fkDist_fools_check :
    Fools
      (fkDist 3 (fun _ => PMF.uniformOfFintype (BitString 3))
        (fun _ => PMF.uniformOfFintype (BitString 3)) (PMF.uniformOfFintype (BitString 3)))
      ((3 : ℕ) * ((2 : ℕ) * ((3 : ℕ) + 1 : ℝ) ^ 2 * 0 +
          (3 : ℕ) * Real.sqrt ((2 : ℕ) * ((2 : ℝ)⁻¹ ^ 2 +
            (2 : ℕ) * ((3 : ℕ) + 1 : ℝ) ^ (2 * 2) * 0))) + (2 : ℝ)⁻¹ ^ 2)
      (fun x => bitVal ℝ (orderSensitiveProg.evalPerm (Equiv.swap 0 2) x)) :=
  fkDist_fools_evalPerm (w := 2) (k := 2) (t := 3) (by decide) (by decide) _ _ _ le_rfl
    (fun _ => isKWiseIndependent_uniformOfFintype 2)
    (fun _ => isSmallBias_uniformOfFintype)
    (isKWiseIndependent_uniformOfFintype 2) (by simp) orderSensitiveProg (Equiv.swap 0 2)

/-- Algebraic `fkGen` fooling and seed-length bound on `orderSensitiveProg`. -/
theorem fkGen_and_seedLen_check {FK FX : Type*} [Field FK] [Field FX]
    (bitsK : FK ≃+ BitString (fkFieldDeg 3))
    (bitsX : FX ≃+ BitString (fkBiasDeg 3 2 4)) :
    fkSeedLen 3 2 4 ≤ 128 * Nat.clog 2 (3 + 2 + 4 + 4) * (Nat.clog 2 (3 + 2) + 1) ^ 2 ∧
      Fools ((PMF.uniformOfFintype _).map (fkGen 3 2 4 bitsK bitsX)) (1 / (max 1 4 : ℝ))
        (fun x => bitVal ℝ (orderSensitiveProg.evalPerm (Equiv.swap 0 2) x)) :=
  ⟨fkSeedLen_le 3 2 4,
    fkGen_fools_evalPerm 3 2 4 bitsK bitsX (by simp) orderSensitiveProg (Equiv.swap 0 2)⟩

/-- Existential Forbes–Kelley and width-2 PRG corollaries at concrete parameters. -/
theorem exists_prg_corollaries_check :
    (∃ (s : ℕ) (g : BitString s → BitString 3),
      s ≤ 128 * Nat.clog 2 (3 + 2 + (Nat.ceil (1 / (1 / 4 : ℝ)) + 1) + 4) *
        (Nat.clog 2 (3 + 2) + 1) ^ 2 ∧
      ∀ {State : Type} [Fintype State], Fintype.card State ≤ 2 →
        ∀ (P : ReadOnceProgram 3 State Bool) (π : Equiv.Perm (Fin 3)),
          Fools ((PMF.uniformOfFintype (BitString s)).map g) (1 / 4 : ℝ)
            (fun x => bitVal ℝ (P.evalPerm π x))) ∧
    (∃ (s : ℕ) (g : BitString s → BitString 3),
      s ≤ 2 * (Nat.clog 2 (max 2 (3 * 3 * (Nat.ceil (1 / (1 / 4 : ℝ)) + 1)))) ∧
      ∀ {State : Type} [Fintype State], Fintype.card State ≤ 2 →
        ∀ (P : ReadOnceProgram 3 State Bool) (π : Equiv.Perm (Fin 3)),
          Fools ((PMF.uniformOfFintype (BitString s)).map g) (1 / 4 : ℝ)
            (fun x => bitVal ℝ (P.evalPerm π x))) :=
  ⟨exists_forbesKelleyPRG_logBound 3 2 (by norm_num),
    exists_widthTwoPRG_fools_evalPerm 3 (by norm_num)⟩

end CslibFrontierTests.Computability.BranchingProgram.ForbesKelleyPRG
