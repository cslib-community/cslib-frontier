/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii`
-/

open Cslib.Complexity Turing.MultiTapeTM

/-- At `k = 0`, `Σ_0 TIME` and `Π_0 TIME` coincide with deterministic time `DTIME`. -/
example : SigmaKTIME 0 encBits id = DTIME encBits id ∧ PiKTIME 0 encBits id = DTIME encBits id :=
  ⟨SigmaKTIME_zero, PiKTIME_zero⟩

/-- `Σ_2 TIME` agrees identically with `SigmaTwoTIME`. -/
example : SigmaKTIME 2 encBits (fun n => n ^ 2) = SigmaTwoTIME encBits (fun n => n ^ 2) :=
  SigmaKTIME_two_eq_SigmaTwoTIME

/-- Non-vacuous concrete membership on an input-reading language:
`{[true]} ∈ Σ_1 TIME(id)` with both positive (`[true]`) and negative (`[false]`, `[]`) inputs. -/
example :
    ({w : List Bool | w = [true]} : Set (List Bool)) ∈ SigmaKTIME 1 encBits id ∧
      [true] ∈ ({w : List Bool | w = [true]} : Set (List Bool)) ∧
      [false] ∉ ({w : List Bool | w = [true]} : Set (List Bool)) ∧
      [] ∉ ({w : List Bool | w = [true]} : Set (List Bool)) := by
  refine ⟨(mem_SigmaKTIME_iff Nat.one_pos).mpr ?_, rfl, by decide, by decide⟩
  refine ⟨fun p => decide ([true] = p.1), 0, ?_, fun x L _ => ?_⟩
  · have h := ComputableInO.eqWords.comp
      ((ComputableInO.const (encIn := encProd encBits encBits) (encMid := encBits) [true]).prod
        (ComputableInO.fst encBits encBits))
    exact h.mono 16
      (fun _ => by simp only [encBits_apply, length_encProd, List.length_singleton]; omega)
      (fun _ => by simp only [encBits_apply, length_encProd, List.length_singleton]; omega)
  · simp only [Set.mem_ofPred_eq, List.replicate_one, alternation_true_cons, alternation_nil,
      decide_eq_true_eq]
    exact ⟨fun hx => ⟨List.replicate L false, List.length_replicate, hx.symm⟩,
      fun ⟨_, _, hx⟩ => hx.symm⟩

/-- Complement duality and `Σ_kᵖ` inclusion. -/
example {A : Set (List Bool)} (hA : A ∈ SigmaKTIME 3 encBits (· ^ 2)) :
    Aᶜ ∈ PiKTIME 3 encBits (· ^ 2) ∧ A ∈ SigmaP 3 encBits :=
  ⟨compl_mem_PiKTIME_iff.mpr hA, mem_SigmaP_of_mem_SigmaKTIME hA⟩

/-- Linear-time length division by a positive constant (`k = 4`). -/
example :
    ComputableInO (fun w : List Bool => w.length / 4) encBits encUnary
      (fun w => w.length) (fun w => w.length) :=
  lenDivConst_inO (by decide)

/-- Constant-alternation linear time embeds into native alternating linear time `ATIME(n)`. -/
example : SigmaKTIME 4 encBits id ⊆ ATIME encBits id :=
  SigmaKTIME_id_subset_ATIME

/-- Rational-exponent Nepomnjascii theorem at `T(n) = (n + 1)²`, `S(n) = ⌊√(n + 1)⌋`. -/
example :
    TISP encBits (fun n => (n + 1) ^ 2) (fun n => Nat.sqrt (n + 1)) ⊆
      SigmaKTIME 28 encBits id :=
  TISP_subset_SigmaKTIME_linear_of_rpow (C := 1) (k := 2) (r := 1) (q := 2)
    (by decide) (fun _ => by simp)
    (fun n => by simpa only [one_mul, pow_one, sq] using Nat.sqrt_le (n + 1))

/-- Sublinear-space Nepomnjascii theorem into `Σ_c TIME(n)` and native `ATIME(n)` at `k = 3`,
`ε = 1 / 4`. -/
example :
    (∃ c : ℕ,
      TISP encBits (fun n => (n + 1) ^ 3) (fun n => ⌊(n : ℝ) ^ (1 - (1 / 4 : ℝ))⌋₊) ⊆
        SigmaKTIME c encBits id) ∧
    TISP encBits (fun n => (n + 1) ^ 3) (fun n => ⌊(n : ℝ) ^ (1 - (1 / 4 : ℝ))⌋₊) ⊆
      ATIME encBits id :=
  ⟨TISP_subset_SigmaKTIME_linear_of_sublinear_space 3 (by norm_num),
    TISP_subset_ATIME_linear_of_sublinear_space 3 (by norm_num)⟩
