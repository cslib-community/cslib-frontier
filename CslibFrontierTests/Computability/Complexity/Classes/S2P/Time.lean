/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.S2P.Time
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `S2P.Time`

Concrete client and non-vacuity checks for `S2TIME`, `O2TIME`, `S2E`, `O2E`, their
polynomial-time unions (`S₂P`, `O₂P`), `O₂E = S₂E`, `encCertTriple`, and the quadratic circuit
upper bound `O₂TIME(t) ⊆ SIZE(O((t(n) + n + 1) ^ 2))`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.S2P.Time

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Concrete language `A = {x | x.getD 0 false = true}` (with member `[true]` and non-member
`[false]`) exercises `mem_O2P_iff_exists_mem_O2TIME`, `mem_S2P_iff_exists_mem_S2TIME`,
`O2TIME_subset_S2TIME`, `S2TIME_subset_SigmaTwoTIME`, complement closure, `O2E_eq_S2E`,
and `O2TIME_subset_SIZE_sq`. -/
example :
    let A : Set (List Bool) := {x | x.getD 0 false = true}
    [true] ∈ A ∧ [false] ∉ A ∧
    (∃ k, A ∈ O2TIME encBits (· ^ k) ∧ Aᶜ ∈ O2TIME encBits (· ^ k) ∧
      A ∈ S2TIME encBits (· ^ k) ∧ Aᶜ ∈ S2TIME encBits (· ^ k) ∧
      A ∈ SigmaTwoTIME encBits (· ^ k) ∧ A ∈ S2P encBits ∧
      ∃ C, (A : Language Bool) ∈ SIZE (fun n => C * (n ^ k + n + 1) ^ 2)) ∧
    A ∈ O2E encBits ∧ A ∈ S2E encBits ∧
    (encCertTriple encBits ([true], ([false], [true]))).length = 7 := by
  intro A
  have hP : A ∈ P encBits := ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  obtain ⟨k, hOk⟩ := mem_O2P_iff_exists_mem_O2TIME.mp (P_subset_O2P hP)
  have hSk : A ∈ S2TIME encBits (· ^ k) := O2TIME_subset_S2TIME hOk
  have hpow_exp (n : ℕ) : n ^ k ≤ 2 ^ (k * n) := by
    calc n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = 2 ^ (k * n) := by rw [← pow_mul, Nat.mul_comm]
  have hO2E : A ∈ O2E encBits :=
    Set.mem_iUnion.mpr ⟨k, O2TIME_mono hpow_exp hOk⟩
  refine ⟨rfl, by decide, ⟨k, hOk, compl_mem_O2TIME_iff.mpr hOk, hSk,
    compl_mem_S2TIME_iff.mpr hSk, S2TIME_subset_SigmaTwoTIME hSk,
    mem_S2P_iff_exists_mem_S2TIME.mpr ⟨k, hSk⟩, O2TIME_subset_SIZE_sq hOk⟩,
    hO2E, O2E_eq_S2E ▸ hO2E, by decide⟩

end CslibFrontierTests.Computability.Complexity.Classes.S2P.Time
