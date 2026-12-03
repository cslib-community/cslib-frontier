/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Kolmogorov.MKtP.Locality

/-!
# Tests: Gap-MKtP in a local Formula-XOR class

The class form of the Gap-MKtP `[OPS19]` bullet at `s₁ N = (size N) ²` with a logarithmic gap,
non-vacuity of its locality bound and of its no-instances, and the boundary conventions of
Formula-XOR devices: constant leaves count towards the size, and the empty parity is `false`.
-/

namespace CslibFrontierTests.GapMKtPLocality

open Cslib Cslib.Kolmogorov Cslib.Circuits.Boolean

/-- The square of the bit length. -/
private def s (N : ℕ) : ℕ := Nat.size N ^ 2

/-- The class form with the gap `size N`. -/
example : LocalXorFormulaClass (fun N => N) (fun N => s N + 6 * Nat.size N + 6) (fun _ => 1)
    (fun N => N * (s N + 6 * Nat.size N + 6) + 1) (GapMKtP.yesSet s)
    (GapMKtP.noSet fun N => s N + Nat.size N) :=
  localXorFormulaClass_gapMKtP fun _ => Nat.le_add_right _ _

/-- At `N = 2 ^ 20` each oracle gate reads fewer than `N` bits. -/
example : s (2 ^ 20) + 6 * Nat.size (2 ^ 20) + 6 < 2 ^ 20 := by
  rw [s, Nat.size_pow]
  norm_num

/-- The promise is not vacuous: at length `100` and threshold `10` there are no-instances. -/
example : ∃ x : List Bool, x.length = 100 ∧ x ∈ GapMKtP.noSet fun _ => 10 := by
  obtain ⟨x, hx, h⟩ := DescriptionMethod.universalTM.exists_length_eq_le_ecomplexity 100
  refine ⟨x, hx, GapMKtP.mem_noSet_iff.2 (lt_of_lt_of_le ?_ (h.trans (plain_le_levinKt x)))⟩
  exact_mod_cast (show 10 < 100 by omega)

/-- A constant leaf counts towards the size. -/
example : (⟨0, Fin.elim0, .gate (.base (.const true)) Fin.elim0⟩ : XorOracleFormula 0).numLeaves =
    1 := by
  simp [XorOracleFormula.numLeaves, OracleOp.arity]

/-- The parity of no input bits is `false`. -/
example (O : Language Bool) (x : BitString 3) :
    (⟨1, fun _ => ∅, .input 0⟩ : XorOracleFormula 3).eval O x = false := by
  simp [XorOracleFormula.eval]

end CslibFrontierTests.GapMKtPLocality
