/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.BoundedSearch
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Primality
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.ResidueAccess
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.ResidueSign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Foundations.NumberTheory.DyadicResidues

/-!
# Concrete boundary tests for primality, first-event search, dyadic residues, and residue signs
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ResidueAccess

open Cslib Cslib.Complexity Turing.MultiTapeTM

example : primeTest 0 = false ∧ primeTest 1 = false ∧ primeTest 2 = true ∧
    primeTest 9 = false ∧ primeTest 17 = true := by decide

private def minusOneAccess : IntegerResidueAccess (fun _ : List Bool => (-1 : ℤ)) where
  magnitudeExponent := fun _ => 0
  admissible := fun _ p => 0 < p
  modulus_pos := fun _ _ hp => hp
  residue := fun (_, p) => ((-1 : ℤ) % p).toNat
  magnitude_le := fun _ => by decide
  residue_eq := fun _ _ _ => rfl

example : minusOneAccess.residue ([], 5) = 4 ∧ minusOneAccess.residue ([], 1) = 0 := by decide

-- `firstEventTest` selects the first matching event and rejects empty windows or later matches.
example : firstEventTest (fun p : Unit × ℕ => decide (p.2 = 2 ∨ p.2 = 5))
    (fun p => decide (p.2 < 3)) (fun _ => 6) () = true := by
  rw [firstEventTest_eq_true_iff]
  refine ⟨2, by decide, by decide, by decide, ?_⟩
  intro j hj
  simp only [decide_eq_false_iff_not]
  omega

example : firstEventTest (fun p : Unit × ℕ => decide (p.2 = 2 ∨ p.2 = 5))
    (fun p => decide (3 < p.2)) (fun _ => 6) () ≠ true := by
  intro h
  obtain ⟨i, _, hevent, htest, hprev⟩ := (firstEventTest_eq_true_iff _ _ _ _).mp h
  simp only [decide_eq_true_eq] at hevent htest
  have htwo := hprev 2 (by omega)
  contradiction

example : firstEventTest (fun _ : Unit × ℕ => true) (fun _ => true)
    (fun _ => 0) () ≠ true := by
  intro h
  obtain ⟨i, hi, _⟩ := (firstEventTest_eq_true_iff _ _ _ _).mp h
  omega

example : dyadicResidueNumerator {5, 7} 8 (fun _ => 3) = 6 := by decide

-- Implicit residue access for exponentially large `2^(2^n)` and explicit signed integers.
private def hugeAccess : IntegerResidueAccess (fun n : ℕ => (2 : ℤ) ^ (2 ^ n)) where
  magnitudeExponent := fun n => 2 ^ n
  admissible := fun _ p => 0 < p
  modulus_pos := fun _ _ hp => hp
  residue := fun (n, p) => powMod p 2 (2 ^ n)
  magnitude_le := fun n => by simp
  residue_eq := fun n p hp => by
    change powMod p 2 (2 ^ n) = (((2 : ℤ) ^ (2 ^ n) % (p : ℤ)).toNat)
    rw [powMod_of_ne_zero (by omega : p ≠ 0)]
    have hx : (2 : ℤ) ^ (2 ^ n) = ((2 ^ (2 ^ n) : ℕ) : ℤ) := by norm_cast
    rw [hx, ← Int.natCast_emod, Int.toNat_natCast]

private def explicitAccess : IntegerResidueAccess (fun z : ℤ => z) where
  magnitudeExponent := fun z => z.natAbs.size
  admissible := fun _ p => 0 < p
  modulus_pos := fun _ _ hp => hp
  residue := fun (z, p) => (z % (p : ℤ)).toNat
  magnitude_le := fun z => (Nat.lt_size_self z.natAbs).le
  residue_eq := fun _ _ _ => rfl

example : hugeAccess.residue (3, 17) = 1 ∧ hugeAccess.magnitudeExponent 10 = 1024 ∧
    explicitAccess.residue (-13, 5) = 2 ∧ explicitAccess.residue (0, 5) = 0 := by decide

example : explicitAccess.primeWindowSign Int.natAbs (-13) = -1 ∧
    explicitAccess.primeWindowSign Int.natAbs 0 = 0 ∧
    explicitAccess.primeWindowSign Int.natAbs 19 = 1 := by
  have h (z : ℤ) : explicitAccess.primeWindowSign Int.natAbs z = z.sign :=
    IntegerResidueAccess.primeWindowSign_eq_sign _ _ _ fun p hp =>
      (Cslib.PrimeWindowSign.prime _ _ ⟨p, hp⟩).pos
  rw [h, h, h]
  decide

end CslibFrontierTests.ResidueAccess
