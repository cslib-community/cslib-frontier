/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
public import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Polynomial Nisan–Wigderson designs via Bertrand's postulate

For every block size `m` and family size `n`, `Cslib.Circuits.Arithmetic.nwDesign m n` constructs
`n` embeddings `Fin m ↪ DesignUniverse m` whose images form a `(m, ⌊log₂ n⌋)`-design
(`isDesign_nwDesign`) inside a universe of at most `2 * m * (m + 1)` points
(`card_designUniverse_le`).

Let `p = designPrime m` be the least prime strictly above `m`. By Bertrand's postulate,
`p ≤ 2 * (m + 1)` (`designPrime_le`). Since `p ≥ 2`, `n < 2 ^ (⌊log₂ n⌋ + 1) ≤ p ^ (⌊log₂ n⌋ + 1)`,
so each index `i < n` has a distinct vector of `⌊log₂ n⌋ + 1` base-`p` digits, interpreted as the
coefficients of a polynomial over `ZMod p` of degree at most `⌊log₂ n⌋`. Restricting its graph to
the first `m` elements instantiates the Reed–Solomon design `Cslib.rsDesign`
[NisanWigderson1994]. Both `designPrime` and `nwDesign` are `noncomputable` mathematical
constructions; computational complexity of enumerating the design is not modeled here.

## Main definitions

* `Cslib.Circuits.Arithmetic.designPrime`: the least prime strictly greater than `m`.
* `Cslib.Circuits.Arithmetic.DesignUniverse`: the seed universe `Fin m × ZMod (designPrime m)`.
* `Cslib.Circuits.Arithmetic.nwDesign`: `n` blocks of size `m` in `DesignUniverse m`.

## Main results

* `Cslib.Circuits.Arithmetic.designPrime_le`: `designPrime m ≤ 2 * (m + 1)`.
* `Cslib.Circuits.Arithmetic.card_designUniverse_le`:
  `Fintype.card (DesignUniverse m) ≤ 2 * m * (m + 1)`.
* `Cslib.Circuits.Arithmetic.isDesign_nwDesign`: the `n` blocks have size `m` and pairwise
  intersections of size at most `⌊log₂ n⌋`.

## References

* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset

private theorem exists_prime_gt (m : ℕ) : ∃ p, p.Prime ∧ m < p :=
  let ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (m + 1)
  ⟨p, hp, hle⟩

/-- The least prime strictly greater than `m`. -/
noncomputable def designPrime (m : ℕ) : ℕ :=
  Nat.find (exists_prime_gt m)

/-- `designPrime m` is prime. -/
theorem designPrime_prime (m : ℕ) : (designPrime m).Prime :=
  (Nat.find_spec (exists_prime_gt m)).1

/-- `designPrime m` is strictly greater than `m`. -/
theorem lt_designPrime (m : ℕ) : m < designPrime m :=
  (Nat.find_spec (exists_prime_gt m)).2

private theorem designPrime_le_of_prime {m p : ℕ} (hp : p.Prime) (hmp : m < p) :
    designPrime m ≤ p :=
  Nat.find_min' (exists_prime_gt m) ⟨hp, hmp⟩

instance (m : ℕ) : Fact (designPrime m).Prime :=
  ⟨designPrime_prime m⟩

instance (m : ℕ) : NeZero (designPrime m) :=
  ⟨(designPrime_prime m).ne_zero⟩

/-- By Bertrand's postulate, the least prime above `m` is at most `2 * (m + 1)`. -/
theorem designPrime_le (m : ℕ) : designPrime m ≤ 2 * (m + 1) := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m + 1) (by omega)
  exact (designPrime_le_of_prime hp (by omega)).trans hle

/-- The seed universe `Fin m × ZMod (designPrime m)` of `nwDesign m n`. -/
abbrev DesignUniverse (m : ℕ) : Type :=
  Fin m × ZMod (designPrime m)

/-- The seed universe has at most `2 * m * (m + 1)` elements. -/
theorem card_designUniverse_le (m : ℕ) :
    Fintype.card (DesignUniverse m) ≤ 2 * m * (m + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  calc m * designPrime m ≤ m * (2 * (m + 1)) := Nat.mul_le_mul_left m (designPrime_le m)
    _ = 2 * m * (m + 1) := by ring

private theorem lt_designPrime_pow (m n : ℕ) : n < designPrime m ^ (Nat.log 2 n + 1) :=
  (Nat.lt_pow_succ_log_self one_lt_two n).trans_le
    (Nat.pow_le_pow_left (designPrime_prime m).two_le _)

private noncomputable def designCoeff (m n : ℕ) (i : Fin n) :
    Fin (Nat.log 2 n + 1) → ZMod (designPrime m) :=
  fun k => ((finFunctionFinEquiv.symm (Fin.castLE (lt_designPrime_pow m n).le i) k : ℕ) :
    ZMod (designPrime m))

private theorem designCoeff_injective (m n : ℕ) : Function.Injective (designCoeff m n) := by
  intro i j h
  apply Fin.castLE_injective (lt_designPrime_pow m n).le
  apply finFunctionFinEquiv.symm.injective
  funext k
  apply Fin.ext
  have hk := congrArg ZMod.val (congrFun h k)
  simp only [designCoeff] at hk
  rwa [ZMod.val_natCast_of_lt (Fin.isLt _), ZMod.val_natCast_of_lt (Fin.isLt _)] at hk

/-- **Nisan–Wigderson polynomial design** [NisanWigderson1994]: block `i < n` embeds
`Fin m` into `DesignUniverse m` as the graph of the polynomial over `ZMod (designPrime m)` of
degree at most `⌊log₂ n⌋` whose coefficients are the base-`designPrime m` digits of `i`. -/
noncomputable def nwDesign (m n : ℕ) (i : Fin n) : Fin m ↪ DesignUniverse m where
  toFun x := (x, ∑ k, designCoeff m n i k * ((x : ℕ) : ZMod (designPrime m)) ^ (k : ℕ))
  inj' _ _ h := (Prod.ext_iff.1 h).1

/-- **The blocks of `nwDesign m n` form a `(m, ⌊log₂ n⌋)`-design**: each block has `m` points and
any two distinct blocks share at most `⌊log₂ n⌋` points. -/
theorem isDesign_nwDesign (m n : ℕ) :
    IsDesign (fun i => univ.map (nwDesign m n i)) m (Nat.log 2 n) := by
  have hrs := isDesign_rsDesign (k := Nat.log 2 n + 1) (lt_designPrime m).le
  refine ⟨fun i => hrs.1 (designCoeff m n i), fun i j hij => ?_⟩
  exact hrs.2 (designCoeff m n i) (designCoeff m n j) ((designCoeff_injective m n).ne hij)

end Cslib.Circuits.Arithmetic
