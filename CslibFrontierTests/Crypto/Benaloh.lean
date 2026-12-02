/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Benaloh
import Mathlib.Tactic.IntervalCases

/-!
# Benaloh Encryption: Concrete Executable and Boundary Tests

Executable `decide` and algebraic boundary tests exercising `Cslib.Crypto.Computational.Benaloh`:

* **Prime `r = 3` (`p = 7, q = 5, n = 35, φ = 24, y = 2`):** exhaustive decryption check across all
  `m ∈ {0, 1, 2}` for concrete blinding units, `decBase = 11` powers `[1, 11, 16]`, homomorphic
  addition with wraparound `2 + 2 ≡ 1 (mod 3)`, scalar multiplication `2 * 2 ≡ 1 (mod 3)`,
  re-randomization, and `m ≥ r` wraparound (`m = 3, 4, 5`).
* **Prime `r = 5` (`p = 11, q = 7, n = 77, φ = 60, y = 2`):** exact decryption for all
  `m ∈ {0, 1, 2, 3, 4}`, `decBase = 15` powers `[1, 15, 71, 64, 36]`, homomorphic addition with
  wraparound `3 + 4 ≡ 2 (mod 5)`, and `m ≥ r` wraparound (`m = 7 ↦ 2`).
* **Composite `r = 15` (`p = 31, q = 17, n = 527, φ = 480`):** positive `BenalohParams` witness
  with `y = 3` (`decBase = 443`), homomorphic wraparound `9 + 11 ≡ 5 (mod 15)`, paired with the
  negative Fousse–Lafourcade–Alnuaimi sharpness witness `y = 2` where `2 ^ 32 = 35 ≠ 1` yet
  `2 ^ 160 = 1`, causing `decryptRaw` to collide `m = 0` and `m = 5` to `some 0`.
* **Negative parameter-violation witnesses:**
  - `y = 2 ^ 3 = 8` (a `3`-rd residue mod `35`): `encrypt 8 3 0 2 = encrypt 8 3 1 1` and
    `decryptRaw` collapses `m = 0, 1, 2` to `some 0`.
  - `gcd(r, q - 1) ≠ 1` (`p = 7, q = 13, r = 3, n = 91, φ / r = 24`): `c ^ 24 = 1` for every unit
    `c`, so `decryptRaw` collapses `m = 0, 1, 2` to `some 0`.
  - `gcd(r, (p - 1) / r) ≠ 1` (`p = 19, q = 5, r = 3, n = 95, φ / r = 24`): `decBase = 2 ^ 24 = 26`
    is nontrivial (`26 ≠ 1`), yet `26 = 6 ^ 3` IS a `3`-rd residue (`IsRthResidue 95 3 26`),
    breaking `⟨decBase⟩ ∩ R_3 = {1}`; choosing `y' = 26` collapses decryption to `some 0`, whereas
    `y = 2` still distinguishes `m ∈ {0, 1, 2}` under `decryptRaw`.
* **`r = 2` quadratic-residuosity boundary (`p = 5, q = 3, n = 15`):** `4 = 2 ^ 2` is a `2`-nd
  residue and square, `2` is neither, and `2 ^ (8 / 2) = 1` (so single-exponent `φ / 2` cannot
  distinguish quadratic residues modulo `15`).
-/

public section

namespace CslibFrontierTests.Crypto.Benaloh

open Cslib.Crypto.Computational.Benaloh

/-- Helper constructing a unit in `(ZMod n)ˣ` from a literal coprime residue. -/
@[expose] def mkUnit (n a : ℕ) (h : a.Coprime n := by decide) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime a h

/-! ### Prime `r = 3`: `p = 7, q = 5, n = 35` -/

/-- Valid Benaloh parameters with `p = 7, q = 5, r = 3, n = 35, y = 2`. -/
@[expose] def params35 : BenalohParams :=
  BenalohParams.ofPrime 7 5 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (mkUnit 35 2) (by decide)

/-- Executable checks for `n = 35, r = 3, y = 2`: `decBase = 11`, exact decryption for
`m = 0, 1, 2`, homomorphic addition with wraparound `2 + 2 ≡ 1 (mod 3)`, scalar multiplication
`2 * 2 ≡ 1 (mod 3)`, re-randomization, and `m ≥ 3` wraparound (`m = 3, 4, 5`). -/
theorem benaloh_35_r3_exec_and_homomorphic :
    params35.decBase = mkUnit 35 11 ∧
    params35.decBase ^ 2 = mkUnit 35 16 ∧
    params35.decBase ^ 3 = 1 ∧
    params35.decrypt (encrypt params35.y 3 0 (mkUnit 35 3)) = some 0 ∧
    params35.decrypt (encrypt params35.y 3 1 (mkUnit 35 4)) = some 1 ∧
    params35.decrypt (encrypt params35.y 3 2 (mkUnit 35 6)) = some 2 ∧
    params35.decrypt
      (encrypt params35.y 3 2 (mkUnit 35 3) * encrypt params35.y 3 2 (mkUnit 35 4)) = some 1 ∧
    params35.decrypt ((encrypt params35.y 3 2 (mkUnit 35 3)) ^ 2) = some 1 ∧
    params35.decrypt
      (encrypt (mkUnit 35 2) 3 1 (mkUnit 35 2) * (mkUnit 35 9) ^ 3) = some 1 ∧
    params35.decrypt (encrypt params35.y 3 3 (mkUnit 35 2)) = some 0 ∧
    params35.decrypt (encrypt params35.y 3 4 (mkUnit 35 2)) = some 1 ∧
    params35.decrypt (encrypt params35.y 3 5 (mkUnit 35 2)) = some 2 := by
  change
    (mkUnit 35 2) ^ 8 = mkUnit 35 11 ∧
    ((mkUnit 35 2) ^ 8) ^ 2 = mkUnit 35 16 ∧
    ((mkUnit 35 2) ^ 8) ^ 3 = 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 0 (mkUnit 35 3)) = some 0 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 1 (mkUnit 35 4)) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 2 (mkUnit 35 6)) = some 2 ∧
    decryptRaw (mkUnit 35 2) 3 8
      (encrypt (mkUnit 35 2) 3 2 (mkUnit 35 3) * encrypt (mkUnit 35 2) 3 2 (mkUnit 35 4)) =
        some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 ((encrypt (mkUnit 35 2) 3 2 (mkUnit 35 3)) ^ 2) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8
      (encrypt (mkUnit 35 2) 3 1 (mkUnit 35 2) * (mkUnit 35 9) ^ 3) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 3 (mkUnit 35 2)) = some 0 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 4 (mkUnit 35 2)) = some 1 ∧
    decryptRaw (mkUnit 35 2) 3 8 (encrypt (mkUnit 35 2) 3 5 (mkUnit 35 2)) = some 2
  decide

/-! ### Prime `r = 5`: `p = 11, q = 7, n = 77` -/

/-- Valid Benaloh parameters with `p = 11, q = 7, r = 5, n = 77, y = 2`. -/
@[expose] def params77 : BenalohParams :=
  BenalohParams.ofPrime 11 7 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (mkUnit 77 2) (by decide)

/-- Executable checks for `n = 77, r = 5, y = 2`: `decBase = 15`, exact decryption across all
`m ∈ {0, 1, 2, 3, 4}`, homomorphic addition with wraparound `3 + 4 ≡ 2 (mod 5)`, and `m = 7`
wraparound to `some 2`. -/
theorem benaloh_77_r5_exec_and_homomorphic :
    params77.decBase = mkUnit 77 15 ∧
    params77.decBase ^ 2 = mkUnit 77 71 ∧
    params77.decBase ^ 3 = mkUnit 77 64 ∧
    params77.decBase ^ 4 = mkUnit 77 36 ∧
    params77.decrypt (encrypt params77.y 5 0 (mkUnit 77 3)) = some 0 ∧
    params77.decrypt (encrypt params77.y 5 1 (mkUnit 77 3)) = some 1 ∧
    params77.decrypt (encrypt params77.y 5 2 (mkUnit 77 4)) = some 2 ∧
    params77.decrypt (encrypt params77.y 5 3 (mkUnit 77 5)) = some 3 ∧
    params77.decrypt (encrypt params77.y 5 4 (mkUnit 77 6)) = some 4 ∧
    params77.decrypt
      (encrypt params77.y 5 3 (mkUnit 77 4) * encrypt params77.y 5 4 (mkUnit 77 5)) = some 2 ∧
    params77.decrypt (encrypt params77.y 5 7 (mkUnit 77 3)) = some 2 := by
  change
    (mkUnit 77 2) ^ 12 = mkUnit 77 15 ∧
    ((mkUnit 77 2) ^ 12) ^ 2 = mkUnit 77 71 ∧
    ((mkUnit 77 2) ^ 12) ^ 3 = mkUnit 77 64 ∧
    ((mkUnit 77 2) ^ 12) ^ 4 = mkUnit 77 36 ∧
    decryptRaw (mkUnit 77 2) 5 12 (encrypt (mkUnit 77 2) 5 0 (mkUnit 77 3)) = some 0 ∧
    decryptRaw (mkUnit 77 2) 5 12 (encrypt (mkUnit 77 2) 5 1 (mkUnit 77 3)) = some 1 ∧
    decryptRaw (mkUnit 77 2) 5 12 (encrypt (mkUnit 77 2) 5 2 (mkUnit 77 4)) = some 2 ∧
    decryptRaw (mkUnit 77 2) 5 12 (encrypt (mkUnit 77 2) 5 3 (mkUnit 77 5)) = some 3 ∧
    decryptRaw (mkUnit 77 2) 5 12 (encrypt (mkUnit 77 2) 5 4 (mkUnit 77 6)) = some 4 ∧
    decryptRaw (mkUnit 77 2) 5 12
      (encrypt (mkUnit 77 2) 5 3 (mkUnit 77 4) * encrypt (mkUnit 77 2) 5 4 (mkUnit 77 5)) =
        some 2 ∧
    decryptRaw (mkUnit 77 2) 5 12 (encrypt (mkUnit 77 2) 5 7 (mkUnit 77 3)) = some 2
  decide

/-! ### Composite `r = 15`: `p = 31, q = 17, n = 527` (positive and sharpness witnesses) -/

/-- Valid composite-`r` Benaloh parameters with `p = 31, q = 17, r = 15, n = 527, y = 3`. -/
@[expose] def params527 : BenalohParams where
  p := 31
  q := 17
  r := 15
  prime_p := by decide
  prime_q := by decide
  p_ne_q := by decide
  two_lt_p := by decide
  two_lt_q := by decide
  two_le_r := by decide
  r_dvd_p_sub_one := by decide
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide
  y := mkUnit 527 3
  y_pow_ne_one f hf hfr := by
    have hle : f ≤ 15 := Nat.le_of_dvd (by decide) hfr
    interval_cases f
    all_goals first
      | exact absurd hf (by decide)
      | exact absurd hfr (by decide)
      | decide

/-- Composite `r = 15` (`n = 527`): `y = 3` decrypts `9`, `11`, and their wrapped homomorphic sum
`9 + 11 ≡ 5 (mod 15)`; by contrast, `y = 2` passes `2 ^ (480 / 15) = 35 ≠ 1` yet fails
`2 ^ (480 / 3) = 1`, colliding `m = 0` and `m = 5` to `some 0` under `decryptRaw`. -/
theorem benaloh_527_composite_r15_and_sharpness :
    params527.decBase = mkUnit 527 443 ∧
    params527.decrypt (encrypt params527.y 15 9 (mkUnit 527 2)) = some 9 ∧
    params527.decrypt (encrypt params527.y 15 11 (mkUnit 527 4)) = some 11 ∧
    params527.decrypt
      (encrypt params527.y 15 9 (mkUnit 527 2) * encrypt params527.y 15 11 (mkUnit 527 4)) =
        some 5 ∧
    (mkUnit 527 2) ^ 32 = mkUnit 527 35 ∧
    (mkUnit 527 2) ^ 32 ≠ 1 ∧
    (mkUnit 527 2) ^ 160 = 1 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 0 (mkUnit 527 4)) = some 0 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 5 (mkUnit 527 4)) = some 0 := by
  change
    (mkUnit 527 3) ^ 32 = mkUnit 527 443 ∧
    decryptRaw (mkUnit 527 3) 15 32 (encrypt (mkUnit 527 3) 15 9 (mkUnit 527 2)) = some 9 ∧
    decryptRaw (mkUnit 527 3) 15 32 (encrypt (mkUnit 527 3) 15 11 (mkUnit 527 4)) = some 11 ∧
    decryptRaw (mkUnit 527 3) 15 32
      (encrypt (mkUnit 527 3) 15 9 (mkUnit 527 2) * encrypt (mkUnit 527 3) 15 11 (mkUnit 527 4)) =
        some 5 ∧
    (mkUnit 527 2) ^ 32 = mkUnit 527 35 ∧
    (mkUnit 527 2) ^ 32 ≠ 1 ∧
    (mkUnit 527 2) ^ 160 = 1 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 0 (mkUnit 527 4)) = some 0 ∧
    decryptRaw (mkUnit 527 2) 15 32 (encrypt (mkUnit 527 2) 15 5 (mkUnit 527 4)) = some 0
  decide

/-! ### Negative parameter-violation witnesses -/

/-- Choosing `y = 2 ^ 3 = 8` (a `3`-rd residue mod `35`) collapses plaintexts: `encrypt 8 3 0 2`
equals `encrypt 8 3 1 1`, and `decryptRaw` maps `m = 0, 1, 2` all to `some 0`. -/
theorem neg_y_rth_residue_collapses_35 :
    IsRthResidue 35 3 (mkUnit 35 8) ∧
    encrypt (mkUnit 35 8) 3 0 (mkUnit 35 2) = encrypt (mkUnit 35 8) 3 1 (mkUnit 35 1) ∧
    decryptRaw (mkUnit 35 8) 3 8 (encrypt (mkUnit 35 8) 3 0 (mkUnit 35 3)) = some 0 ∧
    decryptRaw (mkUnit 35 8) 3 8 (encrypt (mkUnit 35 8) 3 1 (mkUnit 35 3)) = some 0 ∧
    decryptRaw (mkUnit 35 8) 3 8 (encrypt (mkUnit 35 8) 3 2 (mkUnit 35 3)) = some 0 := by
  refine ⟨⟨mkUnit 35 2, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- Violating `Nat.Coprime r (q - 1)` at `p = 7, q = 13, r = 3, n = 91` (`φ = 72, φ / 3 = 24`):
every unit `c` satisfies `c ^ 24 = 1`, so `decryptRaw` collapses `m = 0, 1, 2` to `some 0`. -/
theorem neg_not_coprime_q_sub_one_collapses_91 :
    ¬ Nat.Coprime 3 (13 - 1) ∧
    (∀ c : (ZMod 91)ˣ, c ^ 24 = 1) ∧
    decryptRaw (mkUnit 91 2) 3 24 (encrypt (mkUnit 91 2) 3 0 (mkUnit 91 3)) = some 0 ∧
    decryptRaw (mkUnit 91 2) 3 24 (encrypt (mkUnit 91 2) 3 1 (mkUnit 91 3)) = some 0 ∧
    decryptRaw (mkUnit 91 2) 3 24 (encrypt (mkUnit 91 2) 3 2 (mkUnit 91 3)) = some 0 := by
  refine ⟨by decide, fun c =>
    pow_totient_div_eq_one_of_dvd_q_sub_one (p := 7) (q := 13) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) c,
    by decide, by decide, by decide⟩

/-- Violating `Nat.Coprime r ((p - 1) / r)` at `p = 19, q = 5, r = 3, n = 95` (`(p - 1) / 3 = 6`,
`φ / 3 = 24`): `x = 2 ^ 24 = 26 ≠ 1` yet `26 = 6 ^ 3` IS a `3`-rd residue (`IsRthResidue 95 3 26`),
breaking `⟨x⟩ ∩ R_3 = {1}`; taking `x = 26` as base collapses `decryptRaw` to `some 0`, whereas
raw `decryptRaw` with non-cube `y = 2` still separates `m = 0, 1, 2`. -/
theorem neg_not_coprime_p_div_breaks_splitting_95 :
    ¬ Nat.Coprime 3 ((19 - 1) / 3) ∧
    (mkUnit 95 2) ^ 24 = mkUnit 95 26 ∧
    mkUnit 95 26 ≠ 1 ∧
    IsRthResidue 95 3 (mkUnit 95 26) ∧
    decryptRaw (mkUnit 95 26) 3 24 (encrypt (mkUnit 95 26) 3 1 (mkUnit 95 3)) = some 0 ∧
    decryptRaw (mkUnit 95 2) 3 24 (encrypt (mkUnit 95 2) 3 0 (mkUnit 95 3)) = some 0 ∧
    decryptRaw (mkUnit 95 2) 3 24 (encrypt (mkUnit 95 2) 3 1 (mkUnit 95 3)) = some 1 ∧
    decryptRaw (mkUnit 95 2) 3 24 (encrypt (mkUnit 95 2) 3 2 (mkUnit 95 3)) = some 2 := by
  refine ⟨by decide, by decide, by decide, ⟨mkUnit 95 6, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-! ### `r = 2` quadratic-residuosity boundary (`p = 5, q = 3, n = 15`) -/

/-- At `r = 2, n = 5 * 3 = 15`: `4 = 2 ^ 2` is a `2`-nd residue and square, `2` is neither, and
every unit satisfies `c ^ 4 = 1` (`φ(15) / 2 = 4`). -/
theorem r_eq_two_boundary_15 :
    IsRthResidue 15 2 (mkUnit 15 4) ∧
    IsSquare (mkUnit 15 4) ∧
    ¬ IsRthResidue 15 2 (mkUnit 15 2) ∧
    ¬ IsSquare (mkUnit 15 2) ∧
    (∀ c : (ZMod 15)ˣ, c ^ 4 = 1) := by
  have h4 : IsRthResidue 15 2 (mkUnit 15 4) := ⟨mkUnit 15 2, by decide⟩
  have h2 : ¬ IsRthResidue 15 2 (mkUnit 15 2) := by
    rintro ⟨u, hu⟩
    have hv : u.val ^ 2 = (2 : ZMod 15) := by
      have := congrArg Units.val hu
      simpa only [Units.val_pow_eq_pow_val, mkUnit, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
        using this
    have hall : ∀ x : ZMod 15, x ^ 2 ≠ 2 := by decide
    exact hall u.val hv
  refine ⟨h4, (isRthResidue_two_iff 15 _).mp h4, h2,
    fun h => h2 ((isRthResidue_two_iff 15 _).mpr h),
    fun c => pow_totient_div_two_eq_one (p := 5) (q := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) c⟩

end CslibFrontierTests.Crypto.Benaloh
