/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GUOAccumulator
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.GUOAccumulator.Security
import CslibFrontier.Crypto.Negligible.Basic

/-!
# GUO Accumulator and Strong-RSA Security Tests

Consolidated concrete accumulator checks and Strong-RSA security counterexamples.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GUOAccumulator

open Cslib.Crypto Turing.MultiTapeTM

/-- The hash of the examples: `0 ↦ 3`, `1 ↦ 5`, and every other element to `7`. -/
def testH : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | _ => 7

/- ### Commitment, membership proofs and the update -/

example : guoExponent testH {0, 1} = 15 := by decide

example : guoCommit 35 2 testH {0, 1} = 8 := by decide

/-- The membership proofs `π_0 = 2 ^ 5 = 32` and `π_1 = 2 ^ 3 = 8`. -/
example : guoSubsetWitness 35 2 testH {0, 1} {0} = 32 ∧
    guoSubsetWitness 35 2 testH {0, 1} {1} = 8 := by decide

example : guoVerifySubset 35 8 3 32 = true ∧ guoVerifySubset 35 8 5 8 = true := by decide

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1}) (testH 0)
    (guoSubsetWitness 35 2 testH {0, 1} {0}) = true :=
  guoVerifySubset_singleton 35 2 testH (by decide)

/-- Inserting `2` raises the commitment to the power `7`: `8 ^ 7 ≡ 22`. -/
example : guoCommit 35 2 testH (insert 2 {0, 1}) = powMod 35 (guoCommit 35 2 testH {0, 1}) 7 :=
  guoCommit_insert 35 2 testH (by decide)

example : powMod 35 8 7 = 22 ∧ guoCommit 35 2 testH {0, 1, 2} = 22 := by decide

/- ### The commitment from a list -/

/-- Alice computes the commitment to `{0, 1}` from the list `[0, 1]` as `2 ^ (3 * 5) ≡ 8`; for a
list without duplicates the exponents agree by `List.prod_toFinset`. -/
example : guoCommit 35 2 testH [0, 1].toFinset = powMod 35 2 ([0, 1].map testH).prod :=
  congrArg (powMod 35 2) (List.prod_toFinset testH (by decide))

example : powMod 35 2 ([0, 1].map testH).prod = 8 := by decide

/-- Duplicates are erased before multiplying: `[0, 0]` lists the set `{0}`, whose commitment is
`2 ^ 3 = 8`, but the product along the list gives `2 ^ 9 ≡ 22`. -/
example : guoCommit 35 2 testH [0, 0].toFinset = 8 ∧ powMod 35 2 ([0, 0].map testH).prod = 22 := by
  decide

/- ### Non-membership proofs -/

/-- Alice's proof for `2`: `-γ = 6`, the inverse of `-15 ≡ 6` modulo `7`, and
`β = (6 * 15 + 1) / 7 = 13`, so `b = 2 ^ 13 ≡ 2`. -/
example : guoNonMemCoeff 7 15 = 6 ∧ guoNonMemWitness 35 2 7 15 = 2 := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- Bob's check: `2 ^ 7 ≡ 23 ≡ 2 * 8 ^ 6`. -/
example : guoVerifyNonMem 35 2 8 7 2 (-6) = true := by decide

example : guoVerifyNonMem 35 2 (guoCommit 35 2 testH {0, 1}) (testH 2)
    (guoNonMemWitness 35 2 (testH 2) (guoExponent testH {0, 1}))
    (-(guoNonMemCoeff (testH 2) (guoExponent testH {0, 1}) : ℤ)) = true :=
  guoVerifyNonMem_guoCommit 35 2 (by decide) (by norm_num [testH])
    (by simp [testH]; norm_num) (by simp [testH])

example : guoNonMemCoeff 7 15 < 7 := guoNonMemCoeff_lt (by norm_num) 15

/-- Alice's attempt for the member `0`, whose hash `3` divides `E = 15`, does not verify. -/
example : guoVerifyNonMem 35 2 8 3 (guoNonMemWitness 35 2 3 15)
    (-(guoNonMemCoeff 3 15 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/- ### Aggregation -/

/-- The membership proofs of `0` and `1` against the commitment `22` to `{0, 1, 2}`. -/
example : guoSubsetWitness 35 2 testH {0, 1, 2} {0} = 18 ∧
    guoSubsetWitness 35 2 testH {0, 1, 2} {1} = 22 := by decide

/-- Shamir's trick returns `23 = 2 ^ 7`, the aggregate proof of `{0, 1}`. -/
example : commonRoot 35 3 5 18 22 = 23 ∧ guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1} = 23 := by
  unfold commonRoot BinaryGcd.modInv
  decide

example : guoVerifySubset 35 22 (3 * 5) (commonRoot 35 3 5 18 22) = true :=
  guoVerifySubset_commonRoot (by decide) (by decide) (by decide) (by decide)

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1, 2}) (testH 0 * testH 1)
    (guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1}) = true :=
  guoVerifySubset_pair 35 2 testH (by decide) (by decide) (by decide)

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1, 2}) (guoExponent testH {0, 1})
    (guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1}) = true :=
  guoVerifySubset_subsetWitness 35 2 testH (by decide)

/-- The aggregate splits: `23 ^ 5 ≡ 18`, the membership proof of `0`. -/
example : powMod 35 23 5 = 18 ∧ guoVerifySubset 35 22 3 (powMod 35 23 5) = true :=
  ⟨by decide, guoVerifySubset_split (f := 5) (by decide)⟩

/- ### The hypotheses are needed -/

/-- Aggregation needs a unit commitment: modulo `6`, `2` passes Bob's check against `c = 2`, which
is not a unit, with the exponents `3` and `5`, but Shamir's trick returns `4`, which fails with
`15`. -/
example : guoVerifySubset 6 2 3 2 = true ∧ guoVerifySubset 6 2 5 2 = true ∧
    commonRoot 6 3 5 2 2 = 4 ∧ guoVerifySubset 6 2 15 (commonRoot 6 3 5 2 2) = false := by
  unfold commonRoot BinaryGcd.modInv
  decide

/-- Alice's non-membership proof needs a unit base: for `(N, g, h, E) = (15, 3, 5, 6)` the
commitment `3 ^ 6 ≡ 9` is not a unit. -/
example : guoVerifyNonMem 15 3 (powMod 15 3 6) 5 (guoNonMemWitness 15 3 5 6)
    (-(guoNonMemCoeff 5 6 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- `guoVerifyNonMem_witness` needs `0 < h`: even though `Nat.Coprime 0 1` holds for
`(N, g, h, E) = (3, 2, 0, 1)`, Alice's executable formula
`(guoNonMemWitness 3 2 0 1, -(guoNonMemCoeff 0 1 : ℤ))` fails via `ℕ` junk defaults at `h = 0`
(`1 % 0 = 1`, truncating `0 - 1 = 0`, `BinaryGcd.modInv 0 0 = 0`, and `_ / 0 = 0`, returning
`(b, γ) = (1, 0)`). -/
example : guoNonMemCoeff 0 1 = 0 ∧ guoNonMemWitness 3 2 0 1 = 1 ∧
    guoVerifyNonMem 3 2 (powMod 3 2 1) 0 (guoNonMemWitness 3 2 0 1)
      (-(guoNonMemCoeff 0 1 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- By contrast, valid non-membership witnesses for `(N, g, h, E) = (3, 2, 0, 1)` (with
`c = powMod 3 2 1 = 2`) pass `guoVerifyNonMem`: both `(b, γ) = (1, 1)` (`1 * 2 % 3 = 2 % 3`) and
`(b, γ) = (1, -1)` (`1 = 2 * 2 % 3`). -/
example : Nat.Coprime 0 1 ∧
    guoVerifyNonMem 3 2 (powMod 3 2 1) 0 1 1 = true ∧
    guoVerifyNonMem 3 2 (powMod 3 2 1) 0 1 (-1) = true := by
  decide

/-- `guoVerifyNonMem_witness` holds for `h = 1`, so its hypothesis is `0 < h`, not `1 < h`. -/
example : guoVerifyNonMem 35 2 (powMod 35 2 15) 1 (guoNonMemWitness 35 2 1 15)
    (-(guoNonMemCoeff 1 15 : ℤ)) = true :=
  guoVerifyNonMem_witness (by decide) (by norm_num) (by decide)

/-- Primality: the hashes `4` and `2` are distinct and not coprime, in either order. -/
example : ¬ Nat.Coprime 4 (guoExponent (fun _ : ℕ => 2) {0}) ∧
    ¬ Nat.Coprime 2 (guoExponent (fun _ : ℕ => 4) {0}) := by decide

/-- With a collision, `gcd(H x, E) ≠ 1` exhibits it. -/
example : ∃ y ∈ ({0} : Finset ℕ), y ≠ 1 ∧ (fun _ : ℕ => 3) y = (fun _ : ℕ => 3) 1 :=
  exists_collision_of_not_coprime_guoExponent (by norm_num) (by simp; norm_num) (by decide)
    (by decide)

example : Nat.Coprime (testH 2) (guoExponent testH {0, 1}) :=
  coprime_guoExponent (by norm_num [testH]) (by simp [testH]; norm_num) (by simp [testH])

/-- The unit check on `c` is needed: `(c, a, b, γ) = (0, 0, 0, -1)` passes the membership check
and the equation of the non-membership check modulo `35`, for the hash `3`, but `0` is not a unit,
so `guoVerifyNonMem` rejects it. -/
example : guoVerifySubset 35 0 3 0 = true ∧ (powMod 35 0 3 == 2 * powMod 35 0 1 % 35) = true ∧
    guoVerifyNonMem 35 2 0 3 0 (-1) = false := by decide

/- ### The root from a membership and a non-membership proof -/

/-- Modulo `15` with `g = 2` and the hash `3`, `a = 2` is a membership proof against `c = 8`, and
`(b, γ) = (8, 0)` a non-membership proof, since `8 ^ 3 ≡ 2`. The root is `8`. -/
example : guoVerifySubset 15 8 3 2 = true ∧ guoVerifyNonMem 15 2 8 3 8 0 = true ∧
    guoForgeryRoot 15 2 8 0 = 8 := by decide

example : powMod 15 (guoForgeryRoot 15 2 8 0) 3 = 2 % 15 :=
  powMod_guoForgeryRoot (c := 8) (by decide) (by decide)

/-- With `γ = -1`: modulo `35` with `g = 32 = 2 ^ 5` and the hash `5`, `a = 3` proves membership
against `c = 3 ^ 5 ≡ 33`, and `(b, γ) = (6, -1)` non-membership, since `6 ^ 5 ≡ 6 ≡ 32 * 33`. The
root is `6 * 3⁻¹ ≡ 6 * 12 ≡ 2`. -/
example : guoVerifySubset 35 33 5 3 = true ∧ guoVerifyNonMem 35 32 33 5 6 (-1) = true ∧
    guoForgeryRoot 35 3 6 (-1) = 2 := by
  unfold guoForgeryRoot BinaryGcd.modInv
  decide

example : powMod 35 (guoForgeryRoot 35 3 6 (-1)) 5 = 32 % 35 :=
  powMod_guoForgeryRoot (c := 33) (by decide) (by decide)

/- ### Polynomial time -/

/-- `computableInPolyTime_guoVerifySubset` on all four inputs, read as nested pairs on `encNat`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => guoVerifySubset p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encNat (encProd encNat (encProd encNat encNat))) encBool :=
  computableInPolyTime_guoVerifySubset (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoVerifyNonMem` for `N = 35`, `g = 2`, `c = 8`, `h = 7`, with `b` read
from `encNat` and `γ` from `encIntBin`. -/
example : ComputableInPolyTime (fun p : ℕ × ℤ => guoVerifyNonMem 35 2 8 7 p.1 p.2)
    (encProd encNat encIntBin) encBool :=
  computableInPolyTime_guoVerifyNonMem (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoNonMemCoeff` on `(h, E)`, read as a pair on `encNat`: the natural
number `-γ`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ => guoNonMemCoeff p.1 p.2) (encProd encNat encNat)
    encNat :=
  computableInPolyTime_guoNonMemCoeff (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_neg_guoNonMemCoeff` for `h = 7`, with `E` read from `encNat`: Alice's `γ`
on `encIntBin`, the encoding in which `computableInPolyTime_guoVerifyNonMem` reads it. -/
example : ComputableInPolyTime (fun E : ℕ => -(guoNonMemCoeff 7 E : ℤ)) encNat encIntBin :=
  computableInPolyTime_neg_guoNonMemCoeff (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoNonMemWitness` on `(N, g, h, E)`, read as nested pairs on `encNat`. -/
example : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × ℕ => guoNonMemWitness p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encNat (encProd encNat (encProd encNat encNat))) encNat :=
  computableInPolyTime_guoNonMemWitness (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoForgeryRoot` for `N = 35`, with `a`, `b` read from `encNat` and `γ`
from `encIntBin`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ × ℤ => guoForgeryRoot 35 p.1 p.2.1 p.2.2)
    (encProd encNat (encProd encNat encIntBin)) encNat :=
  computableInPolyTime_guoForgeryRoot (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoCommit_toFinset` where Alice reads the modulus, the base and a list of
words, which may repeat, for a hash `H` on words computable in polynomial time. -/
example (H : List Bool → ℕ) (hH : ComputableInPolyTime H encBits encNat) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => guoCommit p.1.1 p.1.2 H p.2.toFinset)
      (encProd (encProd encNat encNat) (encList encBits)) encNat :=
  computableInPolyTime_guoCommit_toFinset (by fun_prop) (by fun_prop) (by fun_prop) hH

/-- `computableInPolyTime_guoExponent_toFinset` supplies `E` for a list of words to the certificate
of Alice's non-membership proof. -/
example (H : List Bool → ℕ) (hH : ComputableInPolyTime H encBits encNat) :
    ComputableInPolyTime
      (fun l : List (List Bool) => guoNonMemWitness 35 2 7 (guoExponent H l.toFinset))
      (encList encBits) encNat :=
  computableInPolyTime_guoNonMemWitness (by fun_prop) (by fun_prop) (by fun_prop)
    (computableInPolyTime_guoExponent_toFinset (by fun_prop) hH)

end CslibFrontierTests.Crypto.GUOAccumulator

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GUOAccumulatorSecurity

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/- ### A forgery when the order is known -/

example : GUOForgery.isValid (fun _ => 3) ⟨15, 2⟩ ⟨8, [], 2, 8, 0⟩ = true := by decide

/-- The constant forgery `(c, x, a, (b, γ)) = (8, [], 2, (8, 0))` wins with probability `1` at
`(N, g) = (15, 2)` with `H = 3`. -/
theorem guoAccumulatorGame_const (n : ℕ) :
    guoAccumulatorGame (fun _ => PMF.pure ⟨15, 2⟩) (fun _ => 3)
      (fun _ _ => pure ⟨8, [], 2, 8, 0⟩) n = PMF.pure true := by
  have h : GUOForgery.isValid (fun _ => 3) ⟨15, 2⟩ ⟨8, [], 2, 8, 0⟩ = true := by decide
  simp [guoAccumulatorGame, h]

/-- The security theorem, applied to the constant forger above, shows that the strong RSA
assumption does not hold for the constant setup `(15, 2)`. -/
example : ¬ StrongRSA fun _ => PMF.pure ⟨15, 2⟩ := by
  intro hS
  have hA : GUOForger.IsPPT fun _ _ => pure ⟨8, [], 2, 8, 0⟩ :=
    (ComputableInPolyTime.const _).isPPTOn
  have hneg := hS.negligible_guoAccumulatorGame (H := fun _ => 3) (by simp)
    (ComputableInPolyTime.const _) hA
  simp only [guoAccumulatorGame_const] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/- ### `H x ≠ 1` is needed -/

/-- With `H = 1`, the forgery `(c, x, a, (b, γ)) = (1, [], 1, (2, 0))` wins with probability `1` at
`(N, g) = (4, 2)`, where the strong RSA assumption holds (`strongRSA_const_four_two` in
`CslibFrontierTests/Crypto/StrongRSA.lean`). -/
example (n : ℕ) :
    guoAccumulatorGame (fun _ => PMF.pure ⟨4, 2⟩) (fun _ => 1)
      (fun _ _ => pure ⟨1, [], 1, 2, 0⟩) n = PMF.pure true := by
  have h : GUOForgery.isValid (fun _ => 1) ⟨4, 2⟩ ⟨1, [], 1, 2, 0⟩ = true := by decide
  simp [guoAccumulatorGame, h]

end CslibFrontierTests.Crypto.GUOAccumulatorSecurity

end
