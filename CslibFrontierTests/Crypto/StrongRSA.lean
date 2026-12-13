/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Factoring.WeakModuli
import CslibFrontier.Crypto.Computational.StrongRSA
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Prime

/-!
# Strong RSA and weak moduli tests
-/

set_option linter.privateModule false

/-!
## The strong RSA assumption: checked instances

Checks for `CslibFrontier/Crypto/Computational/StrongRSA.lean`:

* For `N = 15` and `g = 2`, `(8, 3)` is a solution: `8 ^ 3 = 512 ≡ 2 [MOD 15]`. The exponent `1`
  never wins: `(2, 1)` is not a solution although `2 ^ 1 = 2`.
* The known-order root: `2 ^ 4 ≡ 1 [MOD 15]` and `3` is coprime to `4`, and
  `knownOrderRoot 15 4 3 2 = 8`, the solution above, as `powMod_knownOrderRoot` says.
* `0 < u` is needed in `powMod_knownOrderRoot`: `2 ^ 0 ≡ 1 [MOD 5]` and `1` is coprime to `0`, but
  `knownOrderRoot 5 0 1 2 = 1`, and `1 ^ 1` is not `2` modulo `5`.
* `strongRSAGame_orderMultipleAdversary`: the order of `2` modulo `15` is `4`, so
  `orderMultipleAdversary` with `u = 4` wins with probability `1` against the constant setup
  `(15, 2)`.
* `not_strongRSA_rsaGUOSetup_const`: the book's `GGen` with a fixed RSA key does not satisfy the
  assumption. Every drawn base is a unit (`exists_of_mem_support_rsaGUOSetup`), so
  `not_strongRSA_of_orderMultiple` applies with the constant multiple `u = φ(N)` of the order.
* The unit condition in `not_strongRSA_const` (`AssumptionNonvacuity.lean`) is needed:
  for `(N, g) = (4, 2)` no output is a solution (`isStrongRSASolution_four_two`), so the strong
  RSA assumption holds for that constant setup (`strongRSA_const_four_two`). The same setup shows
  that `0 < u` is needed in `not_strongRSA_of_orderMultiple`: `u = 0` meets `2 ^ 0 ≡ 1 [MOD 4]`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.StrongRSA

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### A solution and the known-order root -/

example : isStrongRSASolution ⟨15, 2⟩ (8, 3) = true := by decide

example : isStrongRSASolution ⟨15, 2⟩ (2, 1) = false := by decide

example : knownOrderRoot 15 4 3 2 = 8 := by
  unfold knownOrderRoot BinaryGcd.modInv
  decide

example : powMod 15 (knownOrderRoot 15 4 3 2) 3 = 2 :=
  powMod_knownOrderRoot (by norm_num) (by decide) (by decide)

/-! ### `0 < u` is needed -/

example : 2 ^ 0 ≡ 1 [MOD 5] ∧ Nat.Coprime 1 0 ∧ knownOrderRoot 5 0 1 2 = 1 ∧
    powMod 5 (knownOrderRoot 5 0 1 2) 1 ≠ 2 % 5 := by
  refine ⟨rfl, by decide, ?_, ?_⟩ <;>
  · unfold knownOrderRoot BinaryGcd.modInv
    decide

/-! ### The order-multiple adversary -/

/-- The order of `2` modulo `15` is `4`, so `orderMultipleAdversary` with `u = 4` wins with
probability `1` against the constant setup `(N, g) = (15, 2)`. -/
example (n : ℕ) :
    strongRSAGame (fun _ => PMF.pure ⟨15, 2⟩) (orderMultipleAdversary fun _ _ => 4) n =
      PMF.pure true :=
  strongRSAGame_orderMultipleAdversary _ _ n fun p hp => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    exact ⟨by norm_num, by decide⟩

/-! ### The book's `GGen` with a fixed key -/

/-- **`rsaGUOSetup` with a fixed RSA key does not satisfy the strong RSA assumption**: every base it
draws is a unit modulo `N`, so `g ^ φ(N) ≡ 1 [MOD N]`, and the order-multiple adversary with
`u = φ(N)` wins with probability `1`. -/
theorem not_strongRSA_rsaGUOSetup_const (desc : RSADesc) :
    ¬ StrongRSA (rsaGUOSetup fun _ => PMF.pure desc) := by
  refine not_strongRSA_of_orderMultiple (u := fun _ _ => desc.modulus.totient)
    (ComputableInPolyTime.const _) fun n p hp => ?_
  obtain ⟨d, hd, hN, hg⟩ := exists_of_mem_support_rsaGUOSetup hp
  obtain rfl : d = desc := by simpa using hd
  rw [hN] at hg ⊢
  exact ⟨Nat.totient_pos.mpr (Nat.pos_of_neZero _), Nat.ModEq.pow_totient hg⟩

/-! ### A base that is not a unit -/

/-- Modulo `4`, no `x ^ e` with `e ≠ 1` is `2`: for `e = 0` it is `1`, and for `e ≥ 2` an even
`x ^ e` is divisible by `4`. -/
theorem isStrongRSASolution_four_two (s : ℕ × ℕ) : isStrongRSASolution ⟨4, 2⟩ s = false := by
  obtain ⟨x, _ | _ | e⟩ := s
  · simp [isStrongRSASolution, powMod]
  · simp [isStrongRSASolution]
  · have h4 : ¬ x ^ (e + 2) % 4 = 2 := by
      intro h
      have hx : Even x :=
        (Nat.even_pow.mp (Nat.even_iff.mpr (show x ^ (e + 2) % 2 = 0 by omega))).1
      obtain ⟨k, rfl⟩ := hx
      have : 4 ∣ (k + k) ^ (e + 2) := Dvd.intro (k ^ 2 * (k + k) ^ e) (by ring)
      omega
    simp [isStrongRSASolution, powMod, h4]

/-- **The unit condition in `not_strongRSA_const` is needed**: the strong RSA assumption holds for
the constant setup `(N, g) = (4, 2)`, since no output wins (`isStrongRSASolution_four_two`). -/
theorem strongRSA_const_four_two : StrongRSA fun _ => PMF.pure ⟨4, 2⟩ := by
  intro A _
  have hfalse : isStrongRSASolution ⟨4, 2⟩ = fun _ => false := funext isStrongRSASolution_four_two
  have hgame (n : ℕ) : strongRSAGame (fun _ => PMF.pure ⟨4, 2⟩) A n = PMF.pure false := by
    simp only [strongRSAGame, Game.withSetup, PMF.pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, hfalse]
    exact PMF.bind_const _ _
  simp [hgame, Game.succProbability]

/-- **`0 < u` is needed in `not_strongRSA_of_orderMultiple`**: `u = 0` meets `g ^ u ≡ 1 [MOD N]`
for every `(N, g)`, yet the strong RSA assumption holds for the constant setup `(4, 2)`. -/
example : (∀ p : GUOParams, p.base ^ 0 ≡ 1 [MOD p.modulus]) ∧
    StrongRSA fun _ => PMF.pure ⟨4, 2⟩ :=
  ⟨fun p => by rw [pow_zero], strongRSA_const_four_two⟩

end CslibFrontierTests.Crypto.StrongRSA

/-!
## Weak RSA moduli: checked instances

Concrete checks for `CslibFrontier/Crypto/Computational/Factoring/WeakModuli.lean`
([BonehShoup2023], Section 16.4.2, pp. 698–699):

* The moduli `101 * 103` and `101 * 107` share the prime `101`, and their gcd finds it; with
  equal second primes the gcd is the whole modulus.
* `10403 = 101 * 103` satisfies the closeness bound, so `⌈√10403⌉ = 102` and `fermatFactor`
  returns `(103, 101)`, both by evaluation and by `fermatFactor_mul_eq`.
* `303 = 3 * 101` violates the closeness bound, and `fermatFactor`, which tries only
  `A = ⌈√303⌉ = 18`, returns `(22, 13)`. Fermat's full method, which goes on to larger `A`,
  would factor `303` at `A = 52`, where `52 ^ 2 - 303 = 49 ^ 2`.
* For `6 = 3 * 2` the closeness bound holds but `3 + 2` is odd: `⌈√6⌉ = 3 ≠ (3 + 2) / 2`, and
  `fermatFactor` returns `(4, 1)`, so the parity hypothesis is needed.
-/
namespace CslibFrontierTests.Crypto.WeakModuli

open Cslib Cslib.Crypto

/-- RSA key with `n = 101 * 103 = 10403`, `e = 7`, `d = 8743` (`7 * 8743 = 6 * 10200 + 1`). -/
def rsa10403 : RSADesc :=
  { p := 101, q := 103, e := 7, d := 8743, hp := by norm_num, hq := by norm_num,
    hpq := by decide, he := by decide, hed := by decide }

/-- RSA key with `n = 101 * 107 = 10807`, sharing the prime `101` with `rsa10403`; `e = 7`,
`d = 4543` (`7 * 4543 = 3 * 10600 + 1`). -/
def rsa10807 : RSADesc :=
  { p := 101, q := 107, e := 7, d := 4543, hp := by norm_num, hq := by norm_num,
    hpq := by decide, he := by decide, hed := by decide }

/-! ### Shared primes -/

example : Nat.gcd (101 * 103) (101 * 107) = 101 :=
  gcd_mul_mul_of_prime_ne (by norm_num) (by norm_num) (by decide)

/-- The two published moduli reveal their common prime. -/
example : Nat.gcd rsa10403.modulus rsa10807.modulus = 101 :=
  RSADesc.gcd_modulus_eq_of_p_eq rsa10403 rsa10807 rfl (by decide)

example : rsa10403.modulus = 10403 ∧ rsa10807.modulus = 10807 := by decide

/-- With equal second primes the gcd is the whole modulus, not the shared prime. -/
example : Nat.gcd (101 * 103) (101 * 103) ≠ 101 := by decide

/-! ### Close primes: `10403 = 101 * 103` -/

/-- The closeness bound for `p = 103`, `q = 101`, checked through its polynomial form
`2 ^ 4 < 16 * 10403`. -/
theorem close_103_101 :
    |((103 : ℕ) : ℝ) - (101 : ℕ)| < 2 * (((103 : ℕ) : ℝ) * (101 : ℕ)) ^ (1 / 4 : ℝ) :=
  (abs_sub_lt_two_mul_rpow_iff (by positivity)).2 (by norm_num)

/-- Lemma 16.4 at `p = 103`, `q = 101`: `|102 - √10403| < 1 / 2`. -/
example : |((103 : ℝ) + 101) / 2 - Real.sqrt (103 * 101)| < 1 / 2 :=
  abs_add_div_two_sub_sqrt_mul_lt_half (by norm_num) (by norm_num)
    ((abs_sub_lt_two_mul_rpow_iff (by norm_num)).2 (by norm_num))

example : (if 103 * 101 = 0 then 0 else (103 * 101 - 1).sqrt + 1) = (103 + 101) / 2 :=
  ceilSqrt_mul_eq_add_div_two (by decide) close_103_101

/-- The natural-number ceiling square root agrees with the real ceiling here: `⌈√10403⌉ = 102`,
since `101 ^ 2 < 10403 ≤ 102 ^ 2`. -/
example : ⌈Real.sqrt 10403⌉₊ = 102 := by
  rw [Nat.ceil_eq_iff (by norm_num), Real.lt_sqrt (by norm_num), Real.sqrt_le_left (by norm_num)]
  norm_num

/-- `fermatFactor` factors `10403`, by evaluation. -/
example : fermatFactor 10403 = (103, 101) := by
  norm_num [fermatFactor, factorOfTotient]

/-- `fermatFactor` factors `10403`, from `fermatFactor_mul_eq`. -/
example : fermatFactor (103 * 101) = (103, 101) :=
  fermatFactor_mul_eq (by norm_num) (by decide) close_103_101

/-- `fermatFactor` factors the RSA modulus of `rsa10403`. -/
example : fermatFactor rsa10403.modulus = (103, 101) :=
  RSADesc.fermatFactor_eq rsa10403 (by decide) (by decide)
    ((abs_sub_lt_two_mul_rpow_iff (by positivity)).2 (by norm_num [rsa10403]))

/-! ### Distant primes: `303 = 3 * 101` -/

/-- `3` and `101` are far apart: `98 ^ 4 ≥ 16 * 303`. -/
example : ¬ |((101 : ℕ) : ℝ) - (3 : ℕ)| < 2 * (((101 : ℕ) : ℝ) * (3 : ℕ)) ^ (1 / 4 : ℝ) := by
  rw [abs_sub_lt_two_mul_rpow_iff (by positivity)]
  norm_num

/-- The single step `A = ⌈√303⌉ = 18` of `fermatFactor` does not factor `303 = 3 * 101`; Fermat's
full method would continue to `A = 52`. -/
example : fermatFactor 303 = (22, 13) := by
  norm_num [fermatFactor, factorOfTotient]

/-! ### Parity: `6 = 3 * 2` -/

/-- `3` and `2` are close: `1 ^ 4 < 16 * 6`. -/
example : |((3 : ℕ) : ℝ) - (2 : ℕ)| < 2 * (((3 : ℕ) : ℝ) * (2 : ℕ)) ^ (1 / 4 : ℝ) :=
  (abs_sub_lt_two_mul_rpow_iff (by positivity)).2 (by norm_num)

/-- With `p + q = 5` odd, `⌈√6⌉ = 3` is not `(3 + 2) / 2 = 2`. -/
example : (if 3 * 2 = 0 then 0 else (3 * 2 - 1).sqrt + 1) ≠ (3 + 2) / 2 := by
  norm_num

/-- `fermatFactor` does not factor `6 = 3 * 2`. -/
example : fermatFactor 6 = (4, 1) := by
  norm_num [fermatFactor, factorOfTotient]

end CslibFrontierTests.Crypto.WeakModuli
