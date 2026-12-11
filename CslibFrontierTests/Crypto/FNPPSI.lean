/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.FNPPSI
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked witnesses for FNP private set intersection over Paillier

* At `N = 15 = 3 · 5`, `X = {1}` and `y = 4 ∉ X`, the value `P_X(4) = 3` is a zero divisor, and
  every server response to `4` decrypts to a plaintext congruent to `1` modulo `3`. So the response
  is not uniform, and the domain guard `fnpUnitGuard` cannot be dropped.
* At `N = 35 = 5 · 7` (`gcd(35, φ(35)) = 1`), `X = {1, 2}` and `Y = {2, 3}`, the correctness
  results apply. The response to `2` always decrypts to `2`, and the response to `3` decrypts into
  `X` with probability exactly `2 / 35`. Every run outputs a superset of `X ∩ Y = {2}`, and the
  output differs from `{2}` with probability at most `2 / 35 < 1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FNPPSI

private theorem coprime_totient_15 : Nat.Coprime 15 (Nat.totient 15) := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_three, Nat.totient_prime Nat.prime_five]
  decide

private theorem eval_fnpRootPoly_15 : (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 = 3 := by
  rw [fnpRootPoly_eval, Finset.prod_singleton]
  decide

/-- At `N = 15`, `X = {1}`, `y = 4`: `4 ∉ X`, the guard fails, and `r · P_X(4) + 4 ≡ 1 (mod 3)`
for every `r`. -/
example :
    (4 : ZMod 15) ∉ ({1} : Finset (ZMod 15)) ∧ ¬ fnpUnitGuard ({1} : Finset (ZMod 15)) 4 ∧
      ∀ r : ZMod 15, (r * (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 + 4).val % 3 = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [fnpUnitGuard, eval_fnpRootPoly_15]
    intro h
    have h' : IsUnit ((3 : ℕ) : ZMod 15) := by exact_mod_cast h
    have := (ZMod.isUnit_iff_coprime 3 15).1 h'
    norm_num at this
  · rw [eval_fnpRootPoly_15]
    decide

/-- In the protocol at `N = 15`, `X = {1}`, every response to `y = 4` decrypts to a plaintext
congruent to `1` modulo `3`, so it leaks `y mod 3`. -/
example {c : Fin 2 → (ZMod (15 ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg 1 ({1} : Finset (ZMod 15)))).support)
    {ct : (ZMod (15 ^ 2))ˣ} (hct : ct ∈ (ProbComp.eval (fnpServerRespOne c 4)).support) :
    (paillierDecrypt 15 (Nat.totient 15) ct).val % 3 = 1 := by
  rw [eval_fnpServerRespOne hc (by decide) 4, PMF.mem_support_bind_iff] at hct
  obtain ⟨r, -, hct⟩ := hct
  rw [paillierDecrypt_of_mem_support coprime_totient_15 hct, eval_fnpRootPoly_15]
  clear hct
  revert r
  decide

private theorem coprime_totient_35 : Nat.Coprime 35 (Nat.totient 35) := by
  rw [show (35 : ℕ) = 5 * 7 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_five, Nat.totient_prime (by norm_num : Nat.Prime 7)]
  decide

private theorem fnpUnitGuard_35 : fnpUnitGuard ({1, 2} : Finset (ZMod 35)) 3 :=
  fnpUnitGuard_of_lt_min_prime (p := 5) (q := 7) Nat.prime_five (by norm_num) rfl (by decide)
    (by decide)

private theorem card_35 : ({1, 2} : Finset (ZMod 35)).card = 2 := by decide

/-- At `N = 35`, `X = {1, 2}`: the response to `2 ∈ X` always decrypts to `2`, and the response
to `3 ∉ X` decrypts into `X` with probability exactly `2 / 35`. -/
example :
    (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support.Nonempty ∧
    ∀ c ∈ (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support,
      (ProbComp.eval (fnpServerRespOne c 2)).map (paillierDecrypt 35 (Nat.totient 35)) =
          PMF.pure 2 ∧
        ((ProbComp.eval (fnpServerRespOne c 3)).map
          (paillierDecrypt 35 (Nat.totient 35))).toOuterMeasure
            ↑({1, 2} : Finset (ZMod 35)) = 2 / 35 := by
  refine ⟨PMF.support_nonempty _, fun c hc => ⟨?_, ?_⟩⟩
  · exact map_paillierDecrypt_fnpServerRespOne_of_mem coprime_totient_35 hc card_35.le
      (by decide)
  · rw [toOuterMeasure_map_paillierDecrypt_fnpServerRespOne coprime_totient_35 hc card_35.le
      fnpUnitGuard_35, card_35]
    norm_num

/-- At `N = 35`, `X = {1, 2}`, `Y = {2, 3}`: every run outputs a superset of `X ∩ Y = {2}`, and
the output differs from `{2}` with probability at most `2 / 35 < 1`. -/
example :
    (∀ out ∈ (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).support,
      ({2} : Finset (ZMod 35)) ⊆ out) ∧
    (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).toOuterMeasure
      {out | out ≠ ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3]} ≤ 2 / 35 ∧
    (2 / 35 : ENNReal) < 1 := by
  refine ⟨fun out hout => ?_, ?_,
    (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)⟩
  · have h := inter_image_subset_of_mem_support_fnpRun coprime_totient_35 card_35.le ![2, 3] hout
    have hI : ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3] = {2} := by decide
    rwa [hI] at h
  · have hguard : ∀ j, ![(2 : ZMod 35), 3] j ∉ ({1, 2} : Finset (ZMod 35)) →
        fnpUnitGuard ({1, 2} : Finset (ZMod 35)) (![2, 3] j) := by
      intro j hj
      fin_cases j
      · exact absurd (by decide) hj
      · exact fnpUnitGuard_35
    refine (toOuterMeasure_fnpRun_ne_inter_le coprime_totient_35 card_35.le ![2, 3]
      hguard).trans_eq ?_
    have hS : (Finset.univ.filter fun j => ![(2 : ZMod 35), 3] j ∉
        ({1, 2} : Finset (ZMod 35))).card = 1 := by decide
    rw [hS, card_35]
    norm_num
