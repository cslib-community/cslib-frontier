/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta

/-!
# Tests for `PrimitiveRecursiveAckermannPeterAndGodelBeta`

Ordinary-`import` client checks covering:
1. Direct `decide` execution of `evalPR` and `encodePRCode`, bidirectional checks on
   `exists_prCode_iff_primrec`, and composed checks on the number-theoretic `Primrec` lemmas
   (`primrec_nat_factorial`, `primrecRel_nat_dvd`, `primrec₂_nat_gcd`, `primrecPred_nat_prime`,
   `primrec_nat_nth_prime`).
2. Checks on Mathlib's `ack` (`ack 0..3`, `ack 4 0 = 13`, `ack 4 1 = 65533`), `prAckRow`,
   the unary Ackermann-row composition closure `AckRowComp` (single-coordinate dependence,
   non-expressibility of binary `+`, `m = 1` to `m = 0` collapse, level separation at `m = 1`,
   and `m = 0` sharpness witness), and `evalPR_lt_ack_sumVec`.
3. Checks on `primrec₂_nat_beta`/`exists_nat_beta_eq_prefix`, `encodePRCode` and
   `Encodable (PRCode k)`, malformed-code `none` fallbacks of `decodePRCode` across both
   non-recursive and recursive (`tag = 2, 3, 4`) branches, `universalEvalPRList`,
   `computable_universalEvalPRList`, `universalEvalPR`, `computable₂_universalEvalPR`,
   `no_primrec_universal_eval`, and `not_primrec₂_universalEvalPR`.
4. Zero-`Real` and zero-`Complex` import closure (standard axioms are audited globally by
   `CslibFrontierTests/Axioms.lean`).
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta

open Cslib.Computability.PrimRecAckermannAndGodelBeta

/-! ### 1. `PRCode`, `exists_prCode_iff_primrec`, and number-theoretic `Primrec` -/

example : evalPR (.zero 0) Fin.elim0 = 0 := by decide
example : evalPR .succ (fun _ => 7) = 8 := by decide
example : evalPR (.proj (1 : Fin 3)) (fun i => i.val * 10 + 1) = 11 := by decide
example : evalPR (.prec (.zero 0) (.comp .succ (fun _ => .proj 1))) (fun _ => 4) = 4 := by decide

example :
    Primrec (evalPR (.prec (.proj (0 : Fin 1)) (.comp .succ (fun _ => .proj (1 : Fin 3))))) ∧
    (∃ c : PRCode 2, ∀ x : Fin 2 → ℕ, evalPR c x = x 0 * x 1 + 1) := by
  refine ⟨exists_prCode_iff_primrec.mp ⟨_, fun _ => rfl⟩, exists_prCode_iff_primrec.mpr ?_⟩
  exact Primrec.succ.comp <| Primrec.nat_mul.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))

example :
    Primrec (fun n : ℕ => Nat.gcd (Nat.nth Nat.Prime n) (Nat.factorial n)) ∧
    PrimrecPred (fun n : ℕ => Nat.Prime n ∧ n ∣ Nat.factorial n) :=
  ⟨primrec₂_nat_gcd.comp primrec_nat_nth_prime primrec_nat_factorial,
   primrecPred_nat_prime.and (primrecRel_nat_dvd.comp .id primrec_nat_factorial)⟩

/-! ### 2. `ack`, `prAckRow`, unary Ackermann-row compositions, and universal PR majorization -/

example : ack 0 7 = 8 := by simp only [ack_zero]
example : ack 1 5 = 7 := by simp only [ack_one]
example : ack 2 4 = 11 := by simp only [ack_two]
example : ack 3 3 = 61 := by rw [ack_three]; decide
example : ack 4 0 = 13 := by rw [ack_succ_zero, ack_three]; decide
example : ack 4 1 = 65533 := by rw [ack_succ_succ, ack_succ_zero, ack_three, ack_three]; decide

example : evalPR (prAckRow 0) (fun _ => 5) = 6 := by decide
example : evalPR (prAckRow 1) (fun _ => 5) = 7 := by rw [evalPR_prAckRow, ack_one]
example : evalPR (prAckRow 2) (fun _ => 4) = 11 := by rw [evalPR_prAckRow, ack_two]
example : evalPR (prAckRow 3) (fun _ => 2) = 29 := by rw [evalPR_prAckRow, ack_three]; decide

private def row1Double : AckRowComp 1 1 :=
  .comp (.row 1 le_rfl) (fun _ => .comp (.row 1 le_rfl) (fun _ => .proj 0))

example : evalAckRowComp row1Double (fun _ => 5) = 9 := by
  simp only [row1Double, evalAckRowComp, ack_one]

example :
    (∃ r : ℕ, ∀ x : Fin 1 → ℕ, evalAckRowComp row1Double x ≤ (ack 1)^[r] (Finset.univ.sup x)) ∧
    (∃ N : ℕ, ∀ n ≥ N, evalAckRowComp row1Double (fun _ => n) < ack 2 n) ∧
    (¬ ∃ c : AckRowComp 1 1, ∀ n : ℕ, evalAckRowComp c (fun _ => n) = ack 2 n) ∧
    (∃ c : AckRowComp 0 1, ∀ n : ℕ, evalAckRowComp c (fun _ => n) = ack 1 n) ∧
    (∀ n : ℕ, ack 1 n < (ack 0)^[3] n) ∧
    (∃ m : ℕ, ∀ x : Fin 1 → ℕ, evalPR (prAckRow 2) x < ack m (∑ i, x i)) ∧
    (¬ ∃ c : AckRowComp 3 2, ∀ x : Fin 2 → ℕ, evalAckRowComp c x = x 0 + x 1) ∧
    (∃ c₀ : AckRowComp 0 1, ∀ x : Fin 1 → ℕ,
      evalAckRowComp c₀ x = evalAckRowComp row1Double x) := by
  refine ⟨evalAckRowComp_le_iterate row1Double,
    evalAckRowComp_eventually_lt_ack_succ le_rfl row1Double,
    not_exists_evalAckRowComp_eq_ack_succ le_rfl,
    ⟨.comp .succ (fun _ => .succ), fun n => by simp only [evalAckRowComp, ack_one]⟩,
    fun n => by
      simp only [ack_one, Function.iterate_succ_apply', Function.iterate_zero_apply, ack_zero]
      omega,
    evalPR_lt_ack_sumVec (prAckRow 2),
    not_exists_evalAckRowComp_eq_add 3,
    exists_evalAckRowComp_zero_of_one row1Double⟩

example (c : AckRowComp 2 2) :
    (∃ C : ℕ, ∀ x : Fin 2 → ℕ, evalAckRowComp c x = C) ∨
    (∃ (i : Fin 2) (h : ℕ → ℕ), ∀ x : Fin 2 → ℕ, evalAckRowComp c x = h (x i)) :=
  evalAckRowComp_const_or_unary c

/-! ### 3. Gödel's `β`-function, `PRCode` Gödel numbering, and universal diagonalization -/

example : Primrec₂ Nat.beta ∧ ∃ c : ℕ, ∀ i < 5, Nat.beta c i = i * i + 1 :=
  ⟨primrec₂_nat_beta, exists_nat_beta_eq_prefix 5 fun i => i * i + 1⟩

example : encodePRCode (.zero 0) = 0 := by decide
example : encodePRCode .succ = 1 := by decide
example : encodePRCode (.proj (1 : Fin 3)) = 67 := by decide
example : encodePRCode (prAckRow 0) = 1 := by decide

/-- Non-recursive and recursive (`tag = 2, 3, 4`) malformed-code `none` boundaries of
`decodePRCode`. -/
example :
    decodePRCode 2 1 = none ∧
    decodePRCode 1 2 = none ∧
    decodePRCode 0 2 = none ∧
    decodePRCode 0 4 = none ∧
    decodePRCode 1 6 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [decodePRCode.eq_def]; decide)

example :
    decodePRCode 1 4 = none ∧
    decodePRCode 1 8 = none ∧
    decodePRCode 1 18 = none := by
  have hunpair1 : Nat.unpair 1 = (0, 1) := by
    simpa only [show Nat.pair 0 1 = 1 by decide] using Nat.unpair_pair 0 1
  have hunpair3 : Nat.unpair 3 = (1, 1) := by
    simpa only [show Nat.pair 1 1 = 3 by decide] using Nat.unpair_pair 1 1
  have hdec1 : Encodable.decodeList (α := ℕ) 1 = some [0] := by
    have henc : Encodable.encodeList ([0] : List ℕ) = 1 := by decide
    simpa only [henc] using Encodable.decodeList_encodeList_eq_self ([0] : List ℕ)
  refine ⟨?_, ?_, ?_⟩
  · rw [decodePRCode.eq_def]
    simp only [show 4 % 5 = 4 by decide, show 4 / 5 = 0 by decide, show (0 : ℕ) < 4 by decide,
      ↓reduceDIte, show Nat.unpair 0 = (0, 0) by decide]
    rw [decodePRCode.eq_def, decodePRCode.eq_def]
    decide
  · rw [decodePRCode.eq_def]
    simp only [show 8 % 5 = 3 by decide, show 8 / 5 = 1 by decide, show (1 : ℕ) < 8 by decide,
      ↓reduceDIte, hunpair1, hdec1, List.length_cons, List.length_nil, zero_add]
    rw [decodePRCode.eq_def]
    decide
  · rw [decodePRCode.eq_def]
    simp only [show 18 % 5 = 3 by decide, show 18 / 5 = 3 by decide, show (3 : ℕ) < 18 by decide,
      ↓reduceDIte, hunpair3, hdec1, List.length_cons, List.length_nil, zero_add,
      List.mapM, List.mapM.loop, show (0 : ℕ) < 18 by decide]
    rw [decodePRCode.eq_def, decodePRCode.eq_def]
    decide

example : Encodable.encode (PRCode.succ) = 1 ∧
    Encodable.decode (α := PRCode 1) (Encodable.encode (PRCode.succ)) = some PRCode.succ :=
  ⟨rfl, Encodable.encodek PRCode.succ⟩

example : universalEvalPR 1 5 = 6 ∧ universalEvalPR 2 5 = 0 := by
  refine ⟨?_, ?_⟩ <;> (simp only [universalEvalPR]; rw [decodePRCode.eq_def]; decide)

example :
    universalEvalPR (encodePRCode (prAckRow 1)) 5 = 7 ∧
    universalEvalPR (encodePRCode (prAckRow 3)) 2 = 29 ∧
    universalEvalPRList 1 (encodePRCode (prAckRow 1)) [5] = some 7 ∧
    Computable₂ (fun (k : ℕ) (exs : ℕ × List ℕ) => universalEvalPRList k exs.1 exs.2) ∧
    Computable₂ universalEvalPR ∧
    ¬ Primrec₂ universalEvalPR ∧
    ¬ (∀ c : PRCode 1, ∃ e : ℕ, ∀ n : ℕ, e + n = evalPR c (fun _ => n)) :=
  ⟨by rw [universalEvalPR_encodePRCode, evalPR_prAckRow, ack_one],
   by rw [universalEvalPR_encodePRCode, evalPR_prAckRow, ack_three]; decide,
   by simp only [universalEvalPRList, decodePRCode_encodePRCode, Option.map_some]
      exact congrArg some <| by
        simpa only [show (fun i : Fin 1 => ([5] : List ℕ).getD i.val 0) = fun _ => 5 from
          funext fun i => (Fin.eq_zero i).symm ▸ rfl, ack_one] using evalPR_prAckRow 1 5,
   computable_universalEvalPRList,
   computable₂_universalEvalPR,
   not_primrec₂_universalEvalPR,
   fun h => no_primrec_universal_eval (· + ·) h Primrec.nat_add⟩

end CslibFrontierTests.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta
