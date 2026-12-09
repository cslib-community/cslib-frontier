/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta

/-!
# Tests and Axiom Guards for `PrimitiveRecursiveAckermannPeterAndGodelBeta`

Ordinary-`import` client checks covering:
1. Direct `decide` execution of `evalPR` and `encodePRCode`, bidirectional checks on
   `exists_prCode_iff_primrec`, and composed checks on the number-theoretic `Primrec` lemmas
   (`primrec_nat_factorial`, `primrecRel_nat_dvd`, `primrec₂_nat_gcd`, `primrecPred_nat_prime`,
   `primrec_nat_nth_prime`).
2. Checks on Mathlib's `ack` (`ack 0..3`, `ack 4 0 = 13`, `ack 4 1 = 65533`), iteration/nesting
   laws, `prAckRow`, `primrec_ack_row`, `AckRowComp` level separation at `m = 1` with `m = 0`
   sharpness witness, and `evalPR_lt_ack_sumVec`.
3. Checks on Mathlib's `Nat.beta`/`Nat.unbeta` (`primrec₂_nat_beta`, `exists_nat_beta_eq_prefix`,
   `Nat.beta_unbeta_coe` on `[3, 1, 4, 1, 5]` and `[0, 7, 0, 12]`), `encodePRCode`/`decodePRCode`
   roundtrips and invalid-code `none`/`0` fallbacks, `universalEvalPR`, and
   `no_primrec_universal_eval`.
4. Zero-`Real` and zero-`Complex` import closure and `#print axioms` guards on every public
   theorem.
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

/-! ### 2. `ack`, `prAckRow`, Grzegorczyk separation, and universal PR majorization -/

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

example :
    ack 3 4 = (ack 2)^[5] 1 ∧
    (ack 2)^[2] 3 < ack 3 5 ∧
    ack 2 7 ≤ ack 6 3 ∧
    Primrec (ack 3) ∧
    ¬ Primrec (fun n => ack n n) ∧
    ¬ Primrec₂ ack :=
  ⟨ack_succ_eq_iterate 2 4, ack_iterate_lt 2 3 2, ack_add_le 2 3 4,
   primrec_ack_row 3, not_primrec_ack_self, not_primrec₂_ack⟩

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
    (∃ m : ℕ, ∀ x : Fin 1 → ℕ, evalPR (prAckRow 2) x < ack m (∑ i, x i)) := by
  refine ⟨evalAckRowComp_le_iterate row1Double,
    evalAckRowComp_eventually_lt_ack_succ le_rfl row1Double,
    not_exists_evalAckRowComp_eq_ack_succ le_rfl,
    ⟨.comp .succ (fun _ => .succ), fun n => by simp only [evalAckRowComp, ack_one]⟩,
    fun n => by
      simp only [ack_one, Function.iterate_succ_apply', Function.iterate_zero_apply, ack_zero]
      omega,
    evalPR_lt_ack_sumVec (prAckRow 2)⟩

/-! ### 3. Gödel's `β`-function, `PRCode` Gödel numbering, and universal diagonalization -/

example :
    let c := Nat.unbeta [3, 1, 4, 1, 5]
    Nat.beta c 0 = 3 ∧ Nat.beta c 1 = 1 ∧ Nat.beta c 2 = 4 ∧
    Nat.beta c 3 = 1 ∧ Nat.beta c 4 = 5 :=
  ⟨Nat.beta_unbeta_coe [3, 1, 4, 1, 5] ⟨0, by decide⟩,
   Nat.beta_unbeta_coe [3, 1, 4, 1, 5] ⟨1, by decide⟩,
   Nat.beta_unbeta_coe [3, 1, 4, 1, 5] ⟨2, by decide⟩,
   Nat.beta_unbeta_coe [3, 1, 4, 1, 5] ⟨3, by decide⟩,
   Nat.beta_unbeta_coe [3, 1, 4, 1, 5] ⟨4, by decide⟩⟩

example :
    let c := Nat.unbeta [0, 7, 0, 12]
    Nat.beta c 0 = 0 ∧ Nat.beta c 1 = 7 ∧ Nat.beta c 2 = 0 ∧ Nat.beta c 3 = 12 :=
  ⟨Nat.beta_unbeta_coe [0, 7, 0, 12] ⟨0, by decide⟩,
   Nat.beta_unbeta_coe [0, 7, 0, 12] ⟨1, by decide⟩,
   Nat.beta_unbeta_coe [0, 7, 0, 12] ⟨2, by decide⟩,
   Nat.beta_unbeta_coe [0, 7, 0, 12] ⟨3, by decide⟩⟩

example : Primrec₂ Nat.beta ∧ ∃ c : ℕ, ∀ i < 5, Nat.beta c i = i * i + 1 :=
  ⟨primrec₂_nat_beta, exists_nat_beta_eq_prefix 5 fun i => i * i + 1⟩

example : encodePRCode (.zero 0) = 0 := by decide
example : encodePRCode .succ = 1 := by decide
example : encodePRCode (.proj (1 : Fin 3)) = 67 := by decide
example : encodePRCode (prAckRow 0) = 1 := by decide

example :
    decodePRCode 0 (encodePRCode (.zero 0)) = some (.zero 0) ∧
    decodePRCode 2 (encodePRCode (.zero 2)) = some (.zero 2) ∧
    decodePRCode 1 (encodePRCode .succ) = some .succ ∧
    decodePRCode 3 (encodePRCode (.proj (1 : Fin 3))) = some (.proj (1 : Fin 3)) ∧
    decodePRCode 1 (encodePRCode (prAckRow 0)) = some (prAckRow 0) ∧
    decodePRCode 1 (encodePRCode (prAckRow 1)) = some (prAckRow 1) ∧
    decodePRCode 1 (encodePRCode (prAckRow 2)) = some (prAckRow 2) ∧
    encodePRCodeEmb 1 (prAckRow 1) = encodePRCode (prAckRow 1) :=
  ⟨decodePRCode_encodePRCode (.zero 0),
   decodePRCode_encodePRCode (.zero 2),
   decodePRCode_encodePRCode .succ,
   decodePRCode_encodePRCode (.proj (1 : Fin 3)),
   decodePRCode_encodePRCode (prAckRow 0),
   decodePRCode_encodePRCode (prAckRow 1),
   decodePRCode_encodePRCode (prAckRow 2),
   rfl⟩

example :
    decodePRCode 2 1 = none ∧
    decodePRCode 1 2 = none ∧
    decodePRCode 0 4 = none ∧
    decodePRCode 1 6 = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [decodePRCode.eq_def]; decide)

example : universalEvalPR 1 5 = 6 ∧ universalEvalPR 2 5 = 0 := by
  refine ⟨?_, ?_⟩ <;> (simp only [universalEvalPR]; rw [decodePRCode.eq_def]; decide)

example :
    universalEvalPR (encodePRCode (prAckRow 1)) 5 = 7 ∧
    universalEvalPR (encodePRCode (prAckRow 3)) 2 = 29 ∧
    ¬ Primrec₂ universalEvalPR ∧
    ¬ (∀ c : PRCode 1, ∃ e : ℕ, ∀ n : ℕ, e + n = evalPR c (fun _ => n)) :=
  ⟨by rw [universalEvalPR_encodePRCode, evalPR_prAckRow, ack_one],
   by rw [universalEvalPR_encodePRCode, evalPR_prAckRow, ack_three]; decide,
   not_primrec₂_universalEvalPR,
   fun h => no_primrec_universal_eval (· + ·) h Primrec.nat_add⟩

/-! ### 4. Axiom guards on every public theorem -/

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.exists_prCode_iff_primrec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_prCode_iff_primrec

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrec_nat_factorial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrec_nat_factorial

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrecRel_nat_dvd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrecRel_nat_dvd

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrec₂_nat_gcd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrec₂_nat_gcd

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrecPred_nat_prime'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrecPred_nat_prime

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrec_nat_nth_prime'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrec_nat_nth_prime

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ack_succ_eq_iterate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ack_succ_eq_iterate

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ack_iterate_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ack_iterate_lt

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ack_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ack_add_le

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.evalPR_prAckRow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalPR_prAckRow

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrec_ack_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrec_ack_row

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.evalAckRowComp_le_iterate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAckRowComp_le_iterate

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.evalAckRowComp_eventually_lt_ack_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalAckRowComp_eventually_lt_ack_succ

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.not_exists_evalAckRowComp_eq_ack_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_exists_evalAckRowComp_eq_ack_succ

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.evalPR_lt_ack_sumVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalPR_lt_ack_sumVec

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.primrec₂_nat_beta'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primrec₂_nat_beta

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.exists_nat_beta_eq_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nat_beta_eq_prefix

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.decodePRCode_encodePRCode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decodePRCode_encodePRCode

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.universalEvalPR_encodePRCode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms universalEvalPR_encodePRCode

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.no_primrec_universal_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_primrec_universal_eval

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.not_primrec₂_universalEvalPR'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_primrec₂_universalEvalPR

end CslibFrontierTests.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta
