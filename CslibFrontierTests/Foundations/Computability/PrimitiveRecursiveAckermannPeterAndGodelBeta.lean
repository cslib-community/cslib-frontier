/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta
import Mathlib.Tactic.FinCases

/-!
# Tests and Axiom Guards for `PrimitiveRecursiveAckermannPeterAndGodelBeta`

Ordinary-`import` client checks covering:
1. Direct `decide`/`rfl` execution of `evalPR`, `evalPrecLoop`, `prBddMinNat`, `prNthPrime`,
   `prCantorPair`, `seqPrimeEncode`, `seqPrimeDecode`, `ackermannPeter`, `prAckRow`,
   `evalAckRowComp`, `prMaxVec`, `prSumVec`, `godelBeta`, `godelEncodeList`, `encodePRCode`,
   `decodePRCode`, and `universalEvalPR` (including invalid-code `none` / `0` fallbacks).
2. Non-vacuous instantiation of all `14` public theorems, including a concrete Fibonacci
   primitive-recursiveness proof via `isPRFun_courseOfValues_recursion`, `A(4, 1) = 65533`,
   Grzegorczyk level separation at `m = 1` with `m = 0` sharpness, Gödel `β` coding of
   `[3, 1, 4, 1, 5]`, `decodePRCode`/`encodePRCodeEmb` roundtrips on `prAckRow 0..2`, and
   Kleene–Cantor diagonalization on `universalEvalPR` and `U a b = a + b`.
3. Zero-`Real` and zero-`Complex` import closure and `#print axioms` guards on every public
   theorem.
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta

open Cslib.Computability.PrimRecAckermannAndGodelBeta

/-! ### 1. Direct `decide` execution and Cantor pairing / prime enumeration checks -/

example : evalPR (.zero 0) Fin.elim0 = 0 := by decide
example : evalPR .succ (fun _ => 7) = 8 := by decide
example : evalPR (.proj (1 : Fin 3)) (fun i => i.val * 10 + 1) = 11 := by decide
example : evalPrecLoop (fun z => z 1 + 2) Fin.elim0 3 4 = 11 := by decide
example : prBddMinNat (fun i => decide (5 ≤ i * i)) 10 = 3 := by decide
example : prBddMinNat (fun i => decide (100 < i)) 5 = 5 := by decide
example : prBddMinNat (fun _ => true) 0 = 0 := by decide

example : prNthPrime 0 = 2 := by decide
example : prNthPrime 1 = 3 := by decide
example : prNthPrime 2 = 5 := by decide

example : prNthPrime 3 = 7 := by
  obtain ⟨_, _, _, _, _, _, _, hMono, hPrime, hSurj⟩ := isPRFun_number_theory_and_nthPrime
  have hp2 : prNthPrime 2 = 5 := by decide
  obtain ⟨n, hn⟩ := hSurj 7 (by decide)
  have hgt2 : 2 < n := by
    by_contra hle
    have h1 : prNthPrime n ≤ prNthPrime 2 := hMono.monotone (Nat.not_lt.mp hle)
    omega
  have hle3 : n ≤ 3 := by
    by_contra hgt3
    have h4 : 3 < n := Nat.not_le.mp hgt3
    have hlt1 : 5 < prNthPrime 3 := hp2 ▸ hMono (by decide : 2 < 3)
    have hlt2 : prNthPrime 3 < 7 := hn ▸ hMono h4
    have h6 : prNthPrime 3 = 6 := by omega
    have hnp : ¬ Nat.Prime 6 := by decide
    exact hnp (h6 ▸ hPrime 3)
  have heq : n = 3 := by omega
  exact heq ▸ hn

example : prCantorPair 0 0 = 0 := by decide
example : prCantorPair 1 0 = 1 := by decide
example : prCantorPair 0 1 = 2 := by decide
example : prCantorPair 3 5 = 41 := by decide
example : prCantorPairEquiv (3, 5) = 41 := by decide

example :
    prCantorPairEquiv.symm 41 = (3, 5) ∧
    prCantorUnpair (prCantorPair 7 4) = (7, 4) ∧
    prCantorPair (prCantorUnpair 100).fst (prCantorUnpair 100).snd = 100 ∧
    (4 < prCantorPair 7 4) ∧
    IsPRFun 2 (fun x => prCantorPair (x 0) (x 1)) ∧
    IsPRFun 1 (fun x => (prCantorUnpair (x 0)).fst) ∧
    IsPRFun 1 (fun x => (prCantorUnpair (x 0)).snd) := by
  obtain ⟨hEquiv, hRightInv, hBounds, hPRPair, hPRFst, hPRSnd⟩ :=
    prCantorPairEquiv_isPRFun_and_bounds
  have h41 : prCantorPair 3 5 = 41 := by decide
  have hSymm41 : prCantorPairEquiv.symm 41 = (3, 5) := h41 ▸ (hEquiv 3 5).right
  have hUnpair74 : prCantorUnpair (prCantorPair 7 4) = (7, 4) := (hEquiv 7 4).right
  exact ⟨hSymm41, hUnpair74, hRightInv 100, (hBounds 7 4).right.right (by decide),
    hPRPair, hPRFst, hPRSnd⟩

/-! ### 2. Closure theorems, number theory, and Fibonacci via course-of-values recursion -/

private def fibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

example : fibNat 10 = 55 := by decide

example : seqPrimeEncode (fun i => if i = 0 then 1 else if i = 1 then 0 else 2) 3 = 50 := by
  decide

example : seqPrimeDecode 50 0 = 1 ∧ seqPrimeDecode 50 1 = 0 ∧ seqPrimeDecode 50 2 = 2 := by
  decide

example :
    IsPRFun 2 (fun x => if x 0 < x 1 then x 0 + x 1 else x 0 * x 1) ∧
    IsPRFun 2 (fun x => x 0 / x 1) ∧
    IsPRFun 2 (fun x => x 0 % x 1) ∧
    IsPRRel 2 (fun x => x 0 ∣ x 1) ∧
    IsPRFun 2 (fun x => Nat.gcd (x 0) (x 1)) ∧
    IsPRRel 1 (fun x => Nat.Prime (x 0)) ∧
    (∃ n : ℕ, prNthPrime n = 13) ∧
    IsPRFun 1 (fun x => fibNat (x 0)) := by
  obtain ⟨_, hConst, hComp, hAdd, hMul, _, _, hSub, _, hIte⟩ := isPRFun_arith_and_ite_closure
  obtain ⟨hEq, hLt, _, _, _, _, _, _⟩ := isPRFun_bounded_ops_and_min_closure
  obtain ⟨hDiv, hMod, hDvd, hGcd, hPrime, _, _, _, _, hSurj⟩ := isPRFun_number_theory_and_nthPrime
  obtain ⟨hDec, hDecEnc, hStrong⟩ := isPRFun_courseOfValues_recursion
  have hIteEx : IsPRFun 2 (fun x => if x 0 < x 1 then x 0 + x 1 else x 0 * x 1) :=
    hIte hLt hAdd hMul
  have hPrime13 : ∃ n : ℕ, prNthPrime n = 13 := hSurj 13 (by decide)
  have hFib : IsPRFun 1 (fun x => fibNat (x 0)) := by
    let H : (Fin 2 → ℕ) → ℕ := fun z =>
      if z 0 = 0 then 0
      else if z 0 = 1 then 1
      else seqPrimeDecode (z 1) (z 0 - 1) + seqPrimeDecode (z 1) (z 0 - 2)
    have hProj0 : IsPRFun 2 (fun z => z 0) := ⟨.proj 0, fun _ => rfl⟩
    have hProj1 : IsPRFun 2 (fun z => z 1) := ⟨.proj 1, fun _ => rfl⟩
    have hRelEqConst : ∀ c : ℕ, IsPRRel 2 (fun z => z 0 = c) := by
      intro c
      obtain ⟨cEq, hcEq⟩ := hEq
      obtain ⟨cC, hcC⟩ := hConst 2 c
      refine ⟨.comp cEq (fun j => if j.val = 0 then .proj 0 else cC), fun z => ?_⟩
      have harg : (fun j : Fin 2 =>
          evalPR (if j.val = 0 then PRCode.proj 0 else cC) z) =
          (fun j : Fin 2 => if j.val = 0 then z 0 else c) := by
        funext j
        fin_cases j
        · rfl
        · exact hcC z
      have hev :
          (z 0 = c ↔ evalPR cEq (fun j => if j.val = 0 then z 0 else c) = 1) ∧
          (evalPR cEq (fun j => if j.val = 0 then z 0 else c) = 0 ∨
            evalPR cEq (fun j => if j.val = 0 then z 0 else c) = 1) :=
        hcEq (fun j => if j.val = 0 then z 0 else c)
      simpa only [evalPR, harg] using hev
    have hSubConst : ∀ c : ℕ, IsPRFun 2 (fun z => z 0 - c) := fun c =>
      hComp (gs := fun j => if j.val = 0 then fun z => z 0 else fun _ => c) hSub (fun j => by
        fin_cases j
        · exact hProj0
        · exact hConst 2 c)
    have hDecSub : ∀ c : ℕ, IsPRFun 2 (fun z => seqPrimeDecode (z 1) (z 0 - c)) := fun c =>
      hComp (gs := fun j => if j.val = 0 then fun z => z 1 else fun z => z 0 - c) hDec (fun j => by
        fin_cases j
        · exact hProj1
        · exact hSubConst c)
    have hSum : IsPRFun 2 (fun z =>
        seqPrimeDecode (z 1) (z 0 - 1) + seqPrimeDecode (z 1) (z 0 - 2)) :=
      hComp (gs := fun j =>
          if j.val = 0 then fun z => seqPrimeDecode (z 1) (z 0 - 1)
          else fun z => seqPrimeDecode (z 1) (z 0 - 2)) hAdd (fun j => by
        fin_cases j
        · exact hDecSub 1
        · exact hDecSub 2)
    have hH : IsPRFun 2 H :=
      hIte (hRelEqConst 0) (hConst 2 0) (hIte (hRelEqConst 1) (hConst 2 1) hSum)
    refine hStrong (k := 0) (H := H) (fun x => fibNat (x 0)) hH ?_
    intro n y
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [H, Fin.cons_zero, Fin.cons_one, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ↓reduceIte, Nat.add_eq_right, Nat.add_sub_cancel, fibNat]
        have h1 : seqPrimeDecode (seqPrimeEncode (fun i => fibNat i) (n + 2)) (n + 1) =
            fibNat (n + 1) := hDecEnc (fun i => fibNat i) (Nat.lt_succ_self (n + 1))
        have h2 : seqPrimeDecode (seqPrimeEncode (fun i => fibNat i) (n + 2)) n = fibNat n :=
          hDecEnc (fun i => fibNat i) (by omega)
        have hsub2 : n + 1 + 1 - 2 = n := by omega
        rw [hsub2, h1, h2]
  exact ⟨hIteEx, hDiv, hMod, hDvd, hGcd, hPrime, hPrime13, hFib⟩

/-! ### 3. Ackermann–Péter, `prAckRow`, Grzegorczyk separation, & non-PR theorem -/

example : ackermannPeter 0 7 = 8 := by decide
example : ackermannPeter 1 5 = 7 := by decide
example : ackermannPeter 2 4 = 11 := by decide
example : ackermannPeter 3 3 = 61 := by decide
example : ackermannPeter 4 0 = 13 := by decide

example : ackermannPeter 4 1 = 65533 := by
  obtain ⟨_, _, _, _, _, _, h41⟩ := ackermannPeter_closed_forms 0
  exact h41

example : evalPR (prAckRow 0) (fun _ => 5) = 6 := by decide
example : evalPR (prAckRow 1) (fun _ => 5) = 7 := by decide
example : evalPR (prAckRow 2) (fun _ => 4) = 11 := by decide

example : evalPR (prAckRow 3) (fun _ => 2) = 29 := by
  obtain ⟨hEval, _⟩ := ackermannPeter_row_isPRFun 3
  obtain ⟨_, _, _, _, hRow3, _, _⟩ := ackermannPeter_closed_forms 2
  rw [hEval 2, hRow3]
  decide

private def row1Double : AckRowComp 1 1 :=
  .comp (.row 1 le_rfl) (fun _ => .comp (.row 1 le_rfl) (fun _ => .proj 0))

example : evalAckRowComp row1Double (fun _ => 5) = 9 := by decide
example : prMaxVec (fun i : Fin 3 => i.val * 3 + 1) = 7 := by decide
example : prSumVec (fun i : Fin 3 => i.val * 3 + 1) = 12 := by decide

example :
    (∃ N : ℕ, ∀ n ≥ N, evalAckRowComp row1Double (fun _ => n) < ackermannPeter 2 n) ∧
    (¬ ∃ c : AckRowComp 1 1, ∀ n : ℕ, evalAckRowComp c (fun _ => n) = ackermannPeter 2 n) ∧
    ackermannPeter 1 10 < (ackermannPeter 0)^[3] 10 ∧
    (∃ m : ℕ, ∀ x : Fin 1 → ℕ, evalPR (prAckRow 2) x < ackermannPeter m (prSumVec x)) ∧
    (∃ N : ℕ, ∀ n ≥ N, n + 1 < ackermannPeter n n) ∧
    ¬ IsPRFun 1 (fun x => ackermannPeter (x 0) (x 0)) ∧
    ¬ IsPRFun 2 (fun x => ackermannPeter (x 0) (x 1)) := by
  obtain ⟨_, _, _, hDom1, hUnexpr1, hSharp0⟩ := ackermannPeter_row_and_grzegorczyk_separation 1
  obtain ⟨hDiagDom, hNotDiag, hNotBin⟩ := ackermannPeter_not_isPRFun
  exact ⟨hDom1 le_rfl row1Double, hUnexpr1 le_rfl, hSharp0 10,
    evalPR_lt_ackermannPeter_sumVec (prAckRow 2),
    hDiagDom Nat.succ ⟨.succ, fun _ => rfl⟩, hNotDiag, hNotBin⟩

example : ackermannPeter 2 5 < ackermannPeter 3 5 ∧
    ackermannPeter 3 4 = (ackermannPeter 2)^[5] 1 := by
  obtain ⟨_, _, hLeftMono, _, _, _, _⟩ := ackermannPeter_mono_and_nesting 2 5 0
  obtain ⟨_, _, _, _, hIter, _, _⟩ := ackermannPeter_mono_and_nesting 2 4 0
  exact ⟨hLeftMono (by decide : 2 < 3), hIter⟩

/-! ### 4. Gödel's `β`-function, `PRCode` Gödel numbering, & universal diagonalization -/

example : godelBeta 12345 720 0 = 88 ∧ godelBeta 12345 720 1 = 817 := by decide
example : godelEncodeList [] = (0, 1) := by decide

example :
    let p := godelEncodeList [3, 1, 4, 1, 5]
    godelBeta p.fst p.snd 0 = 3 ∧
    godelBeta p.fst p.snd 1 = 1 ∧
    godelBeta p.fst p.snd 2 = 4 ∧
    godelBeta p.fst p.snd 3 = 1 ∧
    godelBeta p.fst p.snd 4 = 5 := by
  obtain ⟨_, hEnc, _, _⟩ := godelBeta_isPRFun_and_sequence_coding
  exact ⟨hEnc [3, 1, 4, 1, 5] ⟨0, by decide⟩,
    hEnc [3, 1, 4, 1, 5] ⟨1, by decide⟩,
    hEnc [3, 1, 4, 1, 5] ⟨2, by decide⟩,
    hEnc [3, 1, 4, 1, 5] ⟨3, by decide⟩,
    hEnc [3, 1, 4, 1, 5] ⟨4, by decide⟩⟩

example :
    let p := godelEncodeList [0, 7, 0, 12]
    godelBeta p.fst p.snd 0 = 0 ∧
    godelBeta p.fst p.snd 1 = 7 ∧
    godelBeta p.fst p.snd 2 = 0 ∧
    godelBeta p.fst p.snd 3 = 12 := by
  obtain ⟨_, hEnc, _, _⟩ := godelBeta_isPRFun_and_sequence_coding
  exact ⟨hEnc [0, 7, 0, 12] ⟨0, by decide⟩,
    hEnc [0, 7, 0, 12] ⟨1, by decide⟩,
    hEnc [0, 7, 0, 12] ⟨2, by decide⟩,
    hEnc [0, 7, 0, 12] ⟨3, by decide⟩⟩

example : IsPRFun 3 (fun x => godelBeta (x 0) (x 1) (x 2)) ∧
    ∃ c d : ℕ, ∀ i < 5, godelBeta c d i = i * i + 1 := by
  obtain ⟨hBetaPR, _, _, hPrefix⟩ := godelBeta_isPRFun_and_sequence_coding
  exact ⟨hBetaPR, hPrefix 5 (fun i => i * i + 1)⟩

example : encodePRCode (.zero 0) = 0 := by decide
example : encodePRCode .succ = 1 := by decide
example : encodePRCode (.proj (1 : Fin 3)) = 57 := by decide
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
  ⟨(decodePRCode_encodePRCode (.zero 0)).left,
   (decodePRCode_encodePRCode (.zero 2)).left,
   (decodePRCode_encodePRCode .succ).left,
   (decodePRCode_encodePRCode (.proj (1 : Fin 3))).left,
   (decodePRCode_encodePRCode (prAckRow 0)).left,
   (decodePRCode_encodePRCode (prAckRow 1)).left,
   (decodePRCode_encodePRCode (prAckRow 2)).left,
   (decodePRCode_encodePRCode (prAckRow 1)).right⟩

example :
    decodePRCode 2 1 = none ∧
    decodePRCode 1 2 = none ∧
    decodePRCode 0 4 = none ∧
    decodePRCode 1 6 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

example : universalEvalPR 1 5 = 6 ∧ universalEvalPR 2 5 = 0 := by decide

example : universalEvalPR (encodePRCode (prAckRow 1)) 5 = 7 := by
  obtain ⟨_, hEval, _, _⟩ := no_isPRFun_universal_eval
  rw [hEval (prAckRow 1) 5]
  decide

example :
    universalEvalPR (encodePRCode (prAckRow 3)) 2 = evalPR (prAckRow 3) (fun _ => 2) ∧
    ¬ IsPRFun 2 (fun x => universalEvalPR (x 0) (x 1)) ∧
    IsPRFun 1 (fun x => (x 0 + x 0) + 1) ∧
    ∀ e : ℕ, ∃ n : ℕ, e + n ≠ (n + n) + 1 := by
  obtain ⟨_, hEval, hNotUniv, hDiag⟩ := no_isPRFun_universal_eval
  obtain ⟨_, _, _, hAdd, _, _, _, _, _, _⟩ := isPRFun_arith_and_ite_closure
  have hSucc : IsPRFun 1 (fun x => x 0 + 1) := ⟨.succ, fun _ => rfl⟩
  obtain ⟨hDiagPR, hEsc⟩ := hDiag (fun a b => a + b) Nat.succ hAdd hSucc
    (fun n => Nat.succ_ne_self n)
  exact ⟨hEval (prAckRow 3) 2, hNotUniv, hDiagPR, hEsc⟩

/-! ### 5. Axiom guards on every public theorem -/

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.isPRFun_arith_and_ite_closure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPRFun_arith_and_ite_closure

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.isPRFun_bounded_ops_and_min_closure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPRFun_bounded_ops_and_min_closure

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.isPRFun_number_theory_and_nthPrime'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPRFun_number_theory_and_nthPrime

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.prCantorPairEquiv_isPRFun_and_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prCantorPairEquiv_isPRFun_and_bounds

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.isPRFun_courseOfValues_recursion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPRFun_courseOfValues_recursion

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ackermannPeter_closed_forms'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ackermannPeter_closed_forms

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ackermannPeter_mono_and_nesting'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ackermannPeter_mono_and_nesting

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ackermannPeter_row_isPRFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ackermannPeter_row_isPRFun

/--
info:
'Cslib.Computability.PrimRecAckermannAndGodelBeta.ackermannPeter_row_and_grzegorczyk_separation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ackermannPeter_row_and_grzegorczyk_separation

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.evalPR_lt_ackermannPeter_sumVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalPR_lt_ackermannPeter_sumVec

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.ackermannPeter_not_isPRFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ackermannPeter_not_isPRFun

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.godelBeta_isPRFun_and_sequence_coding'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms godelBeta_isPRFun_and_sequence_coding

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.decodePRCode_encodePRCode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decodePRCode_encodePRCode

/--
info: 'Cslib.Computability.PrimRecAckermannAndGodelBeta.no_isPRFun_universal_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_isPRFun_universal_eval

end CslibFrontierTests.Foundations.Computability.PrimitiveRecursiveAckermannPeterAndGodelBeta
