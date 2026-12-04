/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.BlumGoldwasser.Security
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Blum–Goldwasser word-level encryption and IND-CPA security

Concrete arithmetic checks (`N = 21 = 3 * 7` and `N = 77 = 7 * 11`) exercise `bgStream`,
`decryptNat`, and `validMessages`. A concrete constant Blum-modulus generator and a concrete
uniform strict-PPT word adversary witness nonvacuity of the efficiency, correctness,
Goldreich–Levin hard-core bit, and IND-CPA security theorems under `RabinOneWay`, `FactoringHard`,
and `QuadraticResiduosityHard`.
-/

namespace CslibFrontierTests.Crypto.BlumGoldwasserSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BlumGoldwasser Encryption
open Turing.MultiTapeTM

/-! ### Concrete Blum-modulus arithmetic and stream round-trip -/

/-- The Blum modulus `21 = 3 * 7`. -/
def d21 : BlumDesc where
  p := 3
  q := 7
  hp := by norm_num
  hq := by norm_num
  hp3 := by decide
  hq3 := by decide
  hpq := by decide

/-- The Blum modulus `77 = 7 * 11`. -/
def d77 : BlumDesc where
  p := 7
  q := 11
  hp := by norm_num
  hq := by norm_num
  hp3 := by decide
  hq3 := by decide
  hpq := by decide

example : d21.modulus = 21 := rfl
example : d77.modulus = 77 := rfl

/-- Multi-bit Blum–Goldwasser stream encryption and decryption round-trip for `N = 21 = 3 * 7`. -/
example :
    let mask := [true, false, true, false, true]
    let m := [true, false, true, true]
    let res := bgStream 21 mask (powMod 21 2 2) m
    decryptNat 3 7 mask res.1 res.2 = m := by
  decide

/-- Empty-message round-trip for `N = 21 = 3 * 7`. -/
example :
    let mask := [true, false, true, false, true]
    let res := bgStream 21 mask (powMod 21 5 2) []
    decryptNat 3 7 mask res.1 res.2 = [] := by
  decide

/-- Multi-bit Blum–Goldwasser stream round-trip for `N = 77 = 7 * 11`. -/
example :
    let mask := [true, true, false, true, false, false, true]
    let m := [false, true, true]
    let res := bgStream 77 mask (powMod 77 3 2) m
    decryptNat 7 11 mask res.1 res.2 = m := by
  decide

/-- Admissibility predicate `validMessages 4` accepts 4-bit pairs and rejects mismatched lengths. -/
example : validMessages 4 1 (encNat 21) [true, false, true, false] [false, true, false, true] =
    true := by
  decide

example : validMessages 4 1 (encNat 21) [true, false, true] [false, true, false, true] =
    false := by
  decide

/-! ### Nonvacuity of efficiency, correctness, and reduction certificates -/

/-- Constant Blum-modulus generator always outputting `d21`. -/
noncomputable def constGen : ℕ → ProbComp BlumDesc := fun _ => pure d21

/-- The constant Blum-modulus generator is uniform strict PPT. -/
theorem isPPTOn_constGen : IsPPTOn encUnary encBlumDesc constGen :=
  (ComputableInPolyTime.const d21).isPPTOn

/-- Key generation over `constGen` is uniform strict PPT. -/
example : IsPPTOn encUnary (encProd encBits encBits) (keyGen constGen) :=
  isPPTOn_keyGen isPPTOn_constGen

/-- Encryption is uniform strict PPT. -/
example : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
    (fun ⟨n, pk, m⟩ => encrypt n pk m) :=
  isPPTOn_encrypt

/-- Decryption is deterministic polynomial time. -/
example : ComputableInPolyTime (fun p : List Bool × List Bool => decrypt p.1 p.2)
    (encProd encBits encBits) encBits :=
  computableInPolyTime_decrypt

/-- The key pair `(encNat 21, encProd encNat encNat (3, 7))` is in the support of `keyGen`. -/
theorem mem_support_keyGen_constGen (n : ℕ) :
    (encNat 21, encProd encNat encNat (3, 7)) ∈
      (ProbComp.eval (keyGen constGen n)).support := by
  simp only [keyGen, constGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.support_pure, Set.mem_singleton_iff]
  rfl

/-- Every encryption of a multi-bit message under `N = 21` decrypts back to the message. -/
example (n : ℕ) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat 21) [true, false, true, true])).support) :
    decrypt (encProd encNat encNat (3, 7)) ct = [true, false, true, true] :=
  decrypt_encrypt (gen := constGen) (keys := (encNat 21, encProd encNat encNat (3, 7)))
    (mem_support_keyGen_constGen n) [true, false, true, true] hct

/-- Concrete uniform strict-PPT word adversary choosing two 4-bit messages. -/
noncomputable def constAdversary : WordAdversary where
  choose := fun _ _ => pure (([true, false, true, false], [false, true, false, true]), [])
  guess := fun _ _ _ => pure true

/-- `constAdversary` is uniform strict PPT. -/
theorem isPPT_constAdversary : constAdversary.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := (ComputableInPolyTime.const true).isPPTOn

/-- The hybrid-step Rabin parity predictor for `constAdversary` is uniform strict PPT. -/
example : IsPPTOn encRabinPredictorInput encBool
    (fun input => bgStepPredictor 4 0 constAdversary false input.1 input.2) :=
  isPPTOn_bgStepPredictor 4 0 isPPT_constAdversary false

/-- The Goldreich–Levin Rabin inverter for a trivial deterministic evaluator is uniform strict
PPT. -/
example : IsPPTOn encModulusChallengeInput encNat
    (fun input => rabinGLInverter (fun _ _ => false) 1 1 2 input.1 input.2) :=
  isPPTOn_rabinGLInverter (ComputableInPolyTime.const false) 1 1 2

/-- Instantiating the IND-CPA security theorems under `RabinOneWay`, `FactoringHard`, and
`QuadraticResiduosityHard`. -/
example (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hRabin : RabinOneWay fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  RabinOneWay.indcpaOn_blumGoldwasser k hsize hRabin

example (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hFac : FactoringHard fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  FactoringHard.indcpaOn_blumGoldwasser k hsize hFac

example (k : ℕ) (setup : ℕ → PMF ModulusDesc) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard setup)
    (hmod : ∀ n, (setup n).map ModulusDesc.modulus = (ProbComp.eval (gen n)).map BlumDesc.modulus) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  QuadraticResiduosityHard.indcpaOn_blumGoldwasser k hsize hQR hmod

/-! ### Axiom hygiene checks -/

/-- info: 'Cslib.Crypto.BlumGoldwasser.decrypt_encrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.decrypt_encrypt

/-- info: 'Cslib.Crypto.BlumGoldwasser.isPPTOn_keyGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.isPPTOn_keyGen

/-- info: 'Cslib.Crypto.BlumGoldwasser.isPPTOn_encrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.isPPTOn_encrypt

/-- info: 'Cslib.Crypto.BlumGoldwasser.computableInPolyTime_decrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.computableInPolyTime_decrypt

/-- info: 'Cslib.Crypto.BlumGoldwasser.isPPTOn_rabinGLInverter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.isPPTOn_rabinGLInverter

/--
info: 'Cslib.Crypto.BlumGoldwasser.RabinOneWay.negligible_rabinParityGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.RabinOneWay.negligible_rabinParityGame

/-- info: 'Cslib.Crypto.BlumGoldwasser.isPPTOn_bgStepPredictor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.isPPTOn_bgStepPredictor

/--
info: 'Cslib.Crypto.BlumGoldwasser.RabinOneWay.indcpaOn_blumGoldwasser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.RabinOneWay.indcpaOn_blumGoldwasser

/--
info: 'Cslib.Crypto.BlumGoldwasser.FactoringHard.indcpaOn_blumGoldwasser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.FactoringHard.indcpaOn_blumGoldwasser

/--
info: 'Cslib.Crypto.BlumGoldwasser.QuadraticResiduosityHard.indcpaOn_blumGoldwasser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Crypto.BlumGoldwasser.QuadraticResiduosityHard.indcpaOn_blumGoldwasser

end CslibFrontierTests.Crypto.BlumGoldwasserSecurity
