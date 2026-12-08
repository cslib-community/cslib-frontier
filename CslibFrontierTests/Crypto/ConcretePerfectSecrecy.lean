/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Concrete

/-!
# Concrete Game Clients and Finite Witnesses for Perfect Secrecy

End-to-end finite instantiations and regression checks for
`CslibFrontier.Crypto.Protocols.PerfectSecrecy.Concrete`: zero-advantage `BitVec` and `ZMod 3`
one-time pads, equal-length variable-length OTP, plus length-leakage (`1 / 2` budget) and
`|K| = 2 < |M| = 3` Shannon key-shortage (`1 / 3` budget) refutations.
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePerfectSecrecy

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Cipher
open Cslib.Crypto.Protocols.PerfectSecrecy
open scoped ENNReal NNReal

/-- Zero-error `otpCipher` instantiation for 2-bit messages under arbitrary `Within`. -/
theorem otpCipher_twoBit_zero_error {σ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (BitVec 2)) (BitVec 2) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun _ => otpCipher 2)
        (fun _ => ProbComp.uniform (BitVec 2)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (fun _ => otpCipher 2)
        (fun _ => ProbComp.uniform (BitVec 2)) (fun _ _ _ => true) true)
      Within (fun _ _ => 0) :=
  otpCipher_indistinguishableWithin (fun _ => 2) (fun _ _ _ => true) Within

/-- Zero-error additive OTP instantiation over `ZMod 3`. -/
theorem additiveOTP_zmod3_zero_error {σ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (ZMod 3)) (ZMod 3) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun _ => additiveOTPCipher (ZMod 3))
        (fun _ => ProbComp.uniform (ZMod 3)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (fun _ => additiveOTPCipher (ZMod 3))
        (fun _ => ProbComp.uniform (ZMod 3)) (fun _ _ _ => true) true)
      Within (fun _ _ => 0) :=
  additiveOTPCipher_indistinguishableWithin (G := fun _ => ZMod 3) (fun _ _ _ => true) Within

/-- Equal-length admissibility gives zero concrete error for `variableLengthOTPCipher 2`. -/
theorem variableLengthOTP_equalLen_two_zero_error {σ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, TwoStage Unit
      (MessagePair {w : List Bool // w.length ≤ 2})
      {w : List Bool // w.length ≤ 2} Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2))
        (fun _ m₀ m₁ => decide (m₀.val.length = m₁.val.length)) false)
      (oneTimeCipherGame (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2))
        (fun _ m₀ m₁ => decide (m₀.val.length = m₁.val.length)) true)
      Within (fun _ _ => 0) :=
  variableLengthOTPCipher_equalLen_indistinguishableWithin (fun _ => 2) Within

/-- Dropping equal-length admissibility in `variableLengthOTPCipher 2` refutes the concrete
advantage budget `1 / 2`. -/
theorem variableLengthOTP_unequalLen_two_breaks_half :
    ¬ Game.IndistinguishableWithin
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2)) (fun _ _ _ => true) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  not_variableLengthOTPCipher_indistinguishableWithin_lt (fun _ => 2) (fun _ => by decide)
    (fun _ _ _ => true) (fun _ _ _ => True) (fun _ _ => 1 / 2) 0 () rfl trivial
    (by norm_num)

/-- Keyed shift encryption over `ZMod 3` using a 1-bit key (`Fin 2`). -/
private def shortKeyEnc (k : Fin 2) (m : ZMod 3) : ZMod 3 :=
  m + (k.val : ZMod 3)

/-- Corresponding decryption over `ZMod 3` using a 1-bit key (`Fin 2`). -/
private def shortKeyDec (k : Fin 2) (c : ZMod 3) : ZMod 3 :=
  c - (k.val : ZMod 3)

/-- Concrete Shannon key-space shortage (`|Fin 2| < |ZMod 3|`): the 2-key cipher over
3-element messages refutes the concrete advantage budget `1 / 3`. -/
private theorem keyShortage_fin2_zmod3_breaks_third :
    ¬ Game.IndistinguishableWithin
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => Cipher.ofPure shortKeyEnc shortKeyDec)
        (fun _ => ProbComp.uniform (Fin 2)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => Cipher.ofPure shortKeyEnc shortKeyDec)
        (fun _ => ProbComp.uniform (Fin 2)) (fun _ _ _ => true) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 3) :=
  not_keyShortage_indistinguishableWithin_lt
    (fun _ => shortKeyEnc) (fun _ => shortKeyDec)
    (fun _ k m => by simp [shortKeyEnc, shortKeyDec])
    (fun _ => ProbComp.uniform (Fin 2)) (fun _ _ _ => true)
    (fun _ _ _ => True) (fun _ _ => 1 / 3) 0 ()
    (by decide) (0 : ZMod 3) (fun _ => ⟨fun _ => pure (⟨0, 0⟩, ()), fun _ _ => pure false⟩)
    (fun _ _ => rfl) (fun _ _ => trivial)
    (by rw [Fintype.card_fin]; norm_num)

end CslibFrontierTests.Crypto.ConcretePerfectSecrecy
