/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Refresh
public import CslibFrontier.Crypto.Computational.Homomorphic.Circuit.PolyTime
public import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.PPT

/-!
# Uniform polynomial-time homomorphic refresh

Strict PPT encryption and evaluation, together with a uniform polynomial-time generator for
actual decryption circuits, suffice to implement refresh and NAND refresh in strict PPT.
The certificates charge the full encodings of the public key, encrypted secret key, ciphertexts,
and generated circuits. In particular, the NAND augmentation is constructed by a certified
code transformation rather than supplied as an independently assumed efficient operation.

These are computation certificates for Gentry's refresh construction [Gentry2009, Section 2].
They do not establish security or a leveled evaluator. Correctness and fixed output width have
separate hypotheses and are proved in `Homomorphic.Refresh`.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptBits`: encrypt a computed list of bits.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_refresh`: uniform strict PPT refresh.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_refreshNand`: uniform strict PPT NAND refresh.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009]
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Circuits Probability Turing.MultiTapeTM

variable {E : Scheme}
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  (hevaluate : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))
  {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {pk bits : α → List Bool}

include hencrypt

/-- Encrypt all bits of an efficiently computed word, charging repeated copies of the key. -/
@[fun_prop]
theorem isPPTOn_encryptBits
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbits : ComputableInPolyTime bits input encBits) :
    IsPPTOn input (encList encBits) (fun a => E.encryptBits (n a) (pk a) (bits a)) :=
  IsPPTOn.mapMWith (element := encBool) (by ppt) (ComputableInPolyTime.bitsToList.comp hbits)

variable {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))
  {encryptedKey : α → List (List Bool)} {first second : α → List Bool}

include hevaluate hD

/-- Refresh is strict PPT from the base algorithm certificates and uniform decryption-circuit
construction. No refresh algorithm or refresh runtime bound is assumed. -/
@[fun_prop]
theorem isPPTOn_refresh
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hek : ComputableInPolyTime encryptedKey input (encList encBits))
    (hc : ComputableInPolyTime bits input encBits) :
    IsPPTOn input encBits (fun a => refresh D (n a) (pk a) (encryptedKey a) (bits a)) := by
  ppt [refresh]

/-- NAND refresh is strict PPT. The certificate constructs the augmented circuit and charges
both bit-encryption traversals and both copies of the encrypted secret key. -/
@[fun_prop]
theorem isPPTOn_refreshNand
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hek : ComputableInPolyTime encryptedKey input (encList encBits))
    (hfirst : ComputableInPolyTime first input encBits)
    (hsecond : ComputableInPolyTime second input encBits) :
    IsPPTOn input encBits
      (fun a => refreshNand D (n a) (pk a) (encryptedKey a) (first a) (second a)) := by
  have haug : ComputableInPolyTime
      (fun a => (⟨_, augmentNand (D.circuit (n a))⟩ : Σ m, Circuit Boolean.signature m 1))
      input (Boolean.encCircuit 1) := (computableInPolyTime_augmentNand.comp hD).comp hn
  ppt [refreshNand]

end Cslib.Crypto.Homomorphic.Scheme
