/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Hybrid
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.PolyTime
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Native runtime of encrypted-key chain hybrids

The actual hybrid samplers charge every public and private key supplied as input, every bit
encryption, and their full nested output. Counters are unary. These certificates require only
the native key-generation and encryption certificates, with no correctness, fixed-width or
security assumptions.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptZeroKeyLinks`: encrypt zero words of the
  supplied secret keys' actual lengths.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptKeyLinksHybrid`: sample the real prefix and
  zero suffix.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_publicKeyChainHybrid`: generate keys and return only
  the public keys and hybrid links.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_encryptKeyLinkHybrid`: refine the boundary link
  one bit at a time while sampling both surrounding link segments.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_spliceEncryptedKeyLink`: insert a supplied ciphertext
  into the boundary link while sampling the surrounding bits and links.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2][Gentry2009]
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM

variable {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {α : Type} {input : α ↪ List Bool} {n depth cut : α → ℕ}
  {keys : α → List (List Bool × List Bool)}

include hencrypt

/-- Encrypt every zero link, using the actual length of each supplied secret key. -/
@[fun_prop]
theorem isPPTOn_encryptZeroKeyLinks
    (hn : ComputableInPolyTime n input encUnary)
    (hkeys : ComputableInPolyTime keys input encKeyChainKeys) :
    IsPPTOn input encKeyChainLinks (fun a => E.encryptZeroKeyLinks (n a) (keys a)) := by
  ppt [encryptZeroKeyLinks]

/-- Sample the actual real-prefix/zero-suffix hybrid for every unary boundary, including
boundaries beyond the supplied list. -/
@[fun_prop]
theorem isPPTOn_encryptKeyLinksHybrid
    (hn : ComputableInPolyTime n input encUnary)
    (hcut : ComputableInPolyTime cut input encUnary)
    (hkeys : ComputableInPolyTime keys input encKeyChainKeys) :
    IsPPTOn input encKeyChainLinks (fun a => E.encryptKeyLinksHybrid (n a) (cut a) (keys a)) := by
  ppt [encryptKeyLinksHybrid]

include hkeyGen in
/-- Generate independent keys and hybrid links, charging the full public artifact. -/
@[fun_prop]
theorem isPPTOn_publicKeyChainHybrid
    (hn : ComputableInPolyTime n input encUnary)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcut : ComputableInPolyTime cut input encUnary) :
    IsPPTOn input (encProd (encList encBits) encKeyChainLinks)
      (fun a => E.publicKeyChainHybrid (n a) (depth a) (cut a)) := by
  ppt [publicKeyChainHybrid]

/-- Refine one link's plaintext while sampling the real prefix and zero suffix. -/
@[fun_prop]
theorem isPPTOn_encryptKeyLinkHybrid
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbefore : ComputableInPolyTime before input encKeyChainKeys)
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hafter : ComputableInPolyTime after input encKeyChainKeys)
    (hcut : ComputableInPolyTime cut input encUnary) :
    IsPPTOn input encKeyChainLinks
      (fun a => E.encryptKeyLinkHybrid (n a) (before a) (predecessor a) (next a)
        (after a) (cut a)) := by
  ppt [encryptKeyLinkHybrid]

/-- Insert the full challenge ciphertext into the actual boundary-link simulation. -/
@[fun_prop]
theorem isPPTOn_spliceEncryptedKeyLink
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool} {challenge : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbefore : ComputableInPolyTime before input encKeyChainKeys)
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hafter : ComputableInPolyTime after input encKeyChainKeys)
    (hcut : ComputableInPolyTime cut input encUnary)
    (hchallenge : ComputableInPolyTime challenge input encBits) :
    IsPPTOn input encKeyChainLinks
      (fun a => E.spliceEncryptedKeyLink (n a) (before a) (predecessor a) (next a)
        (after a) (cut a) (challenge a)) := by
  ppt [spliceEncryptedKeyLink]

end Cslib.Crypto.Homomorphic.Scheme
