/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.PublicOperations
public import CslibFrontier.Crypto.Computational.PedersenCommitment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Public-operation certificates for Pedersen commitments

`PrimeOrderGroupFamily.pedersenPublicOperations` certifies deterministic commitment evaluation
on supplied randomness and verification using exactly the public key bytes of `pedersenScheme`.
It reuses `encodePedersenCommit`, the encoded verifier `encodePedersenVerify` and their
polynomial-time certificates from `CslibFrontier.Crypto.Computational.PedersenCommitment`. The
randomness law at security parameter `n` is the canonical binary encoding of a `sampleExp n`
draw; the exact map equation recovers `pedersenScheme.commitDist n` (`pedersenCommitProb`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenPublicOperations`: efficient public deterministic
  operations matching the fair-coin randomness law of `pedersenScheme`.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Deterministic Pedersen commitment evaluation and verification from `pedersenScheme.encodeKey`,
with the randomness law at parameter `n` given by the canonical bits of `F.sampleExp n k.desc`. -/
noncomputable def pedersenPublicOperations : F.pedersenScheme.PublicOperations where
  commit k m coins :=
    (F.encodePedersenCommit (k.desc, F.encode k.desc k.element, ofBits m, ofBits coins), coins)
  randomness n k := (ProbComp.eval (F.sampleExp n k.desc)).map Nat.bits
  map_commit n k m := by
    simp only [pedersenScheme, pedersenCommitProb, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_comp, Function.comp_def, ofBits_bits]
    rfl
  commit_polyTime := by
    dsimp only [pedersenScheme]
    have hcommit := F.computableInPolyTime_encodePedersenCommit
    fun_prop
  verify_polyTime := by
    have hv : ComputableInPolyTime
        (fun p : F.PedersenKey × List Bool × List Bool × List Bool =>
          F.encodePedersenVerify ((p.1.desc, F.encode p.1.desc p.1.element), p.2))
        (encProd F.pedersenScheme.encodeKey
          (encProd encBits (encProd encBits encBits))) encBool := by
      dsimp only [pedersenScheme]
      have hverify := F.computableInPolyTime_encodePedersenVerify
      fun_prop
    convert hv using 1
    funext ⟨⟨d, h⟩, m, c, o⟩
    exact (F.encodePedersenVerify_encode d h m c o).symm

end Cslib.Crypto.PrimeOrderGroupFamily
