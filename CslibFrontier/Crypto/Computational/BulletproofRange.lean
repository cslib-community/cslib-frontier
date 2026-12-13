/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Protocols.BulletproofRange

/-!
# Bulletproofs range proofs for Pedersen commitments over a prime-order group family

For a `PrimeOrderGroupFamily` `F`, a group description `d`, and a commitment key `h ≠ 0`, the
range proof of `Cslib.Crypto.Protocols.BulletproofRange` with value generator `F.generator d` and
blinding generator `h` proves that the Pedersen commitment `F.pedersenCommit d h v γ` hides a value
`v < 2 ^ (2 ^ k)`. Because `h ≠ 0` in a group of prime order, `c ↦ c • h` is a bijection, so the
honest proofs are distributed exactly as the simulator's output.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.realPMF_eq_simPMF_pedersenCommit`: exact-`PMF` special
  honest-verifier zero-knowledge distribution equality of the range proof for Pedersen
  commitments (without a PPT simulator efficiency bound).

## References

* [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More*][BunzBootleBonehPoelstraWuilleMaxwell2018]
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991]
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Protocols.BulletproofRange

variable (F : PrimeOrderGroupFamily)

/-- **Perfect special honest-verifier zero knowledge for Pedersen commitments**: for a commitment
key `h ≠ 0`, every value `v < 2 ^ (2 ^ k)`, blinding `γ`, and challenges `ch`, the honest range
proofs for `F.pedersenCommit d h v γ` under uniform prover coins are distributed exactly as the
simulator's output on the commitment and challenges alone. -/
theorem realPMF_eq_simPMF_pedersenCommit (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) {k : ℕ}
    (gVec hVec : Fin (2 ^ k) → F.Carrier d) (u : F.Carrier d) {v : ℕ} (hv : v < 2 ^ 2 ^ k)
    (γ : ZMod (F.order d)) (ch : Challenges (ZMod (F.order d)) k) :
    realPMF ⟨F.generator d, h, gVec, hVec, u⟩ v γ ch =
      simPMF ⟨F.generator d, h, gVec, hVec, u⟩ (F.pedersenCommit d h v γ) ch := by
  obtain ⟨α, rfl⟩ := F.smul_generator_surjective d h
  have hα : α ≠ 0 := by
    rintro rfl
    exact hh (zero_smul _ _)
  have hgen : Function.Bijective fun c : ZMod (F.order d) => c • α • F.generator d := by
    simpa only [Function.comp_def, smul_smul] using
      (F.smul_generator_bijective d).comp (mulRight_bijective₀ α hα)
  exact realPMF_eq_simPMF _ hgen hv γ ch

end Cslib.Crypto.PrimeOrderGroupFamily
