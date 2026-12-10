/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Leveled
public import CslibFrontier.Crypto.Computational.RLWE.BGV.ModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Security

/-!
# BGV Conditional Leveled Evaluation and Fixed-Message Confidentiality

Hub module for conditional leveled-evaluation correctness and fixed-message confidentiality of the
Ring-LWE Brakerski–Gentry–Vaikuntanathan (BGV) operations over `R_q = ℤ_q[X] / (X^d + 1)`, stacked
on `CslibFrontier.Crypto.Computational.RLWE.KeySwitch` and the shared RLWE operations
(`RLWE.CenterLift`, `RLWE.Tensor`, `RLWE.RankOne`):

* `CslibFrontier.Crypto.Computational.RLWE.BGV.Basic`: shared modular-error and integer-error
  symmetric LSB encryption (`encryptMod`, `encrypt`), bounded-noise decryption (`decrypt`,
  `decrypt_correct`, `decrypt_encrypt`), ciphertext addition bounds (`add_correct`),
  multiplication with `t`-scaled relinearization keys (`mulRelin_phase_and_ksNoise_le`,
  `mul_phase_and_noise_le`, `mul_correct`), and Galois key-switching correctness under odd coprime
  indices `Nat.Coprime k d` (`automorphKeySwitch_correct`; the broader odd-index scope belongs to
  the joint security model), all with `2^b - 1` digit bounds.
* `CslibFrontier.Crypto.Computational.RLWE.BGV.ModSwitch`: pure-integer congruent rounding
  (`roundCongruent`) and residue-preserving BGV modulus switching (`modSwitch`) under
  `q' ≡ q [MOD t]` with the noise upper bound `(q' / q) * ‖v‖_∞ + (t / 2) * (1 + d * B_s)`.
* `CslibFrontier.Crypto.Computational.RLWE.BGV.Leveled`: `L`-level modulus-chain parameters
  (`LeveledParams`), level-indexed expressions (`Circuit`), recursive noise tracking
  (`Circuit.noiseBound`), and conditional leveled-evaluation correctness
  (`leveledEval_correct_of_chain`).
* `CslibFrontier.Crypto.Computational.RLWE.BGV.Security`: `Nat.Coprime t q` scaling bijection and
  shared `encryptLaw` reducing concrete and asymptotic single-ciphertext fixed-message
  confidentiality to rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`, concrete four-hop bound
  with evaluation keys, and fixed-message confidentiality with evaluation keys under the explicit
  joint pseudorandomness assumption `CircularSecure` (novel to this library, implying rank-1
  `DecisionModuleLWEWith`).

## Scope

This layer proves conditional leveled-evaluation correctness for an already level-indexed
expression under caller-supplied parameter, key, input, fan-in, and noise-chain hypotheses
(deterministic worst-case `ℓ_∞` bounds on a shared integer secret `s_int`), and single-ciphertext
fixed-message confidentiality comparing one encryption of two preselected messages (chosen
independently of any sampled secret or evaluation keys). It does not construct a BGV parameter or
key-generation family, compact evaluation of a depth-bounded circuit class, adaptive public-key
IND-CPA security (where an adversary inspects a generated public key before choosing its
challenge), sampled-noise decryption failure bounds, or uniform polynomial runtime certificates;
the remaining full-scheme obligations belong to the [packed BFV/BGV roadmap
objective](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## References

Background references for Ring-LWE BGV operations, modulus switching, and circular security:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/
