/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Eval
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrapping
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Security

/-!
# CKKS Approximate Arithmetic Homomorphic Encryption

Hub module re-exporting the Cheon–Kim–Kim–Song (CKKS) approximate arithmetic Ring-LWE homomorphic
encryption scheme [CheonKimKimSong2017] over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`):

* `CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding`: slot-ordered primitive `2d`-th roots,
  canonical embedding ring homomorphism, cyclic slot rotation (`τ_5`) and conjugation
  (`τ_{2d - 1}`), Parseval scaling isometry, `ℝ`-linear equivalence, and approximate encode/decode
  error bounds (`≤ d / (2 * Δ)`).
* `CslibFrontier.Crypto.Computational.RLWE.CKKS.Eval`: centered lift, symmetric encryption and
  approximate decryption, addition, tensor multiplication + relinearization, modulus rescaling
  via `ZMod.modulusSwitch`, cyclic rotation, and end-to-end leveled circuit approximate evaluation.
* `CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrapping`: diagonal homomorphic linear
  transforms (`diagMatVec`, `diagLinear`), scaled-sine modular reduction, double-angle cosine
  recurrence, and CKKS `EvalMod` bootstrapping modular-reduction error bounds.
* `CslibFrontier.Crypto.Computational.RLWE.CKKS.Security`: concrete and asymptotic
  single-ciphertext, fixed-two-message symmetric eavesdropping indistinguishability from rank-1
  `ModuleLWE` / `DecisionModuleLWEWith` / `DecisionModuleLWE`.
-/
