/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Eval
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Security

/-!
# BFV Scale-Invariant Ring-LWE Fully Homomorphic Encryption

Root module re-exporting the Brakerski–Fan–Vercauteren (BFV) scale-invariant RLWE FHE development:

* `CslibFrontier.Crypto.Computational.RLWE.BFV.Basic`: MSB scaling (`delta`), coefficient
  lifts, symmetric encryption, `ZMod.modulusSwitch`-based decryption correctness, and homomorphic
  addition with wrap-around noise bounds.
* `CslibFrontier.Crypto.Computational.RLWE.BFV.Eval`: degree-2 `QuadCiphertext`, rounded integer
  tensor multiplication, unscaled relinearization, closed-form multiplication noise bounds, and
  Galois automorphism key-switching.
* `CslibFrontier.Crypto.Computational.RLWE.BFV.Security`: concrete and asymptotic single-ciphertext
  symmetric indistinguishability from rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE` (without
  coprimality between `t` and `q`) and explicit relinearization circular security
  (`CircularSecure`).
-/
