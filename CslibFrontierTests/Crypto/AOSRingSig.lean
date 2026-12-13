/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.AOSRingSig

/-!
# Tests for CDS-Style and Homogeneous Schnorr AOS Ring Signatures

Executable `decide` tests over `ZMod 7`, `ZMod 11`, and `ZMod 7 × ZMod 7` for
`Cslib.Crypto.Protocols.AOSRingSig`, exercising all three signers of a `3`-key ring for both CDS
additive-challenge and AOS cyclic-chain signatures, negative boundary witnesses (tampered challenge,
wrong secret key, tampered AOS seed `c0`), and CDS/AOS signing on a `ZMod 7 × ZMod 7` ring whose
non-signer member `(0, 1)` lies outside `⟨(1, 0)⟩`.
-/

public section

namespace CslibFrontierTests.Crypto.AOSRingSig

open Cslib Cslib.Crypto.Protocols.AOSRingSig

/-- Toy algebraic hash combining the ring, message, and commitments mod `q`. -/
@[expose] def toyHashCDS (q : ℕ) (ring : Fin 3 → ZMod q) (m : ZMod q)
    (commits : Fin 3 → ZMod q) : ZMod q :=
  m + ∑ i : Fin 3, (i.val + 1 : ℕ) * (ring i + commits i)

/-- Toy algebraic chain hash for `n = 3` AOS cyclic ring signatures. -/
@[expose] def toyHashAOS (q : ℕ) (ring : Fin 3 → ZMod q) (m rElem : ZMod q) : ZMod q :=
  m + rElem + ∑ i : Fin 3, (i.val + 1 : ℕ) * ring i

/-- Concrete `3`-member secret keys over `ZMod 7`. -/
@[expose] def sks7 : Fin 3 → ZMod 7 := ![2, 5, 4]

/-- Concrete `3`-member public key ring over `ZMod 7` with generator `g = 3`. -/
@[expose] def ring7 : Fin 3 → ZMod 7 := fun i => sks7 i • (3 : ZMod 7)

/-- Concrete `3`-member secret keys over `ZMod 11`. -/
@[expose] def sks11 : Fin 3 → ZMod 11 := ![3, 7, 9]

/-- Concrete `3`-member public key ring over `ZMod 11` with generator `g = 2`. -/
@[expose] def ring11 : Fin 3 → ZMod 11 := fun i => sks11 i • (2 : ZMod 11)

/-- Sample simulated challenges for CDS signer `0` over `ZMod 7`. -/
@[expose] def cSimZero7 : {i : Fin 3 // i ≠ 0} → ZMod 7 :=
  fun j => (Fin.val (Subtype.val j) : ZMod 7)

/-- Sample simulated responses for CDS signer `0` over `ZMod 7`. -/
@[expose] def sSimZero7 : {i : Fin 3 // i ≠ 0} → ZMod 7 :=
  fun j => (Fin.val (Subtype.val j) + 2 : ZMod 7)

/-- Sample simulated challenges for any signer `π` over `ZMod 7`. -/
@[expose] def cSim7 (π : Fin 3) : {i : Fin 3 // i ≠ π} → ZMod 7 :=
  fun j => (Fin.val (Subtype.val j) + 1 : ZMod 7)

/-- Sample simulated responses for any signer `π` over `ZMod 7`. -/
@[expose] def sSim7 (π : Fin 3) : {i : Fin 3 // i ≠ π} → ZMod 7 :=
  fun j => (2 * Fin.val (Subtype.val j) + 1 : ZMod 7)

/-- Concrete CDS signature by signer `0` over `ZMod 7`. -/
@[expose] def cdsSig7 : RingSig (ZMod 7) 7 3 :=
  sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 (sks7 0) 4 cSimZero7 sSimZero7

/-- Concrete AOS signature by signer `1` over `ZMod 7`. -/
@[expose] def aosSig7 : CyclicSig 7 3 :=
  aosSign (3 : ZMod 7) (toyHashAOS 7) ring7 5 1 (sks7 1) 4 (sSim7 1)

/-- Concrete CDS signature signed with wrong secret key `6 ≠ sks7 0` over `ZMod 7`. -/
@[expose] def wrongKeySig7 : RingSig (ZMod 7) 7 3 :=
  sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 6 4 cSimZero7 sSimZero7

/-- Generator of the proper subgroup `⟨(1, 0)⟩` in `ZMod 7 × ZMod 7`. -/
@[expose] def g2d : ZMod 7 × ZMod 7 := (1, 0)

/-- Ring over `ZMod 7 × ZMod 7` whose non-signer entry `1` is `(0, 1) ∉ ⟨(1, 0)⟩`. -/
@[expose] def ring2d : Fin 3 → ZMod 7 × ZMod 7 :=
  ![(2 : ZMod 7) • (1, 0), (0, 1), (5 : ZMod 7) • (1, 0)]

/-- Toy algebraic hash over `ZMod 7 × ZMod 7` for CDS ring signatures. -/
@[expose] def toyHashCDS2d (ring : Fin 3 → ZMod 7 × ZMod 7) (m : ZMod 7)
    (commits : Fin 3 → ZMod 7 × ZMod 7) : ZMod 7 :=
  m + ∑ i : Fin 3,
    ((i.val + 1 : ℕ) : ZMod 7) *
      ((match ring i with | (a, b) => a + b) + (match commits i with | (a, b) => a + 2 * b))

/-- Toy algebraic chain hash over `ZMod 7 × ZMod 7` for AOS cyclic ring signatures. -/
@[expose] def toyHashAOS2d (ring : Fin 3 → ZMod 7 × ZMod 7) (m : ZMod 7)
    (pt : ZMod 7 × ZMod 7) : ZMod 7 :=
  m + (match pt with | (a, b) => a + 2 * b) +
    ∑ i : Fin 3, ((i.val + 1 : ℕ) : ZMod 7) * (match ring i with | (a, b) => a + b)

/-- Executable `decide` tests over `ZMod 7`, `ZMod 11`, and `ZMod 7 × ZMod 7`: completeness for
all three signers under both CDS and AOS, negative boundaries (tampered challenge, wrong secret
key, tampered AOS seed `c0`), and CDS/AOS completeness on `ring2d` with `(0, 1) ∉ ⟨g2d⟩`. -/
theorem ringSig_exec_and_boundaries :
    (∀ π : Fin 3, ∀ r : ZMod 7,
      verify (3 : ZMod 7) (toyHashCDS 7) ring7 5
        (sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 π (sks7 π) r (cSim7 π) (sSim7 π))) ∧
    (∀ π : Fin 3, ∀ r : ZMod 7,
      aosVerify (3 : ZMod 7) (toyHashAOS 7) ring7 5
        (aosSign (3 : ZMod 7) (toyHashAOS 7) ring7 5 π (sks7 π) r (sSim7 π))) ∧
    (∀ π : Fin 3,
      aosVerify (2 : ZMod 11) (toyHashAOS 11) ring11 4
        (aosSign (2 : ZMod 11) (toyHashAOS 11) ring11 4 π (sks11 π) 6
          (fun j => (Fin.val (Subtype.val j) + 3 : ZMod 11)))) ∧
    (verify (3 : ZMod 7) (toyHashCDS 7) ring7 5
        { cdsSig7 with chal := fun i => cdsSig7.chal i + if i = 0 then 1 else 0 } ↔
      False) ∧
    (verify (3 : ZMod 7) (toyHashCDS 7) ring7 5 wrongKeySig7 ↔ False) ∧
    (aosVerify (3 : ZMod 7) (toyHashAOS 7) ring7 5
        { aosSig7 with c0 := aosSig7.c0 + 1 } ↔ False) ∧
    (∀ sk : ZMod 7, ring2d 1 ≠ sk • g2d) ∧
    verify g2d toyHashCDS2d ring2d 4
      (sign g2d toyHashCDS2d ring2d 4 0 2 3 cSimZero7 sSimZero7) ∧
    aosVerify g2d toyHashAOS2d ring2d 4
      (aosSign g2d toyHashAOS2d ring2d 4 2 5 3 (sSim7 2)) := by
  decide

end CslibFrontierTests.Crypto.AOSRingSig
