/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import Init

@[expose] public section

/-!
# NIST P-521 (secp521r1) Domain Parameters

Authoritative sources:
* NIST SP 800-186 (February 2023): Recommendations for Discrete Logarithm-based
  Cryptography: Elliptic Curve Domain Parameters, §3.2.1.5 (Curve P-521)
* FIPS 186-5: Digital Signature Standard (DSS)
* SEC 1: Elliptic Curve Cryptography, Version 2.0, §§2.3.3–2.3.4
* SEC 2: Recommended Elliptic Curve Domain Parameters, Version 2.0, §2.6.1 (`secp521r1`)
-/

namespace NistP521

set_option exponentiation.threshold 1024

/-- NIST P-521 Mersenne prime modulus `p = 2^521 - 1` (NIST SP 800-186 §3.2.1.5). -/
def p521 : Nat :=
  2 ^ 521 - 1

/-- Curve coefficient `a = p - 3` for NIST P-521 (NIST SP 800-186 §3.2.1.5). -/
def a521 : Nat :=
  p521 - 3

/-- Curve coefficient `b` for NIST P-521 (NIST SP 800-186 §3.2.1.5). -/
def b521 : Nat :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Base point x-coordinate `Gx` for NIST P-521 (NIST SP 800-186 §3.2.1.5). -/
def gx521 : Nat :=
  0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66

/-- Base point y-coordinate `Gy` for NIST P-521 (NIST SP 800-186 §3.2.1.5). -/
def gy521 : Nat :=
  0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650

/-- Base point order `n` for NIST P-521 (NIST SP 800-186 §3.2.1.5). -/
def n521 : Nat :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- Cofactor `h = 1` for NIST P-521 (NIST SP 800-186 §3.2.1.5). -/
def h521 : Nat := 1

theorem p521_pos : 0 < p521 := by decide
theorem b521_lt_p521 : b521 < p521 := by decide

end NistP521
