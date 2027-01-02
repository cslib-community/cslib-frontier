/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import Init
public import P521Codec.Spec.Params
public import P521Codec.Spec.Field

@[expose] public section

/-!
# Short Weierstrass Curve Definition and Affine Point Membership

Minimal pure-`Init` definitions of `CurveParams`, `P521Curve`, `AffinePoint`,
and the decidable `OnCurve` predicate for NIST P-521 (FIPS 186-5 /
NIST SP 800-186 §3.2.1.5).
-/

namespace NistP521

set_option exponentiation.threshold 1024

/-- Short Weierstrass elliptic curve domain parameters `y^2 ≡ x^3 + a*x + b (mod p)`
    with base point `(gx, gy)`, order `n`, and cofactor `h` (NIST SP 800-186 §3.2.1). -/
structure CurveParams where
  p  : Nat
  a  : Nat
  b  : Nat
  gx : Nat
  gy : Nat
  n  : Nat
  h  : Nat
  deriving Repr, DecidableEq

/-- NIST P-521 (`secp521r1`) curve domain parameters (NIST SP 800-186 §3.2.1.5). -/
def P521Curve : CurveParams := ⟨p521, a521, b521, gx521, gy521, n521, h521⟩

/-- Affine point on a short Weierstrass curve, or the point at infinity `O`. -/
inductive AffinePoint where
  | infinity : AffinePoint
  | affine (x y : Nat) : AffinePoint
  deriving Repr, DecidableEq

/-- Curve membership predicate `OnCurve E P`: either `O` or `(x, y)` with `x, y < p`
    satisfying `y^2 ≡ x^3 + a*x + b (mod p)`. -/
def OnCurve (E : CurveParams) : AffinePoint → Prop
  | .infinity => True
  | .affine x y =>
    x < E.p ∧ y < E.p ∧
    fsqr E.p y = fadd E.p (fadd E.p (fmul E.p (fsqr E.p x) x) (fmul E.p E.a x)) E.b

instance instDecidableOnCurve (E : CurveParams) (P : AffinePoint) : Decidable (OnCurve E P) := by
  cases P with
  | infinity => exact isTrue trivial
  | affine x y => unfold OnCurve; infer_instance

end NistP521
