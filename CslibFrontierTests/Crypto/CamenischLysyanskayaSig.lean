/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Camenisch–Lysyanskaya signatures (Scheme A): checked instances

Non-vacuous concrete evaluations and exact finite-`PMF` unlinkability checks for
`Cslib.Crypto.CamenischLysyanskayaSig` over prime order `ZMod 7` with multiplication as the
bilinear pairing:

1. **Positive prime-order regime (`ZMod 7`):** `DecidableEq` on `Sig (ZMod 7)`, concrete `sign`
   evaluation (`sig4 = ⟨4, 6, 2⟩`, `sig4 ≠ sig2`), universal `Verify` completeness across all
   messages and nonzero bases, `rerand` multiplicative composition and nonzero preservation,
   exhaustive characterization of accepted triples `(a, 5 * a, 4 * a)`, and message binding.
2. **Negative and degenerate boundaries:** `(0, 0, 0)` satisfying both pairing equations yet
   failing `Verify`, rejection of `rerand 0`, tampered message/components, and wrong public key,
   non-binding `sk.x = 0` and `sk.y = 0` secret keys, and `zeroPairing7` violating nondegeneracy and
   accepting `(a, 0, 0)` for every nonzero `a`.
3. **Unlinkability (`unlinkable_cl7`):** `cl7` satisfies nondegeneracy at `g₂` and generation by
   `g₁`, yielding identical uniform re-randomization distributions for `sig4 ≠ sig2`.
-/

public section

namespace CslibFrontierTests.Crypto.CamenischLysyanskayaSig

open Cslib.Crypto.CamenischLysyanskayaSig Cslib.Probability

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive Prime-Order Regime (`ZMod 7`) -/

/-- Pairing parameters over `ZMod 7` with `g₁ = 1`, `g₂ = 3`, and multiplication as pairing. -/
@[expose] def cl7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete secret key `(2, 5)` over `ZMod 7`. -/
@[expose] def sk7 : SecretKey 7 := ⟨2, 5⟩

/-- Honest signature on `m = 3` with base `a = 4`. -/
@[expose] def sig4 : Sig (ZMod 7) := sign sk7 3 (4 : ZMod 7)

/-- Distinct honest signature on `m = 3` with base `a = 2`. -/
@[expose] def sig2 : Sig (ZMod 7) := sign sk7 3 (2 : ZMod 7)

/-- Concrete `sign` outputs (`DecidableEq` on `Sig`) and `Verify` completeness across all
messages and nonzero bases. -/
example :
    sig4 = ⟨4, 6, 2⟩ ∧ sig2 = ⟨2, 3, 1⟩ ∧ sig4 ≠ sig2 ∧
      ∀ m a : ZMod 7, a ≠ 0 → cl7.Verify (cl7.publicKey sk7) m (sign sk7 m a) := by
  decide

/-- Re-randomization matches scaling `a`, composes multiplicatively (`5 * 3 = 1` in `ZMod 7`),
and preserves acceptance for all nonzero scalars. -/
example :
    rerand (3 : ZMod 7) sig4 = sign sk7 3 ((3 : ZMod 7) • 4) ∧
      rerand (5 : ZMod 7) (rerand (3 : ZMod 7) sig4) = sig4 ∧
      ∀ t : ZMod 7, t ≠ 0 → cl7.Verify (cl7.publicKey sk7) 3 (rerand t sig4) := by
  decide

/-- Exhaustive characterization of accepted signatures on `m = 3` and message binding. -/
example :
    (∀ a b c : ZMod 7,
        cl7.Verify (cl7.publicKey sk7) 3 ⟨a, b, c⟩ ↔ a ≠ 0 ∧ b = 5 * a ∧ c = 4 * a) ∧
      (∀ m' : ZMod 7, cl7.Verify (cl7.publicKey sk7) m' sig4 → m' = 3) := by
  decide

/-! ### 2. Negative and Degenerate Boundaries -/

/-- The all-zero triple `(0, 0, 0)` satisfies both pairing equations for every message `m` yet
fails `Verify`. -/
example :
    ∀ m : ZMod 7,
      cl7.pair 0 (cl7.publicKey sk7).Y = cl7.pair 0 cl7.g₂ ∧
        cl7.pair (0 + m • 0) (cl7.publicKey sk7).X = cl7.pair 0 cl7.g₂ ∧
        ¬ cl7.Verify (cl7.publicKey sk7) m ⟨0, 0, 0⟩ := by
  decide

/-- `rerand 0`, tampered message `4`, tampered `b`/`c` components, wrong key `⟨3, 5⟩`, and
non-binding `x = 0` / `y = 0` boundaries. -/
example :
    ¬ cl7.Verify (cl7.publicKey sk7) 3 (rerand (0 : ZMod 7) sig4) ∧
      ¬ cl7.Verify (cl7.publicKey sk7) 4 sig4 ∧
      ¬ cl7.Verify (cl7.publicKey sk7) 3 ⟨4, 5, 2⟩ ∧
      ¬ cl7.Verify (cl7.publicKey sk7) 3 ⟨4, 6, 3⟩ ∧
      ¬ cl7.Verify (cl7.publicKey ⟨3, 5⟩) 3 sig4 ∧
      ¬ (∀ m' : ZMod 7,
          cl7.Verify (cl7.publicKey ⟨0, 5⟩) m' (sign (⟨0, 5⟩ : SecretKey 7) 3 4) → m' = 3) ∧
      ¬ (∀ m' : ZMod 7,
          cl7.Verify (cl7.publicKey ⟨2, 0⟩) m' (sign (⟨2, 0⟩ : SecretKey 7) 3 4) → m' = 3) := by
  decide

/-- `cl7` with the zero pairing. -/
private def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { cl7 with pair := 0 }

/-- With the zero pairing, nondegeneracy at `g₂` fails and `(a, 0, 0)` is accepted for every
message and every nonzero `a`. -/
example :
    (∀ m a : ZMod 7, a ≠ 0 →
        zeroPairing7.Verify (zeroPairing7.publicKey sk7) m ⟨a, 0, 0⟩) ∧
      ¬ (∀ u : ZMod 7, zeroPairing7.pair u zeroPairing7.g₂ = 0 → u = 0) := by
  decide

/-! ### 3. Unlinkability Witness on `ZMod 7` -/

/-- `sig4 ≠ sig2` are two distinct accepted signatures on `m = 3` whose uniform `(ZMod 7)ˣ`
re-randomization distributions are identical. -/
theorem unlinkable_cl7 :
    sig4 ≠ sig2 ∧
      (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig4) =
        (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig2) := by
  refine ⟨by decide, ?_⟩
  refine cl7.map_rerand_eq_map_rerand (by decide)
    (fun u => ⟨u, by dsimp only [cl7]; rw [smul_eq_mul, mul_one]⟩) sk7 3 ?_ ?_
  · exact cl7.verify_sign sk7 3 (by decide)
  · exact cl7.verify_sign sk7 3 (by decide)

end CslibFrontierTests.Crypto.CamenischLysyanskayaSig
