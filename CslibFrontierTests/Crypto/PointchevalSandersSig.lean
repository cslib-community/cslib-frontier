/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Pointcheval–Sanders signatures: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Computational.PointchevalSandersSig`, with
all three groups `ZMod q` and multiplication as the pairing.

* `ps7` (`q = 7`, `g₂ = 3`) with a key for two messages and a key for one message: completeness
  for every nonzero base, a concrete signature, two-step re-randomization, and the set of accepted
  signatures checked exhaustively against `verify_iff_eq_sign`.
* Signing a committed message: the unblinded reply is the honest signature and is accepted, while
  the reply before unblinding is rejected.
* Negative witnesses. The pair `(0, 0)` satisfies the pairing equation for every message and is
  rejected only by the nonzero-base check. Re-randomizing with `0`, changing a message, and
  verifying under another key all give rejection. With the zero pairing every pair with a nonzero
  base is accepted, so the nondegeneracy hypothesis of `verify_iff_eq_sign` cannot be dropped.
* `unlinkable_ps7`: the hypotheses of `map_rerand_eq_map_rerand` are met by `ps7`, so two
  concrete signatures on the same message have the same distribution after re-randomization.
* `ps11` (`q = 11`, `g₂ = 2`): completeness for every single message and nonzero base.
-/

public section

namespace CslibFrontierTests.Crypto.PointchevalSandersSig

open Cslib.Crypto.PointchevalSandersSig Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### `q = 7` -/

/-- All groups are `ZMod 7`, the pairing is multiplication and `g₂ = 3`. -/
def ps7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- A key for blocks of two messages. -/
def sk2 : SecretKey 7 2 := ⟨2, ![5, 4]⟩

/-- A key for a single message. -/
def sk1 : SecretKey 7 1 := ⟨2, ![5]⟩

/-- A block of two messages; its signing exponent under `sk2` is `2 + 5 * 3 + 4 * 6 = 6`. -/
def msg : Fin 2 → ZMod 7 := ![3, 6]

/-- The signature on `msg` with base `4`. -/
def sig4 : Sig (ZMod 7) := sign sk2 msg (4 : ZMod 7)

example : sk2.exponent msg = 6 ∧ sig4 = ⟨4, 3⟩ := by decide

/-- Completeness for every nonzero base, for two messages and for every single message. -/
example :
    (∀ h : ZMod 7, h ≠ 0 → ps7.Verify (ps7.publicKey sk2) msg (sign sk2 msg h)) ∧
      ∀ m h : ZMod 7, h ≠ 0 → ps7.Verify (ps7.publicKey sk1) ![m] (sign sk1 ![m] h) := by
  decide

/-- Re-randomizing by `3` and then by `5` returns the signature, since `5 * 3 = 1`, and every
nonzero re-randomization is accepted. -/
example :
    rerand (5 : ZMod 7) (rerand (3 : ZMod 7) sig4) = sig4 ∧
      ∀ t : ZMod 7, t ≠ 0 → ps7.Verify (ps7.publicKey sk2) msg (rerand t sig4) := by
  decide

/-- The accepted signatures on `msg`, exhaustively: the pairs `(a, 6 * a)` with `a ≠ 0`. -/
example : ∀ a b : ZMod 7,
    ps7.Verify (ps7.publicKey sk2) msg ⟨a, b⟩ ↔ a ≠ 0 ∧ b = 6 * a := by
  decide

/-! ### Signing a committed message -/

/-- The signer's reply to the commitment to `msg` with randomness `5`, for the generator `2` of
the first group and the signer's scalar `3`. -/
def blindReply : Sig (ZMod 7) :=
  blindSign sk2.x (2 : ZMod 7) 3 (commit (2 : ZMod 7) (fun i => sk2.y i • (2 : ZMod 7)) 5 msg)

/-- Unblinding gives the honest signature with base `3 • 2`, which is accepted; the reply before
unblinding is rejected. -/
example :
    unblind (5 : ZMod 7) blindReply = sign sk2 msg ((3 : ZMod 7) • (2 : ZMod 7)) ∧
      ps7.Verify (ps7.publicKey sk2) msg (unblind (5 : ZMod 7) blindReply) ∧
      ¬ ps7.Verify (ps7.publicKey sk2) msg blindReply := by
  decide

/-! ### Negative witnesses -/

/-- The pair `(0, 0)` satisfies the pairing equation for every message block and is rejected. -/
example : ∀ m₀ m₁ : ZMod 7,
    ps7.pair 0 ((ps7.publicKey sk2).X + ∑ i, ![m₀, m₁] i • (ps7.publicKey sk2).Y i) =
        ps7.pair 0 ps7.g₂ ∧
      ¬ ps7.Verify (ps7.publicKey sk2) ![m₀, m₁] ⟨0, 0⟩ := by
  decide

/-- Re-randomizing with `0`, changing the second message, and verifying under the key of
`⟨3, ![5, 4]⟩` all give rejection. -/
example :
    ¬ ps7.Verify (ps7.publicKey sk2) msg (rerand (0 : ZMod 7) sig4) ∧
      ¬ ps7.Verify (ps7.publicKey sk2) ![3, 5] sig4 ∧
      ¬ ps7.Verify (ps7.publicKey ⟨3, ![5, 4]⟩) msg sig4 := by
  decide

/-- `ps7` with the zero pairing. -/
def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { ps7 with pair := 0 }

/-- With the zero pairing every pair with a nonzero base is accepted, and the pairing is
degenerate at `g₂`. -/
example :
    (∀ a b : ZMod 7, a ≠ 0 → zeroPairing7.Verify (zeroPairing7.publicKey sk2) msg ⟨a, b⟩) ∧
      ¬ ∀ a : ZMod 7, zeroPairing7.pair a zeroPairing7.g₂ = 0 → a = 0 := by
  decide

/-! ### Unlinkability on a concrete instance -/

/-- The signature on `msg` with base `2`. -/
def sig2 : Sig (ZMod 7) := sign sk2 msg (2 : ZMod 7)

/-- `ps7` meets the hypotheses of `map_rerand_eq_map_rerand`: the pairing is nondegenerate at
`g₂` and `1` generates `ZMod 7`. So `sig4` and `sig2`, two different signatures on `msg`, have the
same distribution after re-randomization by a uniform nonzero scalar. -/
theorem unlinkable_ps7 :
    sig4 ≠ sig2 ∧
      (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig4) =
        (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig2) := by
  refine ⟨by decide, ?_⟩
  refine ps7.map_rerand_eq_map_rerand (g₁ := (1 : ZMod 7)) (by decide)
    (fun a => ⟨a, by rw [smul_eq_mul, mul_one]⟩) sk2 msg ?_ ?_
  · exact ps7.verify_sign sk2 msg (by decide)
  · exact ps7.verify_sign sk2 msg (by decide)

/-! ### `q = 11` -/

/-- All groups are `ZMod 11`, the pairing is multiplication and `g₂ = 2`. -/
def ps11 : Params 11 (ZMod 11) (ZMod 11) (ZMod 11) where
  g₂ := 2
  pair := LinearMap.mul (ZMod 11) (ZMod 11)

/-- A key for a single message over `ZMod 11`. -/
def sk11 : SecretKey 11 1 := ⟨7, ![9]⟩

/-- Completeness for every message and every nonzero base, and rejection of a signature on `4`
as a signature on `5`. -/
example :
    (∀ m h : ZMod 11, h ≠ 0 → ps11.Verify (ps11.publicKey sk11) ![m] (sign sk11 ![m] h)) ∧
      ¬ ps11.Verify (ps11.publicKey sk11) ![5] (sign sk11 ![4] (3 : ZMod 11)) := by
  decide

end CslibFrontierTests.Crypto.PointchevalSandersSig
