/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.LinkableRingSig

/-!
# LSAG Linkable Ring Signatures: Concrete Executable and Boundary Tests

Executable `decide` tests for `Cslib.Crypto.Protocols.LinkableRingSig` over `ZMod 7` (`g = 1`,
`h = 3`, secret keys `2, 4, 5`) with three-member rings and the linear hash
`H ring I m L R = 2 * L + 3 * R + I + m + 1`:

* completeness for every signer position and every nonce, with key image `sk • h`;
* linking of two signatures by one key across different rings, positions, and nonces, and no
  linking for distinct keys;
* rejection of a tampered key image and of a tampered response;
* boundary: `h = 0` links distinct signers.
-/

public section

namespace CslibFrontierTests.Crypto.LinkableRingSig

open Cslib.Crypto.Protocols.LinkableRingSig

/-- A linear test hash `2 * L + 3 * R + I + m + 1` that ignores the ring. -/
@[expose] def hash {q : ℕ} (_ring : Fin 3 → ZMod q) (I m L R : ZMod q) : ZMod q :=
  2 * L + 3 * R + I + m + 1

/-- Secret keys `2, 4, 5` over `ZMod 7`. -/
@[expose] def sk7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 4
  | 2 => 5

/-- The ring `sk7 i • 1` over `ZMod 7`. -/
@[expose] def ring7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 4
  | 2 => 5

/-- A second ring over `ZMod 7` containing the key `4` at position `2`. -/
@[expose] def ring7' : Fin 3 → ZMod 7
  | 0 => 6
  | 1 => 1
  | 2 => 4

/-- Responses at the non-signer positions. -/
@[expose] def resp7 : Fin 3 → ZMod 7
  | 0 => 3
  | 1 => 6
  | 2 => 1

/-- The honest signature of position `1` (key `4`) over `ZMod 7` with nonce `2` on message `5`. -/
@[expose] def sig7 : Signature (ZMod 7) 7 3 :=
  sign (1 : ZMod 7) 3 hash ring7 5 1 4 2 resp7

/-- Completeness over `ZMod 7` for every signer position and every nonce, with the key image
`sk • h`. -/
theorem completeness_decide :
    (∀ π : Fin 3, ∀ u : ZMod 7,
      verify (1 : ZMod 7) 3 hash ring7 5 (sign (1 : ZMod 7) 3 hash ring7 5 π (sk7 π) u resp7)) ∧
    sig7.keyImage = 5 := by
  decide

/-- Linking: the key `4` signs on two rings at different positions with different nonces and
messages, and the signatures link; signatures by the keys `4` and `2` do not link. -/
theorem link_decide :
    link sig7 (sign (1 : ZMod 7) 3 hash ring7' 0 2 4 6 (fun _ => 0)) ∧
    verify (1 : ZMod 7) 3 hash ring7' 0 (sign (1 : ZMod 7) 3 hash ring7' 0 2 4 6 (fun _ => 0)) ∧
    ¬ link sig7 (sign (1 : ZMod 7) 3 hash ring7 5 0 2 2 resp7) := by
  decide

/-- Tampering with the key image or with one response makes `sig7` fail verification. -/
theorem tamper_decide :
    verify (1 : ZMod 7) 3 hash ring7 5 sig7 ∧
    ¬ verify (1 : ZMod 7) 3 hash ring7 5 ⟨sig7.keyImage + 1, sig7.c0, sig7.resp⟩ ∧
    ¬ verify (1 : ZMod 7) 3 hash ring7 5
      ⟨sig7.keyImage, sig7.c0, Function.update sig7.resp 0 (sig7.resp 0 + 1)⟩ := by
  decide

/-- Boundary: with `h = 0`, the distinct keys `4` and `2` give linked signatures. -/
theorem boundaries_decide :
    link (sign (1 : ZMod 7) 0 hash ring7 5 1 4 2 resp7)
      (sign (1 : ZMod 7) 0 hash ring7 5 0 2 3 resp7) := by
  decide

end CslibFrontierTests.Crypto.LinkableRingSig
