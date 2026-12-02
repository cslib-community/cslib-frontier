/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.LinkableRingSig
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# LSAG Linkable Ring Signatures: Concrete Executable and Boundary Tests

Executable `decide` and `PMF` tests for `Cslib.Crypto.Protocols.LinkableRingSig` over `ZMod 7`
(`g = 1`, `h = 3`, secret keys `2, 4, 5`) with three-member rings and the linear hash
`H ring I m L R = 2 * L + 3 * R + I + m + 1`:

* completeness for every signer position and every nonce, with key image `sk • h`;
* linking of two signatures by one key across different rings, positions, and nonces, and no
  linking for distinct keys;
* rejection of a tampered key image and of a tampered response;
* dual-base extraction from a concrete fork, non-slanderability, and linkability soundness;
* the step-level simulation law, and its failure when the simulated key is not `sk • g`;
* boundaries: `h = 0` links distinct signers, and `g = 0` maps every secret key to `0`.
-/

public section

namespace CslibFrontierTests.Crypto.LinkableRingSig

open Cslib.Crypto.Protocols.LinkableRingSig
open Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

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

/-- A concrete fork at the key `4` with key image `5` (`c = 1, s = 2` and `c = 3, s = 1`):
extraction gives a witness, which is the secret key `4` (non-slanderability), and a second fork
at the same key image can only be at the same position (linkability soundness). -/
theorem fork_extraction :
    ∃ x : ZMod 7, x = 4 ∧ ring7 1 = 4 • 1 ∧ ∀ (k : Fin 3) (y : ZMod 7),
      y • (1 : ZMod 7) = ring7 k ∧ y • (3 : ZMod 7) = 5 → k = 1 := by
  obtain ⟨x, hx⟩ := exists_dlog_of_fork (q := 7) (g := (1 : ZMod 7)) (h := 3) (pk := 4) (I := 5)
    (c₁ := 1) (c₂ := 3) (s₁ := 2) (s₂ := 1) (by decide) (by decide) (by decide)
  have hx1 : x • (1 : ZMod 7) = ring7 1 ∧ x • (3 : ZMod 7) = 5 := hx
  obtain ⟨hx4, hring⟩ := eq_sk_of_fork_keyImage (by decide) (sk := 4)
    ⟨hx1.left, hx1.right.trans (by decide)⟩
  have hinj : Function.Injective ring7 := by decide
  exact ⟨x, hx4, hring, fun k y hy => (eq_of_fork_keyImage (by decide) hinj hy hx1).right⟩

/-- The signer's step law equals the simulated law for the key `4 • 1`, but not for the key `5`:
the point `((0, 0), 6)` (nonce `0`, challenge `2`) is reachable only in the first. -/
theorem simulation_law :
    ((PMF.uniformOfFintype (ZMod 7)).map fun u =>
        ((u • (1 : ZMod 7), u • (3 : ZMod 7)), u - 2 * 4)) =
      (PMF.uniformOfFintype (ZMod 7)).map
        (fun s => ((s • (1 : ZMod 7) + 2 • ((4 : ZMod 7) • 1),
          s • (3 : ZMod 7) + 2 • ((4 : ZMod 7) • 3)), s)) ∧
    ((PMF.uniformOfFintype (ZMod 7)).map fun u =>
        ((u • (1 : ZMod 7), u • (3 : ZMod 7)), u - 2 * 4)) ≠
      (PMF.uniformOfFintype (ZMod 7)).map
        (fun s => ((s • (1 : ZMod 7) + 2 • (5 : ZMod 7), s • (3 : ZMod 7) + 2 • 5), s)) := by
  refine ⟨map_signerStep_eq_map_simStep 1 3 4 2, fun heq => ?_⟩
  have hmem : (((0 : ZMod 7), (0 : ZMod 7)), (6 : ZMod 7)) ∈
      ((PMF.uniformOfFintype (ZMod 7)).map fun u =>
        ((u • (1 : ZMod 7), u • (3 : ZMod 7)), u - 2 * 4)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨0, PMF.mem_support_uniformOfFintype 0, by decide⟩
  rw [heq] at hmem
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  revert hs
  revert s
  decide

/-- Boundaries: with `h = 0` the distinct keys `4` and `2` give linked signatures, and with
`g = 0` every secret key maps to the ring key `0`. -/
theorem boundaries_decide :
    link (sign (1 : ZMod 7) 0 hash ring7 5 1 4 2 resp7)
      (sign (1 : ZMod 7) 0 hash ring7 5 0 2 3 resp7) ∧
    ¬ Function.Injective (fun sk : ZMod 7 => sk • (0 : ZMod 7)) := by
  decide

end CslibFrontierTests.Crypto.LinkableRingSig
