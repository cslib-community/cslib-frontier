/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# ElGamal Mix-Net: Concrete Executable and Boundary Tests

Executable `decide` and exact `PMF` tests for `Cslib.Crypto.Protocols.ElGamalMixnet`:

* **`ZMod 7` mix step** (`g = 3`, `sk = 2`, `pk = 6`): three ciphertexts of `1, 2, 4`; one and
  two mix steps keep the multiset of decryptions and compose as `shuffle_shuffle` predicts.
* **`ZMod 11` tally** (`g = 2`, `sk = 3`): four encrypted votes `1, 0, 1, 1` decrypt in sum to
  `3 • g`.
* **Exact laws over `ZMod 7`**: a second vector encrypting `4, 1, 2` with other randomness has the
  same `shuffleDist`; `reEncDist` puts mass `7⁻¹` on each of the `7` ciphertexts decrypting to `1`
  and `0` elsewhere, and two different encryptions of `1` have equal `reEncDist`.
* **Negative witnesses**: randomness `0` links outputs to inputs; `pk ≠ sk • g` breaks
  `dec_reEnc`; `g = 0` makes `reEncDist` a point mass on the input; over `ZMod 6` with `g = 2`,
  `c ↦ c • g` is not surjective and two encryptions of `0` are not related by any re-encryption.
-/

public section

namespace CslibFrontierTests.Crypto.ElGamalMixnet

open Cslib.Crypto.Protocols.ElGamalMixnet
open Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Encryptions of `1, 2, 4` over `ZMod 7` under `g = 3`, `pk = 6` with randomness `2, 5, 0`. -/
@[expose] def cts7 : Fin 3 → Ciphertext (ZMod 7)
  | 0 => ⟨6, 6⟩
  | 1 => ⟨1, 4⟩
  | 2 => ⟨0, 4⟩

/-- Encryptions of `4, 1, 2` over `ZMod 7` under `g = 3`, `pk = 6` with randomness `3, 1, 6`. -/
@[expose] def cts7' : Fin 3 → Ciphertext (ZMod 7)
  | 0 => ⟨2, 1⟩
  | 1 => ⟨3, 0⟩
  | 2 => ⟨4, 3⟩

/-- Re-encryption randomness for the first mix step. -/
@[expose] def rand7 : Fin 3 → ZMod 7
  | 0 => 1
  | 1 => 4
  | 2 => 2

/-- Re-encryption randomness for the second mix step. -/
@[expose] def rand7' : Fin 3 → ZMod 7
  | 0 => 5
  | 1 => 0
  | 2 => 3

/-- Votes `1, 0, 1, 1` over `ZMod 11`. -/
@[expose] def votes11 : Fin 4 → ZMod 11
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- Ballot randomness over `ZMod 11`. -/
@[expose] def ballotRand11 : Fin 4 → ZMod 11
  | 0 => 7
  | 1 => 2
  | 2 => 10
  | 3 => 4

/-- One and two mix steps over `ZMod 7`: the decrypted multiset is unchanged, the two steps equal
the single step of `shuffle_shuffle`, and every output differs from the input it came from. -/
theorem mix_zmod7_decide :
    (Finset.univ.val.map fun i =>
        dec (2 : ZMod 7) (shuffle (3 : ZMod 7) ((2 : ZMod 7) • 3) (finRotate 3) rand7 cts7 i)) =
      (Finset.univ.val.map fun i => dec (2 : ZMod 7) (cts7 i)) ∧
    shuffle (3 : ZMod 7) 6 (finRotate 3) rand7' (shuffle (3 : ZMod 7) 6 (finRotate 3) rand7 cts7) =
      shuffle (3 : ZMod 7) 6 ((finRotate 3).trans (finRotate 3))
        (fun i => rand7 (finRotate 3 i) + rand7' i) cts7 ∧
    (∀ i, shuffle (3 : ZMod 7) 6 (finRotate 3) rand7 cts7 i ≠ cts7 (finRotate 3 i)) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Homomorphic tally over `ZMod 11`: the summed ciphertext of the votes `1, 0, 1, 1` decrypts to
`3 • g`, and the summed ciphertext is itself an encryption with summed randomness `1`. -/
theorem tally_zmod11_decide :
    dec (3 : ZMod 11)
        (∑ i, enc (2 : ZMod 11) ((3 : ZMod 11) • 2) (votes11 i • 2) (ballotRand11 i)) =
      (3 : ZMod 11) • 2 ∧
    ∑ i, enc (2 : ZMod 11) 6 (votes11 i • 2) (ballotRand11 i) =
      enc (2 : ZMod 11) 6 6 (1 : ZMod 11) := by
  refine ⟨by decide, by decide⟩

/-- Exact laws over `ZMod 7`: `cts7` and `cts7'` decrypt to the same multiset (via `finRotate 3`)
and have the same mix law; re-encrypting `cts7 0` is uniform on the `7` encryptions of `1`, and an
unrelated encryption `cts7' 1` of `1` has the same re-encryption law. -/
theorem laws_zmod7 :
    shuffleDist 7 (3 : ZMod 7) ((2 : ZMod 7) • 3) cts7 =
      shuffleDist 7 (3 : ZMod 7) ((2 : ZMod 7) • 3) cts7' ∧
    (decFiber (2 : ZMod 7) (1 : ZMod 7)).card = 7 ∧
    reEncDist 7 (3 : ZMod 7) ((2 : ZMod 7) • 3) (cts7 0) ⟨0, 1⟩ = (7 : ℝ≥0∞)⁻¹ ∧
    reEncDist 7 (3 : ZMod 7) ((2 : ZMod 7) • 3) (cts7 0) ⟨0, 0⟩ = 0 ∧
    reEncDist 7 (3 : ZMod 7) ((2 : ZMod 7) • 3) (cts7 0) =
      reEncDist 7 (3 : ZMod 7) ((2 : ZMod 7) • 3) (cts7' 1) := by
  have hg : Function.Surjective fun c : ZMod 7 => c • (3 : ZMod 7) := by decide
  have hcard : (decFiber (2 : ZMod 7) (1 : ZMod 7)).card = 7 := by decide
  have hd : dec (2 : ZMod 7) (cts7 0) = 1 := by decide
  have hunif := reEncDist_eq_uniformOfFinset (ZMod.card 7) (by decide : (3 : ZMod 7) ≠ 0) 2
    (cts7 0)
  refine ⟨shuffleDist_eq_of_perm hg 2 (finRotate 3) (by decide), hcard, ?_, ?_,
    reEncDist_eq_of_dec_eq hg 2 (by decide)⟩
  · have hmem : (⟨0, 1⟩ : Ciphertext (ZMod 7)) ∈ decFiber (2 : ZMod 7) (1 : ZMod 7) := by decide
    simp only [hunif, PMF.uniformOfFinset_apply, hd, hmem, ↓reduceIte, hcard, Nat.cast_ofNat]
  · have hmem : (⟨0, 0⟩ : Ciphertext (ZMod 7)) ∉ decFiber (2 : ZMod 7) (1 : ZMod 7) := by decide
    simp only [hunif, PMF.uniformOfFinset_apply, hd, hmem, ↓reduceIte]

/-- With a degenerate generator `g = 0`, re-encryption leaves every ciphertext unchanged, so the
re-encryption law of `cts7 0` is a point mass on `cts7 0` rather than uniform on its fiber. -/
theorem reEncDist_zero_generator :
    reEncDist 7 (0 : ZMod 7) ((2 : ZMod 7) • 0) (cts7 0) = PMF.pure (cts7 0) := by
  have h : (fun r : ZMod 7 => reEnc (0 : ZMod 7) ((2 : ZMod 7) • 0) r (cts7 0)) =
      Function.const (ZMod 7) (cts7 0) :=
    funext (by decide : ∀ r : ZMod 7, reEnc (0 : ZMod 7) ((2 : ZMod 7) • 0) r (cts7 0) = cts7 0)
  unfold reEncDist
  rw [h, PMF.map_const]

/-- Negative witnesses: randomness `0` makes a mix step a bare permutation (outputs linkable to
inputs); a key `pk = 5 ≠ 2 • 3` breaks `dec_reEnc`; over `ZMod 6` with `g = 2`, `c ↦ c • g` is
not surjective and the encryptions `⟨0, 0⟩` and `⟨1, 1⟩` of `0` (`sk = 1`) are not related by any
re-encryption. -/
theorem negative_witnesses_decide :
    shuffle (3 : ZMod 7) 6 (finRotate 3) (0 : Fin 3 → ZMod 7) cts7 = cts7 ∘ finRotate 3 ∧
    dec (2 : ZMod 7) (reEnc (3 : ZMod 7) 5 (1 : ZMod 7) (cts7 0)) ≠ dec (2 : ZMod 7) (cts7 0) ∧
    ¬ Function.Surjective (fun c : ZMod 6 => c • (2 : ZMod 6)) ∧
    dec (1 : ZMod 6) (⟨1, 1⟩ : Ciphertext (ZMod 6)) = dec (1 : ZMod 6) ⟨0, 0⟩ ∧
    ¬ ∃ r : ZMod 6, reEnc (2 : ZMod 6) ((1 : ZMod 6) • 2) r ⟨0, 0⟩ = ⟨1, 1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end CslibFrontierTests.Crypto.ElGamalMixnet
