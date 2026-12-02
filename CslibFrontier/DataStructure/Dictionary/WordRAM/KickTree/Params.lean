/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpParams
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SmallRegime
public import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacity Threshold, Hash-Budget Parameters, and Unified Space Accounting for `k`-Kick Trees

This module defines the capacity threshold `kickThreshold`, double-tabulation seed-budget
parameters, large-regime `KickTreeParams` configuration (`largeParams`), two-regime dispatch
(`activeParams`), and unified word-space accounting (`totalSpace_largeParams_le_kickTreeWords`,
`totalSpace_activeParams_le_kickTreeWords`) for the Word-RAM `k`-kick tree dynamic dictionary
toward Sections 2.4, 3.1, and 5.1 (printed pp. 7–12, 27 / PDF pp. 8–13, 28) of Bender,
Farach-Colton, J. Kuszmaul, W. Kuszmaul, and Liu ([BenderFarachColtonKuszmaulKuszmaulLiu2022],
`arXiv:2111.00602v2`).

The two-regime `KickTreeParams` dispatch and explicit bit-packed multi-seed header budgeting in
this file are **original** formalization adaptations for seeded Word-RAM execution across all
word widths `w` and key universes `U`:

* Below `kickThreshold c = 2 ^ bMinKick c`, `activeParams` selects `smallParams`
  (`quotiented = false`).
* At or above `kickThreshold c ≤ n_max`, `activeParams` selects `largeParams c U V w k n_max`
  (`quotiented = true`, reserving `headerWords + hashTotalWords c w n_max + auxTotalWords w n_max`
  header words and `metaMult * n_max` sparse metadata entries), yielding the `c`-independent
  multiplicative iterated-log factor `metaMult + 8 + numAuxRegions` in
  `totalSpace_largeParams_le_kickTreeWords`.

### Relation to `SuccinctWhpParams` and `KickTree/RoundSeed`

* `CslibFrontier/DataStructure/Dictionary/SuccinctWhpParams.lean` defines threshold and space
  parameters for the SOSA 2024 partition hash table targeting `Dynamic.succinctWords`
  (`OPT + O(n_max * logLogFactor n_max)` bits, expressed in `w`-bit words) with two fixed
  asymmetric `BitPackedDoubleTabulation` seeds (`bWhp` and `fpBitsWhp`), 32 header words, SWAR
  B+-tree slices, and two `BufTrie`s.
  `CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Params.lean` reuses
  `SuccinctWhp.bCharWhp` directly while configuring
  `CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Layout.lean`'s `KickTreeParams` record
  (`totalSpace_le_kickTreeWords`, `kickTreeWords` with `Nat.iterLog (k + 1) n_max` overhead for
  arbitrary `k : ℕ`), reusing `smallParams`, and scaling through an amplified internal failure
  exponent so `numHashSeeds c` (`≥ 64`) uniform-output (`SuccinctWhp.bCharWhp n_max`) seeds fit
  in `n_max / w + 7 * numHashSeeds c` words (`mul_seedSpace_le`).
* `CslibFrontier/DataStructure/Dictionary/KickTree/RoundSeed.lean` (`quotientPermChars`,
  `quotientPermRep`, `quotientPermInter`, `nrRounds`, `quotientPermCharBits`,
  `quotientPermThreshold`) sizes an abstract single-table `QuotientPerm` bijection at exponent `c`
  with `quotientPermCharBits n = max 1 (Nat.log 2 n / 4)` and unsalted intermediate tuple length
  `2 * quotientPermRep c * quotientPermChars c`. Here we instead parameterize `numHashSeeds c`
  independent salted `BitPackedDoubleTabulation` instances (`cTabKick c + 1` top characters,
  output width `SuccinctWhp.bCharWhp n_max`) whose combined Stage-2 `T₁` and `T₂` lookup-table
  payload bits fit in `n_max` bits above `kickThreshold c`; each full instance additionally stores
  a `w`-bit Stage-1 multiplier `α` and up to `6` words of `BitPackedArray` alignment padding, so
  any `k ≤ numHashSeeds c` instances satisfy the word-space bound
  `k * seedSpace c w n_max ≤ n_max / w + 7 * k` (`mul_seedSpace_le`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cTabKick`, `dTabKick`, `numHashSeeds`,
  `bMinKick`, `kickThreshold`: `c`-only tabulation, seed-count, and capacity-threshold parameters.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.headerWords`, `seedSpace`, `hashTotalWords`,
  `numAuxRegions`, `auxTotalWords`, `metaMult`, `largeParams`, `activeParams`, `spaceFactor`,
  `spaceConst`: layout configurations and word-space constants.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sixtyFour_le_numHashSeeds`: lower bound
  `64 ≤ numHashSeeds c` ensuring both active and backup 32-seed windows fit in the seed array.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.mul_seedSpace_le`: word-space bound
  `k * seedSpace c w n_max ≤ n_max / w + 7 * k` for any `k ≤ numHashSeeds c` above
  `kickThreshold c`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.totalSpace_largeParams_le_kickTreeWords`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.totalSpace_activeParams_le_kickTreeWords`:
  large-regime and unified two-regime `kickTreeWords` space bounds.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

private def cQp (c : ℕ) : ℕ :=
  8 * (max c 1 + 6)

private theorem le_cQp (c : ℕ) : 56 ≤ cQp c := by
  unfold cQp
  have : 1 ≤ max c 1 := le_max_right c 1
  omega

/-- Number of base-`2 ^ SuccinctWhp.bCharWhp` reduced-key characters
`8 * (8 * (max c 1 + 6) + 6)` (`≥ 496`). -/
@[expose] def cTabKick (c : ℕ) : ℕ :=
  8 * (8 * (max c 1 + 6) + 6)

private theorem cTabKick_eq (c : ℕ) : cTabKick c = 8 * (cQp c + 6) :=
  rfl

private def qTabKick (c : ℕ) : ℕ :=
  4 * (cQp c + 6) + 2

private theorem le_qTabKick (c : ℕ) : 250 ≤ qTabKick c := by
  unfold qTabKick
  have := le_cQp c
  omega

/-- Double-tabulation intermediate tuple length `2 * (4 * (8 * (max c 1 + 6) + 6) + 2) *
(cTabKick c + 1)`. -/
@[expose] def dTabKick (c : ℕ) : ℕ :=
  2 * (4 * (8 * (max c 1 + 6) + 6) + 2) * (cTabKick c + 1)

private theorem dTabKick_eq (c : ℕ) : dTabKick c = 2 * qTabKick c * (cTabKick c + 1) :=
  rfl

private def tNrKick (c : ℕ) : ℕ :=
  18 * (cQp c + 4)

/-- Total number `3 * (18 * (8 * (max c 1 + 6) + 4)) + 4` (`≥ 64`) of independent
`BitPackedDoubleTabulation` seed slots: `Seeds 0..31` hold the active window, `Seeds 32..63` hold
the rehash backup window, and `Seeds 64..` reserve scratch space. -/
@[expose] def numHashSeeds (c : ℕ) : ℕ :=
  3 * (18 * (8 * (max c 1 + 6) + 4)) + 4

private theorem numHashSeeds_eq (c : ℕ) : numHashSeeds c = 3 * tNrKick c + 4 :=
  rfl

/-- Every parameter index `c` reserves at least `64` independent hash seed slots. -/
theorem sixtyFour_le_numHashSeeds (c : ℕ) : 64 ≤ numHashSeeds c := by
  rw [numHashSeeds_eq]
  unfold tNrKick
  have := le_cQp c
  omega

private def codeExpKick (c : ℕ) : ℕ :=
  640 + 16 * (cTabKick c + 4) ^ 2 * qTabKick c

/-- Minimum `⌊log₂ n_max⌋` capacity-threshold exponent (scaling as `Θ(c⁶)`). Kept non-exposed so
kernel reduction never unrolls `2 ^ bMinKick c`. -/
def bMinKick (c : ℕ) : ℕ :=
  64 * (codeExpKick c) ^ 2 + 16 * codeExpKick c

/-- Capacity threshold `2 ^ bMinKick c` separating `smallParams` (`n_max < kickThreshold c`) from
`largeParams` (`kickThreshold c ≤ n_max`). -/
@[expose] def kickThreshold (c : ℕ) : ℕ :=
  2 ^ bMinKick c

/-- Fixed scalar header word count `[base, base + 64)` in `largeParams`. -/
@[expose] def headerWords : ℕ := 64

/-- Word footprint of a single `BitPackedDoubleTabulation` instance with uniform output width
`SuccinctWhp.bCharWhp n_max`. -/
@[expose] def seedSpace (c w n_max : ℕ) : ℕ :=
  BitPackedDoubleTabulation.space w (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)

/-- Total word footprint `numHashSeeds c * seedSpace c w n_max` of all independent hash seeds in
`[base + headerWords, base + headerWords + hashTotalWords c w n_max)`. -/
@[expose] def hashTotalWords (c w n_max : ℕ) : ℕ :=
  numHashSeeds c * seedSpace c w n_max

/-- Number of word-aligned `n_max`-bit auxiliary metadata regions reserved in `largeParams`. -/
@[expose] def numAuxRegions : ℕ := 32

/-- Total word footprint `numAuxRegions * (n_max / w + 4)` of auxiliary metadata regions in
`largeParams`. -/
@[expose] def auxTotalWords (w n_max : ℕ) : ℕ :=
  numAuxRegions * (n_max / w + 4)

/-- Fixed metadata-array multiplicity `65536` in `largeParams` (`65536 * n_max` entries of width
`metaBits`). -/
@[expose] def metaMult : ℕ := 65536

/-- Quotiented `KickTreeParams` configuration for `kickThreshold c ≤ n_max`. -/
@[expose] def largeParams (c U V w k n_max : ℕ) : KickTreeParams :=
  mkKickTreeParams w n_max U V k
    (headerWords + hashTotalWords c w n_max + auxTotalWords w n_max) metaMult true

/-- Active `KickTreeParams` configuration dispatching between `smallParams`
(`n_max < kickThreshold c`) and `largeParams` (`kickThreshold c ≤ n_max`). -/
@[expose] def activeParams (c U V w k n_max : ℕ) : KickTreeParams :=
  if n_max < kickThreshold c then smallParams U V w k n_max
  else largeParams c U V w k n_max

/-- Multiplicative iterated-log space constant
`max (bMinKick c + 7) (metaMult + 8 + numAuxRegions)`. -/
def spaceFactor (c : ℕ) : ℕ :=
  max (bMinKick c + 7) (metaMult + 8 + numAuxRegions)

/-- Additive word-space constant `headerWords + 7 * numHashSeeds c + 4 * numAuxRegions + 14`. -/
def spaceConst (c : ℕ) : ℕ :=
  headerWords + 7 * numHashSeeds c + 4 * numAuxRegions + 14

private theorem seedFactor_le_codeExpKick_sq (c : ℕ) :
    numHashSeeds c * (cTabKick c + 2) * dTabKick c ≤ codeExpKick c ^ 2 := by
  set C1 := cTabKick c + 4
  set Q := qTabKick c
  have hseeds_le : numHashSeeds c ≤ 8 * cTabKick c := by
    rw [numHashSeeds_eq, cTabKick_eq]
    unfold tNrKick
    have := le_cQp c
    omega
  have hd_le : dTabKick c ≤ 2 * Q * C1 := by
    rw [dTabKick_eq]
    exact Nat.mul_le_mul_left (2 * Q) (by omega : cTabKick c + 1 ≤ C1)
  have h1 : numHashSeeds c * (cTabKick c + 2) ≤ 8 * C1 ^ 2 := by
    have hc1 : cTabKick c ≤ C1 := by omega
    have hc2 : cTabKick c + 2 ≤ C1 := by omega
    nlinarith
  have h3 : 16 * C1 ^ 2 * Q ≤ codeExpKick c := by
    unfold codeExpKick
    dsimp only [C1, Q]
    omega
  have h4 : C1 ≤ codeExpKick c := by
    have hQ1 : 1 ≤ Q := by
      have := le_qTabKick c
      omega
    have hC1_le : C1 ≤ 16 * C1 ^ 2 * Q := by nlinarith
    exact hC1_le.trans h3
  calc numHashSeeds c * (cTabKick c + 2) * dTabKick c
      ≤ (8 * C1 ^ 2) * (2 * Q * C1) := Nat.mul_le_mul h1 hd_le
    _ = (16 * C1 ^ 2 * Q) * C1 := by ring
    _ ≤ codeExpKick c * codeExpKick c := Nat.mul_le_mul h3 h4
    _ = codeExpKick c ^ 2 := (sq _).symm

private theorem hashTotalBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    numHashSeeds c *
      (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max +
       BitPackedDoubleTabulation.botEntries (dTabKick c) (SuccinctWhp.bCharWhp n_max) *
        SuccinctWhp.bCharWhp n_max) ≤
      n_max := by
  have hm : bMinKick c ≤ Nat.log 2 n_max := Nat.le_log_of_pow_le Nat.one_lt_two hth
  have hn0 : n_max ≠ 0 := by
    have : 0 < kickThreshold c := Nat.two_pow_pos _
    omega
  set b := SuccinctWhp.bCharWhp n_max
  have hcode_b : codeExpKick c ≤ b := by
    have hbm : 16 * codeExpKick c ≤ bMinKick c := by
      unfold bMinKick
      omega
    dsimp only [b, SuccinctWhp.bCharWhp]
    omega
  have h1 : numHashSeeds c * (cTabKick c + 2) * dTabKick c ≤ b ^ 2 :=
    (seedFactor_le_codeExpKick_sq c).trans (Nat.pow_le_pow_left hcode_b 2)
  have h2 : b ≤ 2 ^ b := (@Nat.lt_two_pow_self b).le
  have hfactor_pow : numHashSeeds c * (cTabKick c + 2) * dTabKick c * b ≤ 2 ^ (3 * b) := by
    calc numHashSeeds c * (cTabKick c + 2) * dTabKick c * b
        ≤ b ^ 2 * b := Nat.mul_le_mul_right b h1
      _ = b * b * b := by ring
      _ ≤ 2 ^ b * 2 ^ b * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
      _ = 2 ^ (3 * b) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
  have h4b_le : 4 * b ≤ Nat.log 2 n_max := by
    dsimp only [b, SuccinctWhp.bCharWhp]
    omega
  calc numHashSeeds c *
        (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b +
         BitPackedDoubleTabulation.botEntries (dTabKick c) b * b)
      = (numHashSeeds c * (cTabKick c + 2) * dTabKick c * b) * 2 ^ b := by
        dsimp only [BitPackedDoubleTabulation.topEntries, BitPackedDoubleTabulation.botEntries]
        ring
    _ ≤ 2 ^ (3 * b) * 2 ^ b := Nat.mul_le_mul_right _ hfactor_pow
    _ = 2 ^ (4 * b) := by
        rw [← Nat.pow_add]
        congr 1
        omega
    _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right (by decide) h4b_le
    _ ≤ n_max := Nat.pow_log_le_self 2 hn0

/-- Above `kickThreshold c`, any prefix of `k ≤ numHashSeeds c` bit-packed double-tabulation
seeds occupies at most `n_max / w + 7 * k` `w`-bit words. -/
theorem mul_seedSpace_le {c w n_max k : ℕ} (hth : kickThreshold c ≤ n_max)
    (hk : k ≤ numHashSeeds c) :
    k * seedSpace c w n_max ≤ n_max / w + 7 * k := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · unfold seedSpace BitPackedDoubleTabulation.space BitPackedDoubleTabulation.topWords
      BitPackedDoubleTabulation.botWords packedWords
    simp only [Nat.div_zero, Nat.zero_add]
    have : 1 + (0 + 2) + (0 + 2) = 5 := rfl
    rw [this]
    omega
  · set b := SuccinctWhp.bCharWhp n_max
    set B_one :=
      BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b +
      BitPackedDoubleTabulation.botEntries (dTabKick c) b * b
    have h1 : seedSpace c w n_max ≤ (B_one + w - 1) / w + 6 :=
      BitPackedDoubleTabulation.space_le w (cTabKick c) (dTabKick c) b b
    have h2 : (B_one + w - 1) / w ≤ B_one / w + 1 :=
      (Nat.div_le_div_right (by omega : B_one + w - 1 ≤ B_one + 1 * w)).trans_eq
        (Nat.add_mul_div_right B_one 1 hw)
    have h3 : k * (B_one / w) ≤ (k * B_one) / w := Nat.mul_div_le_mul_div_assoc k B_one w
    have h4 : (k * B_one) / w ≤ n_max / w :=
      Nat.div_le_div_right ((Nat.mul_le_mul_right B_one hk).trans (hashTotalBits_le_nMax hth))
    calc k * seedSpace c w n_max
        ≤ k * (B_one / w + 7) := Nat.mul_le_mul_left _ (by omega)
      _ = k * (B_one / w) + 7 * k := by ring
      _ ≤ n_max / w + 7 * k := Nat.add_le_add (h3.trans h4) le_rfl

/-- Above `kickThreshold c`, `largeParams` satisfies `kickTreeWords` with the `c`-independent
iterated-log factor `metaMult + 8 + numAuxRegions` and additive constant `spaceConst c`. -/
theorem totalSpace_largeParams_le_kickTreeWords {c U V w k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) :
    totalSpace (largeParams c U V w k n_max) ≤
      kickTreeWords (metaMult + 8 + numAuxRegions) (spaceConst c) U V w k n_max := by
  have hbase : totalSpace (largeParams c U V w k n_max) ≤
      kickTreeWords (metaMult + 7)
        (headerWords + hashTotalWords c w n_max + auxTotalWords w n_max + 14) U V w k n_max :=
    totalSpace_le_kickTreeWords (largeParams c U V w k n_max) rfl
  have hhash : hashTotalWords c w n_max ≤ n_max / w + 7 * numHashSeeds c :=
    mul_seedSpace_le (w := w) hth le_rfl
  unfold kickTreeWords at hbase ⊢
  unfold auxTotalWords at hbase
  unfold spaceConst
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp only [Nat.div_zero, Nat.zero_add] at hbase hhash ⊢
    omega
  · set M := max (Nat.iterLog (k + 1) n_max) 1
    have hM : 1 ≤ M := le_max_right _ _
    set R := 1 + numAuxRegions
    set A := Dynamic.optBits U V n_max + (metaMult + 7) * n_max * M
    have hle_div : (A + w - 1) / w + R * (n_max / w) ≤ (A + R * n_max + w - 1) / w :=
      calc (A + w - 1) / w + R * (n_max / w)
          ≤ (A + w - 1) / w + (R * n_max) / w :=
            Nat.add_le_add_left (Nat.mul_div_le_mul_div_assoc R n_max w) _
        _ ≤ (A + w - 1 + R * n_max) / w := Nat.div_add_div_le_add_div
        _ = (A + R * n_max + w - 1) / w := by
            congr 1
            omega
    have hn_le_nM : R * n_max ≤ R * n_max * M := Nat.le_mul_of_pos_right (R * n_max) hM
    have hA_le : A + R * n_max ≤
        Dynamic.optBits U V n_max + (metaMult + 8 + numAuxRegions) * n_max * M := by
      dsimp only [A, R]
      calc Dynamic.optBits U V n_max + (metaMult + 7) * n_max * M + (1 + numAuxRegions) * n_max
          ≤ Dynamic.optBits U V n_max + (metaMult + 7) * n_max * M +
              (1 + numAuxRegions) * n_max * M := Nat.add_le_add_left hn_le_nM _
        _ = Dynamic.optBits U V n_max + (metaMult + 8 + numAuxRegions) * n_max * M := by ring
    have hdiv_mono : (A + R * n_max + w - 1) / w ≤
        (Dynamic.optBits U V n_max + (metaMult + 8 + numAuxRegions) * n_max * M + w - 1) / w :=
      Nat.div_le_div_right (by omega)
    have haux_exp : numAuxRegions * (n_max / w + 4) =
        numAuxRegions * (n_max / w) + 4 * numAuxRegions := by ring
    have hR_exp : R * (n_max / w) = n_max / w + numAuxRegions * (n_max / w) := by
      dsimp only [R]
      ring
    omega

private theorem kickTreeWords_mono_consts {C₁ C₂ C₀₁ C₀₂ U V w k n_max : ℕ}
    (hC : C₁ ≤ C₂) (hC₀ : C₀₁ ≤ C₀₂) :
    kickTreeWords C₁ C₀₁ U V w k n_max ≤ kickTreeWords C₂ C₀₂ U V w k n_max := by
  unfold kickTreeWords
  gcongr

/-- For all capacities `n_max`, key/value ranges `U, V`, word widths `w`, and depth levels `k`,
`activeParams` satisfies `totalSpace ≤ kickTreeWords (spaceFactor c) (spaceConst c) U V w k n_max`.
-/
theorem totalSpace_activeParams_le_kickTreeWords (c U V w k n_max : ℕ) :
    totalSpace (activeParams c U V w k n_max) ≤
      kickTreeWords (spaceFactor c) (spaceConst c) U V w k n_max := by
  unfold activeParams
  split_ifs with hlt
  · refine (totalSpace_smallParams_le_kickTreeWords hlt).trans
      (kickTreeWords_mono_consts (le_max_left _ _) ?_)
    unfold spaceConst headerWords
    omega
  · exact (totalSpace_largeParams_le_kickTreeWords (Nat.le_of_not_lt hlt)).trans
      (kickTreeWords_mono_consts (le_max_right _ _) le_rfl)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
