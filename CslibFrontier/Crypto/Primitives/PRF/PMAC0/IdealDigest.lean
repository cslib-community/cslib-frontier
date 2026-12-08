/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Message
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.Reduction
import CslibFrontier.Foundations.Data.BitString.List.Rows

/-!
# PMAC0 XOR digests from an ideal table

For the XOR digest in [BonehShoup2023], v0.6, §6.11, Figure 6.9, the flat-word
program reads a table at position-tagged blocks. This module identifies its digest
under a fixed table and bounds collisions in a batch under a uniform table.

## Main definitions

* `Cslib.Crypto.PRF.pmac0DigestFromTable`: the XOR digest of a flat word using a fixed table.

## Main results

* `Cslib.Crypto.PRF.run_pmac0DigestQueries_randomFunctionOracle`: agreement with the table digest.
* `Cslib.Crypto.PRF.succProbability_multiQueryGame_pmac0DigestFromTable_le`: the batch bound.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped NNReal

/-- Split the message into fixed-width blocks and XOR the replies from the table on
position-tagged blocks. The table index consists of a padded unary tag followed by the block. -/
@[expose] def pmac0DigestFromTable {digestWidth : ℕ} (ℓ width : ℕ)
    (table : BitString (ℓ + width) → BitString digestWidth) (word : List Bool) :
    BitString digestWidth :=
  UHF.xorHashWordFromTable ℓ width (fun q => table (BitString.ofList (ℓ + width) q))
    (BitString.listRows (word.length / width) width word)

private theorem pmac0MessageRows_properties {p ℓ width : ℕ} {word : List Bool}
    (hword : pmac0MessageWordValid p ℓ width word = true) :
    let rows := BitString.listRows (word.length / width) width word
    UHF.xorHashWordValid ℓ width rows = true ∧ rows.flatten = word := by
  simp only [pmac0MessageWordValid, boundedBlockWordValid, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hword
  obtain ⟨⟨hmod, hcap⟩, _⟩ := hword
  intro rows
  refine ⟨?_, BitString.flatten_listRows_of_length
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
  simp only [UHF.xorHashWordValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, fun _ hr => BitString.length_of_mem_listRows hr⟩
  simpa only [rows, BitString.length_listRows] using
    Nat.div_le_of_le_mul (Nat.mul_comm ℓ width ▸ hcap)

/-- On a valid PMAC0 word, the digest program with the fixed-table word oracle evaluates
to the encoded table digest. -/
theorem run_pmac0DigestQueries_randomFunctionOracle {p ℓ width digestWidth : ℕ}
    {word : List Bool} (hword : pmac0MessageWordValid p ℓ width word = true)
    (table : BitString (ℓ + width) → BitString digestWidth) :
    (pmac0DigestQueries ℓ width digestWidth word).run
        (fun q => pure (randomFunctionOracle (ℓ + width) table q.2)) =
      pure (List.ofFn (pmac0DigestFromTable ℓ width table word)) := by
  exact UHF.run_xorHashWordQueries_of_valid (pmac0MessageRows_properties hword).1
    (fun q => table (BitString.ofList (ℓ + width) q)) (randomFunctionOracle (ℓ + width) table)
    (fun b i => by
      simp only [randomFunctionOracle, UHF.length_xorHashTaggedWord i.isLt.le, List.length_ofFn,
        ite_true])

/-- Under a uniform table on tagged requests, the probability that a batch of at most `Q`
words contains a collision between distinct valid PMAC0 messages is at most
`Q.choose 2 / 2 ^ digestWidth`. The batch is chosen independently of the private table. -/
theorem succProbability_multiQueryGame_pmac0DigestFromTable_le
    (p ℓ width digestWidth : ℕ) (batch : ProbComp (List (List Bool))) {Q : ℕ}
    (hbatch : ∀ words ∈ (ProbComp.eval batch).support, words.length ≤ Q) :
    Game.succProbability (UHF.multiQueryGame (fun _ => pure ())
      (fun _ _ => pmac0MessageWordValid p ℓ width)
      (fun _ _ => pmac0DigestFromTable (digestWidth := digestWidth) ℓ width)
      (fun _ => batch) 0) ≤ (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ digestWidth)⁻¹ := by
  refine UHF.succProbability_multiQueryGame_le_of_isUniversalHash _ _ _ _ _ ?_ (fun _ _ => hbatch)
  intro _ _ m m' hne hm hm'
  have hrows := pmac0MessageRows_properties hm
  have hrows' := pmac0MessageRows_properties hm'
  have hneRows : (⟨_, hrows.1⟩ : {m // UHF.xorHashWordValid ℓ width m = true}) ≠
      ⟨_, hrows'.1⟩ := fun h =>
    hne (hrows.2.symm.trans ((congrArg (fun rows => rows.val.flatten) h).trans hrows'.2))
  rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  simpa only [pmac0DigestFromTable, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    UHF.isUniversalHash_xorHashWordFromTable ℓ width digestWidth _ _ hneRows

end Cslib.Crypto.PRF
