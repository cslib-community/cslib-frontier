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
program reads a table at position-tagged blocks. This module identifies its digest under
a fixed table and proves pairwise universality on bounded block words under a uniform table.

## Main definitions

* `Cslib.Crypto.PRF.pmac0DigestFromTable`: the XOR digest of a flat word using a fixed table.

## Main results

* `Cslib.Crypto.PRF.run_pmac0DigestQueries_randomFunctionOracle`: agreement with the table digest.
* `Cslib.Crypto.PRF.isUniversalHash_pmac0DigestFromTable`: the pairwise collision bound.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped ENNReal

/-- Split the message into fixed-width blocks and XOR the replies from the table on
position-tagged blocks. The table index consists of a padded unary tag followed by the block. -/
@[expose] def pmac0DigestFromTable {digestWidth : ℕ} (ℓ width : ℕ)
    (table : BitString (ℓ + width) → BitString digestWidth) (word : List Bool) :
    BitString digestWidth :=
  UHF.xorHashWordFromTable ℓ width (fun q => table (BitString.ofList (ℓ + width) q))
    (BitString.listRows (word.length / width) width word)

private theorem boundedBlockWordRows {ℓ width : ℕ} {word : List Bool}
    (hword : boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 word = true) :
    let rows := BitString.listRows (word.length / width) width word
    UHF.xorHashWordValid ℓ width rows = true ∧ rows.flatten = word := by
  obtain ⟨halign, hcap⟩ := boundedBlockWordValid_spec hword
  intro rows
  refine ⟨?_, BitString.flatten_listRows_of_length (Nat.div_mul_cancel halign).symm⟩
  simp only [UHF.xorHashWordValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨?_, fun _ hr => BitString.length_of_mem_listRows hr⟩
  simpa only [rows, BitString.length_listRows] using
    Nat.div_le_of_le_mul (Nat.mul_comm ℓ width ▸ hcap)

/-- With the fixed-table word oracle the digest program computes the table digest of
the first `ℓ` complete blocks, including on words outside the PMAC0 message domain. -/
theorem run_pmac0DigestQueries_randomFunctionOracle {ℓ width digestWidth : ℕ}
    {word : List Bool}
    (table : BitString (ℓ + width) → BitString digestWidth) :
    (pmac0DigestQueries ℓ width digestWidth word).run
        (fun q => pure (randomFunctionOracle (ℓ + width) table q.2)) =
      pure (List.ofFn (pmac0DigestFromTable ℓ width table word)) := by
  exact UHF.run_xorHashWordQueries_of_blockWidth
    (fun _ hb => BitString.length_of_mem_listRows (List.mem_of_mem_take hb))
    (fun q => table (BitString.ofList (ℓ + width) q)) (randomFunctionOracle (ℓ + width) table)
    (fun b i => by
      simp only [randomFunctionOracle, UHF.length_xorHashTaggedWord i.isLt.le, List.length_ofFn,
        ite_true])

/-- A uniform tagged table gives collision probability at most `2⁻ᵈ` for distinct
aligned words within the block cap, where `d` is the digest width. -/
theorem isUniversalHash_pmac0DigestFromTable (ℓ width digestWidth : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (ℓ + width) → BitString digestWidth))
      (fun table (word : {w // boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 w = true}) =>
        pmac0DigestFromTable ℓ width table word.val)
      (Fintype.card (BitString digestWidth) : ℝ≥0∞)⁻¹ := by
  let splitBlocks (word : {w : List Bool //
      boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 w = true}) :
      {rows : List (List Bool) // UHF.xorHashWordValid ℓ width rows = true} :=
    ⟨BitString.listRows (word.val.length / width) width word.val,
      (boundedBlockWordRows word.property).1⟩
  have hinj : Function.Injective splitBlocks := by
    intro left right h
    have hflat := congrArg (fun rows => rows.val.flatten) h
    exact Subtype.ext ((boundedBlockWordRows left.property).2.symm.trans
      (hflat.trans (boundedBlockWordRows right.property).2))
  simpa only [pmac0DigestFromTable, splitBlocks] using
    (UHF.isUniversalHash_xorHashWordFromTable ℓ width digestWidth).precompose hinj

end Cslib.Crypto.PRF
