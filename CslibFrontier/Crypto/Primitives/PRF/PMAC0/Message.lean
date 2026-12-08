/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.Word
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.List.Counting

/-!
# PMAC0 messages and the XOR digest on words

The PMAC0 construction of [BonehShoup2023], v0.6, §6.11, Figure 6.9,
takes a bounded list of residues. The word interface concatenates their fixed-width
binary encodings and recognizes that domain. The digest program splits the word
into blocks, queries the inner table at position-tagged blocks, and XORs its replies.

## Main definitions

* `Cslib.Crypto.PRF.pmac0MessageWord`: concatenate the padded binary residue words.
* `Cslib.Crypto.PRF.pmac0MessageWordValid`: accept a bounded concatenation of residue words.
* `Cslib.Crypto.PRF.pmac0DigestQueries`: execute the existing XOR digest on a flat message.

## Main results

* `Cslib.Crypto.PRF.pmac0MessageWordValid_iff`: exact recognition of encoded residue lists.
* `Cslib.Crypto.PRF.computableInPolyTime_pmac0MessageWordValid`: polynomial-time domain recognition.
* `Cslib.Crypto.PRF.isOraclePPTOn_pmac0DigestQueries`: the digest program is strict oracle PPT.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestQueries_length`: exact tagged-request width.
* `Cslib.Crypto.PRF.run_pmac0DigestQueries`: agreement with the typed XOR digest.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM

/-- Encode the residues in list order as fixed-width, most-significant-first binary blocks,
with zero padding on the left and no separators. The modulus must fit for every block to have
the declared width. -/
@[expose] def pmac0MessageWord {p : ℕ} (width : ℕ) (blocks : List (ZMod p)) : List Bool :=
  blocks.flatMap fun block => BitString.binaryWord width block.val

/-- Test alignment and the cap, then check that every binary block represents a residue
strictly below the modulus. Blocks are most significant bit first. -/
@[expose] def pmac0MessageWordValid (p ℓ width : ℕ) (word : List Bool) : Bool :=
  boundedBlockWordValid (fun _ => width) (fun _ => ℓ) 0 word &&
    (BitString.listRows (word.length / width) width word).all
      fun row => decide (BitString.binaryValue row < p)

private theorem pmac0Rows_flatMap {p width : ℕ} [NeZero p] (hwidth : 0 < width)
    (hfit : p ≤ 2 ^ width) (blocks : List (ZMod p)) :
    let encode := fun block : ZMod p => BitString.binaryWord width block.val
    let word := pmac0MessageWord width blocks
    word.length = blocks.length * width ∧
      BitString.listRows (word.length / width) width word = blocks.map encode := by
  intro encode word
  have hblock (block : ZMod p) : (encode block).length = width :=
    BitString.length_binaryWord ((ZMod.val_lt block).trans_le hfit)
  have hlen : word.length = blocks.length * width :=
    List.length_flatMap_of_forall_length_eq fun b _ => hblock b
  refine ⟨hlen, ?_⟩
  rw [hlen, Nat.mul_div_cancel _ hwidth]
  simpa only [word, pmac0MessageWord, List.length_map, List.flatMap_def] using
    BitString.listRows_flatten (blocks.map encode) (by
      intro row hrow
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hrow
      exact hblock b)

/-- With width large enough for the modulus, the accepted words are exactly the encoded
lists of at most `ℓ` residues. At width zero the only accepted word is empty. -/
theorem pmac0MessageWordValid_iff {p ℓ width : ℕ} [NeZero p]
    (hfit : p ≤ 2 ^ width) {word : List Bool} :
    pmac0MessageWordValid p ℓ width word = true ↔
      ∃ blocks : List (ZMod p), blocks.length ≤ ℓ ∧ word = pmac0MessageWord width blocks := by
  simp only [pmac0MessageWordValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hvalid, hrows⟩
    have halign := (boundedBlockWordValid_spec.mp hvalid).1
    let rows := BitString.listRows (word.length / width) width word
    let blocks := rows.map fun row => (BitString.binaryValue row : ZMod p)
    refine ⟨blocks, ?_, ?_⟩
    · simpa only [blocks, rows, List.length_map, BitString.length_listRows] using
        boundedBlockWordValid_blockCount_le hvalid
    · have hencode : blocks.map (fun block => BitString.binaryWord width block.val) = rows := by
        rw [show blocks = rows.map (fun row => (BitString.binaryValue row : ZMod p)) from rfl,
          List.map_map]
        conv_rhs => rw [← List.map_id rows]
        apply List.map_congr_left
        intro row hr
        have hlt := hrows row hr
        simp only [Function.comp_def, ZMod.val_natCast_of_lt hlt, id_eq]
        simpa only [BitString.length_of_mem_listRows hr] using BitString.binaryWord_binaryValue row
      rw [pmac0MessageWord, List.flatMap_def, hencode]
      exact (BitString.flatten_listRows_of_length
        (Nat.div_mul_cancel halign).symm).symm
  · rintro ⟨blocks, hcap, rfl⟩
    by_cases hzero : width = 0
    · subst width
      have hempty : pmac0MessageWord 0 blocks = [] :=
        List.flatMap_eq_nil_iff.mpr fun b _ =>
          List.length_eq_zero_iff.mp (BitString.length_binaryWord ((ZMod.val_lt b).trans_le hfit))
      simp [hempty, BitString.listRows, boundedBlockWordValid_spec]
    obtain ⟨hlen, hrows⟩ := pmac0Rows_flatMap (Nat.pos_of_ne_zero hzero) hfit blocks
    refine ⟨boundedBlockWordValid_spec.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hlen]
      exact Nat.dvd_of_mod_eq_zero (Nat.mul_mod_left _ _)
    · rw [hlen]
      exact Nat.mul_le_mul_right _ hcap
    · rw [hrows]
      intro row hrow
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hrow
      simpa only [BitString.binaryValue_binaryWord] using ZMod.val_lt b

/-- The flat residue domain is decidable in polynomial time from a binary modulus schedule
and unary block width and cap schedules. -/
theorem computableInPolyTime_pmac0MessageWordValid {p ℓ width : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (fun x => pmac0MessageWordValid (p x.1) (ℓ x.1) (width x.1) x.2)
      (encProd encUnary encBits) encBool := by
  unfold pmac0MessageWordValid
  have hvalid := computableInPolyTime_boundedBlockWordValid hwidth hℓ
  have hrows := ComputableInPolyTime.bitsCompleteRowsWithInput
    (hwidth.comp (ComputableInPolyTime.fst encUnary encBits)) (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.bool_and.comp (hvalid.prod (hrows.allWithInput
    (.binary_lt' (ComputableInPolyTime.bitsBinaryValue.comp (.snd _ _))
      (hp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _))))))

/-- Split a flat message and evaluate the XOR digest through position-tagged calls.
The caller checks the message domain; this program takes only complete blocks up to the cap. -/
@[expose] def pmac0DigestQueries (ℓ width digestWidth : ℕ) (word : List Bool) :
    WordOracleComp Unit (List Bool) :=
  UHF.xorHashWordQueries ℓ digestWidth (BitString.listRows (word.length / width) width word)

/-- A retained block and its index produce a tag and block of the scheduled total width. -/
theorem length_xorHashTaggedWord_of_mem_pmac0Rows {ℓ width : ℕ} {word : List Bool}
    {pair : List Bool × ℕ}
    (hpair : pair ∈ ((BitString.listRows (word.length / width) width word).take ℓ).zipIdx) :
    (UHF.xorHashTaggedWord ℓ pair.1 pair.2).length = ℓ + width := by
  have hidx := List.snd_lt_add_of_mem_zipIdx hpair
  rw [Nat.zero_add] at hidx
  have hi := hidx.trans_le (List.length_take_le _ _)
  have hblock := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hpair)
  rw [UHF.length_xorHashTaggedWord hi.le, BitString.length_of_mem_listRows hblock]

/-- The digest queries have the scheduled width for every raw message and oracle reply. -/
theorem queriesSatisfy_pmac0DigestQueries_length (ℓ width digestWidth : ℕ) (word : List Bool) :
    (pmac0DigestQueries ℓ width digestWidth word).QueriesSatisfy
      (fun q => q.2.length = ℓ + width) :=
  UHF.queriesSatisfy_xorHashWordQueries (valid := fun q => q.length = ℓ + width)
    (fun _ hpair => length_xorHashTaggedWord_of_mem_pmac0Rows hpair)

/-- The flat-word digest runs in strict oracle polynomial time, including for short replies. -/
theorem isOraclePPTOn_pmac0DigestQueries {ℓ width digestWidth : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun x => pmac0DigestQueries (ℓ x.1) (width x.1) (digestWidth x.1) x.2) := by
  let first := ComputableInPolyTime.fst encUnary encBits
  exact UHF.isOraclePPTOn_xorHashWordQueries.preprocess
    (((hℓ.comp first).prod (hdigest.comp first)).prod
      (.bitsCompleteRowsWithInput (hwidth.comp first) (.snd _ _)))

/-- A fixed inner oracle on the encoded residues and tags gives exactly the typed XOR digest. -/
theorem run_pmac0DigestQueries {p ℓ width digestWidth : ℕ} [NeZero p]
    (hwidth : 0 < width) (hfit : p ≤ 2 ^ width)
    (msg : {xs : List (ZMod p) // xs.length ≤ ℓ})
    (f : ZMod p × Fin ℓ → BitString digestWidth) (table : List Bool → List Bool)
    (h : ∀ block (i : Fin ℓ),
      table (UHF.xorHashTaggedWord ℓ (BitString.binaryWord width block.val) i.val) =
        List.ofFn (f (block, i))) :
    (pmac0DigestQueries ℓ width digestWidth (pmac0MessageWord width msg.val)).run
        (fun q => pure (table q.2)) = pure (List.ofFn (UHF.xorHash f msg)) := by
  rw [pmac0DigestQueries, (pmac0Rows_flatMap hwidth hfit msg.val).2]
  exact UHF.run_xorHashWordQueries msg _ f table h

end Cslib.Crypto.PRF
