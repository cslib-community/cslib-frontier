/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.IdealDigest
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.MaskReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.BitString.List.Rows

/-!
# Deterministic evaluation of PMAC0 on words

The evaluator for [BonehShoup2023], v0.6, §6.11, Figure 6.9 accepts the flat encoding
of a bounded residue list. On valid messages it evaluates the masked blocks in their
positions, XORs the fixed-width replies, and applies the outer function.

## Main definitions

* `Cslib.Crypto.PRF.PMAC0WordInput`: the parameters, key words and message.
* `Cslib.Crypto.PRF.encPMAC0WordInput`: the framed evaluator input.
* `Cslib.Crypto.PRF.pmac0WordEval`: the deterministic word evaluator.

## Main results

* `Cslib.Crypto.PRF.computableInPolyTime_pmac0WordEval`: uniform deterministic polynomial time.
* `Cslib.Crypto.PRF.pmac0WordEval_eq_table`: agreement with the fixed-key table evaluator.
* `Cslib.Crypto.PRF.pmac0WordEval_eq_pmac0`: agreement with the typed PMAC0 construction.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM

/-- Input to the PMAC0 word evaluator. -/
structure PMAC0WordInput where
  /-- Public security level. -/
  level : ℕ
  /-- Most-significant-bit-first encoding of the modular mask key. -/
  maskKey : List Bool
  /-- Key of the masked-block function. -/
  innerKey : List Bool
  /-- Key of the digest function. -/
  outerKey : List Bool
  /-- Flat message word. -/
  message : List Bool

/-- The delimited fields are the unary security level and the three raw key words
in mask, inner and outer order. The final field is the flat message word. -/
enc_structure encPMAC0WordInput : PMAC0WordInput where
  level : encUnary,
  maskKey : encBits,
  innerKey : encBits,
  outerKey : encBits,
  message : encBits

/-- Evaluate PMAC0 on a supplied flat message and supplied keys.
Read the mask key most significant bit first and reduce it modulo the modulus.
Zero-pad or truncate each inner reply to the digest width. The outer reply has at
most the scheduled output width. A malformed message returns the empty word. -/
@[expose] def pmac0WordEval (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (input : PMAC0WordInput) : List Bool :=
  let n := input.level
  if pmac0MessageWordValid (p n) (ℓ n) (width n) input.message then
    let blocks := BitString.listRows (input.message.length / width n) (width n) input.message
    let replies := (blocks.take (ℓ n)).zipIdx.map fun (block, i) =>
      inner input.innerKey
        (pmac0MaskWordHash p ℓ width n input.maskKey (UHF.xorHashTaggedWord (ℓ n) block i))
    let digest := BitString.listXor (digestWidth n) replies
    (outer input.outerKey digest).take (outWidth n)
  else []

/-- The flat-word PMAC0 evaluator is deterministic polynomial time for polynomial-time
schedules and polynomial-time inner and outer functions. -/
theorem computableInPolyTime_pmac0WordEval {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner outer : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    (hinner : ComputableInPolyTime (fun pair => inner pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (houter : ComputableInPolyTime (fun pair => outer pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (pmac0WordEval p ℓ width digestWidth outWidth inner outer)
      encPMAC0WordInput encBits := by
  have hn := encPMAC0WordInput_level_polyTime ComputableInPolyTime.id'
  have hm := encPMAC0WordInput_message_polyTime ComputableInPolyTime.id'
  have hvalid := (computableInPolyTime_pmac0MessageWordValid hp hℓ hwidth).comp (hn.prod hm)
  have hblocks := ComputableInPolyTime.bitsCompleteRowsWithInput (hwidth.comp hn) hm
  have htagged := (ComputableInPolyTime.zipIdx encBits).comp
    (hblocks.listTakeWithInput (hℓ.comp hn))
  let EBlock := encProd encBits encUnary
  have hcaller := ComputableInPolyTime.fst encPMAC0WordInput EBlock
  have hlevel := hn.comp hcaller
  have htag := UHF.computableInPolyTime_xorHashTaggedWord (hℓ.comp hlevel)
    (ComputableInPolyTime.snd encPMAC0WordInput EBlock).fst'
    (ComputableInPolyTime.snd encPMAC0WordInput EBlock).snd'
  have hmask := (computableInPolyTime_pmac0MaskWordHash hp hℓ hwidth).comp
    (hlevel.prod ((encPMAC0WordInput_maskKey_polyTime hcaller).prod htag))
  have hreplies := ComputableInPolyTime.mapWithInput
    (f := fun d (block, i) => inner d.innerKey
      (pmac0MaskWordHash p ℓ width d.level d.maskKey (UHF.xorHashTaggedWord (ℓ d.level) block i)))
    htagged (hinner.comp ((encPMAC0WordInput_innerKey_polyTime hcaller).prod hmask))
  have hxor := ComputableInPolyTime.bitsXorWithInput (hdigest.comp hn) hreplies
  have hreply := houter.comp ((encPMAC0WordInput_outerKey_polyTime .id').prod hxor)
  exact .ite hvalid (hreply.bitsTakeWithInput (hout.comp hn)) (.const [])

/-- The deterministic evaluator agrees with the table interpretation for every
fixed key and input word, including the empty reply on malformed inputs. -/
theorem pmac0WordEval_eq_table (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (input : PMAC0WordInput) :
    let n := input.level
    pmac0WordEval p ℓ width digestWidth outWidth inner outer input =
      if pmac0MessageWordValid (p n) (ℓ n) (width n) input.message then
        (outer input.outerKey (List.ofFn (pmac0DigestFromTable (ℓ n) (width n)
          (fun q => BitString.ofList (digestWidth n)
            (inner input.innerKey (pmac0MaskWordHash p ℓ width n input.maskKey (List.ofFn q))))
          input.message))).take (outWidth n)
      else [] := by
  intro n
  unfold pmac0WordEval
  change (if pmac0MessageWordValid (p n) (ℓ n) (width n) input.message then _ else []) = _
  by_cases hv : pmac0MessageWordValid (p n) (ℓ n) (width n) input.message = true
  · simp only [hv, ite_true, pmac0DigestFromTable]
    let rows := BitString.listRows (input.message.length / width n) (width n) input.message
    have hblocks : ∀ block ∈ rows.take (ℓ n), block.length = width n :=
      fun _ h => BitString.length_of_mem_listRows (List.mem_of_mem_take h)
    rw [UHF.ofFn_xorHashWordFromTable_eq_listXor hblocks]
    refine congrArg (fun replies => (outer input.outerKey
      (BitString.listXor (digestWidth n) replies)).take (outWidth n)) ?_
    apply List.map_congr_left
    rintro ⟨block, i⟩ hi
    have hib : i < (rows.take (ℓ n)).length := by
      simpa only [Nat.zero_add] using List.snd_lt_add_of_mem_zipIdx hi
    have hlen : (UHF.xorHashTaggedWord (ℓ n) block i).length = ℓ n + width n := by
      rw [UHF.length_xorHashTaggedWord (hib.le.trans (List.length_take_le _ _)),
        hblocks block (List.fst_mem_of_mem_zipIdx hi)]
    simp only [BitString.ofFn_ofList hlen]
    rfl
  · simp [hv]

/-- Filling the tagged table with the encoded affine mask followed by a fixed inner
function gives the typed PMAC0 XOR digest on encoded messages. The mask-key word is
interpreted modulo the residue modulus. -/
private theorem pmac0DigestFromTable_masked_eq {p ℓ width digestWidth : ℕ} [NeZero p]
    (hwidth : 0 < width) (hfit : p ≤ 2 ^ width) (maskKey : List Bool)
    (F : List Bool → BitString digestWidth) (msg : {xs : List (ZMod p) // xs.length ≤ ℓ}) :
    pmac0DigestFromTable ℓ width (fun q =>
      F (pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) 0 maskKey (List.ofFn q)))
        (pmac0MessageWord width msg.val) =
      UHF.xorHash (fun block =>
        F (BitString.binaryWord width (pmac0MaskedBlock (BitString.binaryValue maskKey) block).val))
        msg := by
  let table : BitString (ℓ + width) → BitString digestWidth := fun q =>
    F (pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) 0 maskKey (List.ofFn q))
  let masked : ZMod p × Fin ℓ → BitString digestWidth := fun block =>
    F (BitString.binaryWord width (pmac0MaskedBlock (BitString.binaryValue maskKey) block).val)
  change pmac0DigestFromTable ℓ width table (pmac0MessageWord width msg.val) =
    UHF.xorHash masked msg
  have hword := run_pmac0DigestQueries_randomFunctionOracle (word := pmac0MessageWord width msg.val)
    table
  have htyped := run_pmac0DigestQueries hwidth hfit msg masked
    (randomFunctionOracle (ℓ + width) table) fun b i => by
      let block := BitString.binaryWord width b.val
      have hblock : block.length = width :=
        BitString.length_binaryWord ((ZMod.val_lt b).trans_le hfit)
      let request := UHF.xorHashTaggedWord ℓ block i.val
      have hlen : request.length = ℓ + width := by
        dsimp only [request]
        rw [UHF.length_xorHashTaggedWord i.isLt.le, hblock]
      have hreply : randomFunctionOracle (ℓ + width) table request =
          List.ofFn (table (BitString.ofList (ℓ + width) request)) := by
        simpa only [request, BitString.ofFn_ofList hblock] using
          UHF.randomFunctionOracle_xorHashTaggedWord table (BitString.ofList width block) i
      change randomFunctionOracle (ℓ + width) table request = List.ofFn (masked (b, i))
      rw [hreply]
      simp only [table, masked, BitString.ofFn_ofList hlen, pmac0MaskWordHash]
      dsimp only [request, block]
      rw [← ZMod.val_natCast, pmac0MaskedWord_tagged]
  exact List.ofFn_injective ((PFunctor.FreeM.pure_inj _ _).mp (hword.symm.trans htyped))

/-- At a positive fitted block width, deterministic word evaluation of an encoded
message gives the typed PMAC0 tag. The typed mask is the residue of the binary key
word. Inner replies are interpreted at the digest width and the outer reply is capped. -/
theorem pmac0WordEval_eq_pmac0 (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (n : ℕ) [NeZero (p n)]
    (hwidth : 0 < width n) (hfit : p n ≤ 2 ^ width n)
    (maskKey innerKey outerKey : List Bool) (msg : {xs : List (ZMod (p n)) // xs.length ≤ ℓ n}) :
    pmac0WordEval p ℓ width digestWidth outWidth inner outer
        ⟨n, maskKey, innerKey, outerKey, pmac0MessageWord (width n) msg.val⟩ =
      pmac0
        (fun key block => BitString.ofList (digestWidth n)
          (inner key (BitString.binaryWord (width n) block.val)))
        (fun key digest => (outer key (List.ofFn digest)).take (outWidth n))
        ⟨(BitString.binaryValue maskKey : ZMod (p n)), innerKey, outerKey⟩ msg := by
  rw [pmac0WordEval_eq_table]
  have hvalid : pmac0MessageWordValid (p n) (ℓ n) (width n)
      (pmac0MessageWord (width n) msg.val) = true :=
    (pmac0MessageWordValid_iff hfit).mpr ⟨msg.val, msg.property, rfl⟩
  simp only [hvalid, ite_true, pmac0]
  have hdigest := pmac0DigestFromTable_masked_eq hwidth hfit maskKey
    (fun block => BitString.ofList (digestWidth n) (inner innerKey block)) msg
  exact congrArg (fun digest => (outer outerKey (List.ofFn digest)).take (outWidth n)) hdigest

end Cslib.Crypto.PRF
