/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform probabilistic sampling of fixed-length byte lists

Samples a uniformly random `m`-byte `List Cslib.Crypto.Byte` by drawing `8 * m` fair bits via
`Cslib.BitString.sampleList` and decoding them with `Turing.MultiTapeTM.Decoder.byteList`.

## Main definitions

* `Cslib.Crypto.sampleBytes`: sample a uniform `m`-byte list in `ProbComp (List Byte)`.

## Main results

* `Cslib.Crypto.length_of_mem_support_sampleBytes`: every byte list in the support of
  `sampleBytes m` has length `m`.
* `Cslib.Crypto.map_encByteList_sampleBytes`: pushing `sampleBytes m` forward along `encByteList`
  yields `BitString.uniformList (8 * m)`.
* `Cslib.Crypto.isPPTOn_sampleBytes`: uniform strict-PPT certificate (`@[fun_prop,
  program_certificate]`) for `sampleBytes`.
* `Cslib.Crypto.map_take_sampleBytes`: taking the first `m` bytes of `sampleBytes (m + k)` yields
  `sampleBytes m`.
* `Cslib.Crypto.prob_sampleBytes_mem_image_le`: a uniform `nSeed`-byte sample lands in the image
  of `m`-byte strings under any function with probability at most `2^(8 * m) / 2^(8 * nSeed)`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Sample a uniform `m`-byte string by decoding `8 * m` fair bits via `Decoder.byteList`. -/
@[expose] noncomputable def sampleBytes (m : ℕ) : ProbComp (List Byte) :=
  Decoder.byteList.decode <$> BitString.sampleList (8 * m)

/-- Every byte string in the support of `sampleBytes m` has exact byte length `m`. -/
theorem length_of_mem_support_sampleBytes {m : ℕ} {bs : List Byte}
    (h : bs ∈ (ProbComp.eval (sampleBytes m)).support) : bs.length = m := by
  supp_cases h [sampleBytes, BitString.eval_sampleList] with ⟨w, hw, rfl⟩
  have hlen := BitString.length_of_mem_support_uniformList hw
  simp only [Decoder.byteList, FixedBytes.length_toList, hlen]
  omega

/-- Pushing `sampleBytes m` forward along `encByteList` recovers `BitString.uniformList (8 * m)`. -/
theorem map_encByteList_sampleBytes (m : ℕ) :
    (ProbComp.eval (sampleBytes m)).map encByteList = BitString.uniformList (8 * m) := by
  simp only [sampleBytes, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp]
  refine (PMF.bind_congr_on_support _ _ _ fun w hw => ?_).trans (PMF.map_id _)
  simp only [Function.comp_def, id_eq, ← (decByteList_eq_some_iff w (Decoder.byteList.decode w)).mp
    (by simp [decByteList, BitString.length_of_mem_support_uniformList hw])]

/-- Uniform strict-PPT certificate for `sampleBytes`. -/
@[fun_prop, program_certificate] theorem isPPTOn_sampleBytes :
    IsPPTOn encUnary encByteList sampleBytes := by
  have _ := Decoder.byteList.computableInPolyTime
  realize_ppt [sampleBytes]

/-- Taking the first `m` bytes of `sampleBytes (m + k)` yields the exact law `sampleBytes m`. -/
theorem map_take_sampleBytes (m k : ℕ) :
    (ProbComp.eval (sampleBytes (m + k))).map (List.take m) = ProbComp.eval (sampleBytes m) := by
  have henc : ((ProbComp.eval (sampleBytes (m + k))).map (List.take m)).map encByteList =
      (ProbComp.eval (sampleBytes m)).map encByteList := by
    rw [PMF.map_comp, map_encByteList_sampleBytes]
    have htake : encByteList ∘ List.take m = List.take (8 * m) ∘ encByteList :=
      funext fun xs => encByteList_take xs m
    rw [htake, ← PMF.map_comp, map_encByteList_sampleBytes,
      BitString.uniformList_take (by omega : 8 * m ≤ 8 * (m + k))]
  have hdec := congrArg (PMF.map Decoder.byteList.decode) henc
  have hid : Decoder.byteList.decode ∘ encByteList = id := funext Decoder.byteList_decode_enc
  rw [PMF.map_comp, hid, PMF.map_id, PMF.map_comp, hid, PMF.map_id] at hdec
  exact hdec

/-- Uniform-seed image-hit bound: the probability that a uniform `nSeed`-byte string lands in the
image of `m`-byte strings under any `f : List Byte → List Byte` is at most
`2^(8 * m) / 2^(8 * nSeed)`. -/
theorem prob_sampleBytes_mem_image_le (f : List Byte → List Byte) (m nSeed : ℕ) :
    ((ProbComp.eval (sampleBytes nSeed)).toOuterMeasure
        {s | ∃ w : List Byte, w.length = m ∧ f w = s}).toNNReal ≤
      (2 : ℝ≥0) ^ (8 * m) / (2 : ℝ≥0) ^ (8 * nSeed) := by
  classical
  let img : Finset (List Bool) :=
    Finset.univ.image fun r : BitString (8 * m) =>
      encByteList (f (Decoder.byteList.decode (List.ofFn r)))
  have hcard : img.card ≤ 2 ^ (8 * m) := by
    calc img.card ≤ (Finset.univ : Finset (BitString (8 * m))).card := Finset.card_image_le
      _ = 2 ^ (8 * m) := by simp [BitString]
  have hsub :
      {s : List Byte | ∃ w : List Byte, w.length = m ∧ f w = s} ⊆
        encByteList ⁻¹' (img : Set (List Bool)) := by
    rintro s ⟨w, hw, rfl⟩
    have hlen : (encByteList w).length = 8 * m := by rw [length_encByteList, hw]
    let r : BitString (8 * m) := fun i => (encByteList w)[i.val]'(by omega)
    have hr : List.ofFn r = encByteList w :=
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [r]
    simp only [Set.mem_preimage, Finset.mem_coe, img, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨r, by rw [hr, Decoder.byteList_decode_enc]⟩
  have hbound :
      (ProbComp.eval (sampleBytes nSeed)).toOuterMeasure
        {s | ∃ w : List Byte, w.length = m ∧ f w = s} ≤
      (((2 : ℝ≥0) ^ (8 * m) / (2 : ℝ≥0) ^ (8 * nSeed) : ℝ≥0) : ENNReal) :=
    calc (ProbComp.eval (sampleBytes nSeed)).toOuterMeasure
          {s | ∃ w : List Byte, w.length = m ∧ f w = s}
        ≤ (ProbComp.eval (sampleBytes nSeed)).toOuterMeasure
            (encByteList ⁻¹' (img : Set (List Bool))) :=
          (ProbComp.eval (sampleBytes nSeed)).toOuterMeasure.mono hsub
      _ = ((ProbComp.eval (sampleBytes nSeed)).map encByteList).toOuterMeasure
            (img : Set (List Bool)) :=
          (PMF.toOuterMeasure_map_apply encByteList _ _).symm
      _ = (BitString.uniformList (8 * nSeed)).toOuterMeasure (img : Set (List Bool)) := by
          rw [map_encByteList_sampleBytes]
      _ ≤ (img.card : ENNReal) * ((1 : ENNReal) / 2 ^ (8 * nSeed)) :=
          BitString.toOuterMeasure_uniformList_finset_le (8 * nSeed) img
      _ ≤ ((2 ^ (8 * m) : ℕ) : ENNReal) * ((1 : ENNReal) / 2 ^ (8 * nSeed)) :=
          mul_le_mul_left (Nat.cast_le.mpr hcard) _
      _ = (((2 : ℝ≥0) ^ (8 * m) / (2 : ℝ≥0) ^ (8 * nSeed) : ℝ≥0) : ENNReal) := by
          rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num)), ENNReal.coe_pow, ENNReal.coe_pow,
            ENNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat, one_div, div_eq_mul_inv]
  ennreal_to_nnreal [] using hbound

end Cslib.Crypto
