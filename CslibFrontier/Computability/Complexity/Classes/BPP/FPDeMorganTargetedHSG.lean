/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.GreedyDesignSize
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box Nisan–Wigderson targeted HSGs from `FP` De Morgan hardness and dense SAT refutation

This module builds two bridges around the targeted hitting-set / refutation framework of
[Chen, Tell, and Williams][ChenTellWilliams2023] (`TargetedHSGRefutation.lean`):

1. **Non-uniform `FP` De Morgan hardness ⇒ black-box NW targeted HSGs (all lengths and i.o.):**
   For any `F ∈ FP` whose extracted `⌊log₂ |y|⌋`-bit truth tables `ttSlice F y` require
   non-uniform De Morgan circuit size at least `2 ^ (γ * ⌊log₂ |y|⌋)` (`γ > 0`) on all
   sufficiently long inputs `y` (equivalent to worst-case `E` non-uniform De Morgan hardness),
   applying `padSentinel` together with the hardness-encoding compiler (`encodedProgramAt`) and
   black-box Nisan–Wigderson reconstruction yields `TargetedHSGExists`, hence via
   [ChenTellWilliams2023] `SingleWitnessRefuterExists`, `PromiseBPP encBits ⊆ PromiseP encBits`,
   and `BPP encBits = P encBits` (`targetedHSGExists_of_instanceWise_FP_deMorgan_hard`). An
   infinitely-often hardness hypothesis on slices of length `2 ^ e` yields
   `FrequentlyTargetedHSGExists` and `RP encBits ⊆ InfinitelyOften encBits (P encBits)`
   (`frequentlyTargetedHSG_of_instanceWise_FP_deMorgan_hard`). Unlike [ChenTell2021]'s uniform
   non-black-box reconstruction, both theorems take non-uniform hardness and use black-box NW
   reconstruction.
2. **White-box `Search-BPP ⊆ FP` dense SAT witness finder:**
   `SingleWitnessRefuterExists` yields a deterministic polynomial-time algorithm finding a
   satisfying assignment for every De Morgan circuit (`Boolean.encCircuit 1`) accepting at least
   half of its `2 ^ n` inputs (`exists_polyTime_deMorgan_dense_sat_finder_of_refutation`).

## Main definitions

* `Cslib.Complexity.ttSlice`: truth table on `⌊log₂ |y|⌋` bits extracted from `F y`.
* `Cslib.Complexity.padSentinel`: injective fixed-length sentinel padding `x ++ [true] ++ 0*`.

## Main results

* `Cslib.Complexity.length_padSentinel`, `Cslib.Complexity.padSentinel_injective`,
  `Cslib.Complexity.computableInPolyTime_padSentinel`: length, injectivity, and polynomial-time
  computability of sentinel padding.
* `Cslib.Complexity.targetedHSGExists_of_instanceWise_FP_deMorgan_hard`: non-uniform `FP`
  De Morgan hardness implies `TargetedHSGExists`, `SingleWitnessRefuterExists`,
  `PromiseBPP encBits ⊆ PromiseP encBits`, and `BPP encBits = P encBits`.
* `Cslib.Complexity.frequentlyTargetedHSG_of_instanceWise_FP_deMorgan_hard`: infinitely-often
  non-uniform `FP` De Morgan hardness implies `FrequentlyTargetedHSGExists` and
  `RP encBits ⊆ InfinitelyOften encBits (P encBits)`.
* `Cslib.Complexity.exists_polyTime_deMorgan_dense_sat_finder_of_refutation`:
  `SingleWitnessRefuterExists` implies a polynomial-time dense De Morgan SAT witness finder.

## References

* [L. Chen, R. Tell, *Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
  Instance-Wise*][ChenTell2021]
* [L. Chen, R. Tell, R. R. Williams, *Derandomization vs Refutation: A Unified Framework for
  Characterizing Derandomization*][ChenTellWilliams2023]
* [N. Nisan, A. Wigderson, *Hardness vs. Randomness*][NisanWigderson1994]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BinaryField Cslib.BitString Cslib.HardnessEncoding
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG
open Turing.MultiTapeTM Filter Finset

attribute [local irreducible] ComputableInO

/-! ### Truth-table slicing and injective sentinel padding -/

/-- Truth table on `Nat.log 2 y.length` bits extracted from the output bitstring `F y` via
little-endian bit indexing `BitString.equivFin`. -/
def ttSlice (F : List Bool → List Bool) (y : List Bool) :
    BooleanFunction (Nat.log 2 y.length) :=
  fun i => (F y).getD (BitString.equivFin (Nat.log 2 y.length) i).val false

/-- Unfolding rule for `ttSlice`. -/
@[simp]
theorem ttSlice_apply (F : List Bool → List Bool) (y : List Bool)
    (i : BitString (Nat.log 2 y.length)) :
    ttSlice F y i = (F y).getD (BitString.equivFin (Nat.log 2 y.length) i).val false := by
  rfl

/-- Sentinel-padded query string `x ++ [true] ++ 0^(len - (|x| + 1))` of length `len` (when
`|x| + 1 ≤ len`). Injectively embeds `x` into fixed-length slices. -/
def padSentinel (x : List Bool) (len : ℕ) : List Bool :=
  x ++ [true] ++ List.replicate (len - (x.length + 1)) false

/-- Unfolding rule for `padSentinel`. -/
@[simp]
theorem padSentinel_apply (x : List Bool) (len : ℕ) :
    padSentinel x len = x ++ [true] ++ List.replicate (len - (x.length + 1)) false := by
  rfl

/-- Exact length of `padSentinel x len` when `x.length + 1 ≤ len`. -/
theorem length_padSentinel {x : List Bool} {len : ℕ} (h : x.length + 1 ≤ len) :
    (padSentinel x len).length = len := by
  simp only [padSentinel, List.length_append, List.length_singleton, List.length_replicate]
  omega

/-- For fixed `len`, `padSentinel · len` is injective. -/
theorem padSentinel_injective (len : ℕ) {x₁ x₂ : List Bool}
    (heq : padSentinel x₁ len = padSentinel x₂ len) : x₁ = x₂ := by
  have hle : ∀ {a b : List Bool}, padSentinel a len = padSentinel b len → b.length ≤ a.length := by
    intro a b hab
    by_contra h
    have hidx := congrArg (·[b.length]?) hab
    have hsub : b.length - a.length = (b.length - (a.length + 1)) + 1 := by omega
    simp only [padSentinel, List.append_assoc, List.singleton_append] at hidx
    rw [List.getElem?_append_right (by omega), hsub, List.getElem?_cons_succ,
      List.getElem?_replicate,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hidx
    split_ifs at hidx
    cases hidx
  have hlen : x₁.length = x₂.length := le_antisymm (hle heq.symm) (hle heq)
  have htake := congrArg (List.take x₁.length) heq
  simpa only [padSentinel, List.append_assoc, List.take_left', hlen] using htake

/-- Computing `padSentinel (xFn a) (lenFn a)` runs in polynomial time whenever `xFn` is polytime
and `lenFn` is polytime in unary (hence polynomially bounded). -/
theorem computableInPolyTime_padSentinel {α : Type} {enc : α ↪ List Bool}
    {xFn : α → List Bool} {lenFn : α → ℕ}
    (hx : ComputableInPolyTime xFn enc encBits)
    (hlen : ComputableInPolyTime lenFn enc encUnary) :
    ComputableInPolyTime (fun a => padSentinel (xFn a) (lenFn a)) enc encBits := by
  polytime [padSentinel]

/-! ### Polynomial-time hardness-encoded evaluation on table slices -/

private theorem boundedBinaryValue_reverse_eq_lsbValue {cap : ℕ} {w : List Bool}
    (hlt : BitString.lsbValue w ≤ cap) :
    BitString.boundedBinaryValue cap w.reverse = BitString.lsbValue w := by
  rw [BitString.boundedBinaryValue_eq, ← BitString.lsbValue_eq_binaryValue_reverse,
    Nat.min_eq_right hlt]

private theorem computableInPolyTime_encodedProgFromTable {α : Type} {enc : α ↪ List Bool}
    (M : ℕ) (hM : 1 ≤ M) {bFn : α → ℕ} {tbl pref w : α → List Bool}
    (hb : ComputableInPolyTime bFn enc encUnary)
    (htbl : ComputableInPolyTime tbl enc encBits)
    (hpref : ComputableInPolyTime pref enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (h2b_bound : ComputableInPolyTime (fun a => 2 ^ (4 * bFn a)) enc encUnary)
    (h2mb_s_bound : ComputableInPolyTime (fun a => 2 ^ (M * bFn a + (pref a).length)) enc encUnary)
    (h2mb_bound : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ (M * bFn a)))
    (hb_pos : ∀ a, 1 ≤ bFn a) :
    ComputableInPolyTime
      (fun a => encodedProgramAt M (fun v => decide (v.length = M * bFn a) &&
        (tbl a).getD (BitString.lsbValue (pref a ++ v)) false) (w a) (bFn a))
      enc encBool := by
  open ComputableInPolyTime in
  have hMb : ComputableInPolyTime (fun a => M * bFn a) enc encUnary := by polytime
  have h4b : ComputableInPolyTime (fun a => 4 * bFn a) enc encUnary := by polytime
  have hE : ComputableInPolyTime (fun a => BitString.enumList (bFn a)) enc (encList encBits) :=
    bitsEnumList_of_polyBounded hb
      (h2mb_bound.mono fun a => Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hM))
  have hEn : ComputableInPolyTime (fun a => BitString.enumList (M * bFn a)) enc
      (encList encBits) :=
    bitsEnumList_of_polyBounded hMb h2mb_bound
  have htest_raw : ComputableInPolyTime
      (fun p : α × List Bool => (tbl p.1).getD
        (BitString.boundedBinaryValue (2 ^ (M * bFn p.1 + (pref p.1).length))
          (pref p.1 ++ p.2).reverse) false)
      (encProd enc encBits) encBool :=
    bitsGetDWithInput (htbl.comp (fst enc encBits))
      (bitsBoundedBinaryValueWithInput (h2mb_s_bound.comp (fst enc encBits))
        (bitsReverseWithInput (by polytime))) false
  have hpts_raw : ComputableInPolyTime
      (fun a => (BitString.enumList (M * bFn a)).filter fun z => (tbl a).getD
        (BitString.boundedBinaryValue (2 ^ (M * bFn a + (pref a).length))
          (pref a ++ z).reverse) false)
      enc (encList encBits) :=
    filterWithInput hEn htest_raw
  have hpts : ComputableInPolyTime
      (fun a => (BitString.enumList (M * bFn a)).filter fun z =>
        (decide ((z.take (M * bFn a)).length = M * bFn a) &&
          (tbl a).getD (BitString.lsbValue (pref a ++ z.take (M * bFn a))) false))
      enc (encList encBits) := by
    refine hpts_raw.of_enc_eq fun a => congrArg (encList encBits) ?_
    refine List.filter_congr fun z hz => ?_
    have hzlen := BitString.length_of_mem_enumList hz
    have hlt : BitString.lsbValue (pref a ++ z) ≤ 2 ^ (M * bFn a + (pref a).length) :=
      (BitString.lsbValue_lt _).le.trans_eq (by rw [List.length_append, hzlen, add_comm])
    rw [List.take_of_length_le hzlen.le, boundedBinaryValue_reverse_eq_lsbValue hlt]
    simp only [hzlen, decide_true, Bool.true_and]
  have hpow : ComputableInPolyTime (fun a => 2 ^ (4 * bFn a + 1)) enc encUnary :=
    (show ComputableInPolyTime (fun a => 2 * 2 ^ (4 * bFn a)) enc encUnary by polytime).of_enc_eq
      fun a => congrArg encUnary (by rw [pow_succ'])
  have hmod : ComputableInPolyTime (fun a => modulusBits (4 * bFn a)) enc encBits := by
    simpa only [modulusBits, Function.comp_def] using
      computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hpow.prod h4b))
  have htab : ComputableInPolyTime (fun a => fieldTable (4 * bFn a)) enc encTable :=
    computableInPolyTime_powerMulTable.comp hmod
  have hxs : ComputableInPolyTime
      (fun a => (List.range M).map (BitString.listBlock (4 * bFn a) (w a)))
      enc (encList encBits) := by
    polytime [BitString.listBlock]
  have hlde := computableInPolyTime_ldeVal' htab h4b hb (const M) hE hpts hxs
  have helse : ComputableInPolyTime
      (fun a => BitString.listDot (BitString.listBlock (4 * bFn a) (w a) M)
        (ldeVal (fieldTable (4 * bFn a)) (4 * bFn a) (bFn a) M (BitString.enumList (bFn a))
          ((BitString.enumList (M * bFn a)).filter fun z =>
            (decide ((z.take (M * bFn a)).length = M * bFn a) &&
              (tbl a).getD (BitString.lsbValue (pref a ++ z.take (M * bFn a))) false))
          ((List.range M).map (BitString.listBlock (4 * bFn a) (w a)))))
      enc encBool :=
    bitsListDot (by polytime [BitString.listBlock]) hlde
  exact helse.of_enc_eq fun a => congrArg encBool <| by
    unfold encodedProgramAt encodedProgramFromPts
    have hne : bFn a ≠ 0 := Nat.ne_of_gt (hb_pos a)
    simp only [hne, ↓reduceIte]
    rfl

/-! ### Instance-wise `FP` De Morgan hardness ⇒ black-box NW targeted HSGs -/

private theorem encodedSlice_ofFn (L : Language Bool) (M N : ℕ) (w : BitString N) :
    encodedSlice L M (List.ofFn w).length (fun i => (List.ofFn w)[i]) =
      encodedSlice L M N w := by
  have hgen : ∀ (k : ℕ) (hk : k = N) (u : BitString k),
      (∀ i : Fin k, u i = w ⟨i.val, hk ▸ i.isLt⟩) →
      encodedSlice L M k u = encodedSlice L M N w := by
    rintro k rfl u hu
    congr 1
    funext i
    exact hu i
  exact hgen _ List.length_ofFn _ fun i => by simp

private theorem complexity_cast_eq {n m : ℕ} (h : n = m) (f : BooleanFunction m) :
    complexity Boolean.interpretation
        (single fun w : BitString n => f (fun j => w (Fin.cast h.symm j))) =
      complexity Boolean.interpretation (single f) := by
  subst h
  rfl

private theorem two_mul_add_three_le_two_pow {u : ℕ} (hu : 5 ≤ u) :
    2 * (u - 1) + 3 ≤ 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt 5 k with hk | hk
    · have := ih hk
      rw [pow_succ']
      omega
    · have hk4 : k = 4 := by omega
      subst hk4
      decide

private theorem nwHit_of_tableSliceHard {M u b_len ℓ_seed p_eval : ℕ}
    (tbl pref : List Bool)
    (hM : 1 ≤ M) (hu5 : 5 ≤ u) (hb_pos : 1 ≤ b_len) (h50 : 50 * (4 * u) ≤ b_len + 1)
    (hsch : (2 ^ 27 * M ^ 3 + 4608 * M + 128) * b_len ^ 6 ≤ 2 ^ (b_len / 4))
    (hp_le : p_eval ≤ 2 ^ u)
    (h10 : 10 * (4 * (M + 1) * b_len) ^ 2 < ℓ_seed * (u - 1))
    (htbl_hard : 2 ^ (40 * b_len) ≤ complexity Boolean.interpretation
      (single (Language.slice {w : List Bool | w.length = M * b_len ∧
        tbl.getD (BitString.lsbValue (pref ++ w)) false = true} (M * b_len))))
    (V_slice : BooleanFunction p_eval)
    (hV_comp : complexity Boolean.interpretation (single V_slice) ≤ 2 ^ u)
    (hdens : 2 ^ p_eval ≤ 2 * #{r : BitString p_eval | V_slice r = true}) :
    ∃ r ∈ (BitString.enumList ℓ_seed).map (fun z =>
        NisanWigderson.listGenerator
          (fun w => encodedProgramAt M (fun v =>
            decide (v.length = M * b_len) && tbl.getD (BitString.lsbValue (pref ++ v)) false)
            w b_len)
          (4 * (M + 1) * b_len)
          ((NisanWigderson.greedyMasks ℓ_seed (4 * (M + 1) * b_len) (u - 1)).take p_eval) z),
      r.length = p_eval ∧ V_slice (BitString.ofList p_eval r) = true := by
  let L_x : Language Bool := {w | w.length = M * b_len ∧
    tbl.getD (BitString.lsbValue (pref ++ w)) false = true}
  let g_x : List Bool → Bool := fun v =>
    decide (v.length = M * b_len) && tbl.getD (BitString.lsbValue (pref ++ v)) false
  have hg_x : ∀ v, v ∈ L_x ↔ g_x v = true := fun v => by
    simp only [L_x, g_x, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  set N_enc := 4 * (M + 1) * b_len
  have hb_eq : blockLength M N_enc = b_len :=
    Nat.mul_div_cancel_left _ (by positivity : 0 < 4 * (M + 1))
  have hhard_enc : IsAverageCaseHard (encodedSlice L_x M N_enc) (2 ^ (4 * u)) :=
    isAverageCaseHard_encodedSlice_of hM (hb_eq ▸ hb_pos) (hb_eq ▸ hsch) (hb_eq ▸ h50)
      (hb_eq ▸ htbl_hard)
  have hdn : u - 1 < N_enc := by
    have h8b : 8 * b_len ≤ N_enc := by
      dsimp only [N_enc]
      nlinarith
    omega
  have hlen_masks : p_eval ≤ (NisanWigderson.greedyMasks ℓ_seed N_enc (u - 1)).length :=
    (by rwa [Nat.sub_add_cancel (by omega)] : p_eval ≤ 2 ^ ((u - 1) + 1)).trans
      (NisanWigderson.two_pow_succ_le_length_greedyMasks hdn h10)
  let Des := NisanWigderson.Design.greedy ℓ_seed N_enc (u - 1) p_eval hlen_masks
  have h32 : 32 ≤ 2 ^ u :=
    (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right two_pos hu5
  have h4 : 2 ^ (4 * u) = 2 ^ u * (2 ^ u * (2 ^ u * 2 ^ u)) := by
    rw [show 4 * u = u + (u + (u + u)) by ring, pow_add, pow_add, pow_add]
  have h2_3u : 2 ^ u + 1 + p_eval * (2 ^ (u - 1) * (2 * (u - 1) + 3) + 1) + 1 ≤
      2 ^ (4 * u) := by
    have hp1 : p_eval * (2 ^ (u - 1) * (2 * (u - 1) + 3) + 1) ≤ 2 ^ u * (2 ^ u * 2 ^ u + 1) :=
      Nat.mul_le_mul hp_le (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
          (two_mul_add_three_le_two_pow hu5)) 1)
    have hpos : 1 ≤ 2 ^ u * 2 ^ u := Nat.mul_pos (Nat.two_pow_pos u) (Nat.two_pow_pos u)
    have hfinal : 2 ^ u * (2 ^ u * 2 ^ u + 3) ≤ 2 ^ (4 * u) :=
      h4 ▸ Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have hm_lt : (p_eval : ℝ) < (1 / 6 : ℝ) * ((2 ^ (4 * u) : ℕ) : ℝ) := by
    have h6 : 6 * p_eval < 2 ^ (4 * u) := by
      have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
      have h6lt : 6 < 2 ^ u * (2 ^ u * 2 ^ u) := by nlinarith
      rw [h4]
      exact (Nat.mul_le_mul_left 6 hp_le).trans_lt (by
        rw [Nat.mul_comm 6]
        exact Nat.mul_lt_mul_of_pos_left h6lt hpos)
    cast_linarith
  have hgap := NisanWigderson.abs_card_div_sub_card_div_lt Des hhard_enc h2_3u hm_lt V_slice hV_comp
  have hreal_dense : (1 / 2 : ℝ) ≤
      (#{r : BitString p_eval | V_slice r = true} : ℝ) / (2 : ℝ) ^ p_eval := by
    rw [le_div_iff₀ (by positivity)]
    cast_linarith
  have hgen_pos : (0 : ℝ) <
      (#{z : BitString ℓ_seed |
        V_slice (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) = true} : ℝ) /
        (2 : ℝ) ^ ℓ_seed := by
    rcases abs_sub_lt_iff.1 hgap with ⟨_, hlt⟩
    linarith
  have hcard_pos : 0 < #{z : BitString ℓ_seed |
      V_slice (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) = true} := by
    by_contra h0
    rw [show #{z : BitString ℓ_seed |
        V_slice (NisanWigderson.generator Des (encodedSlice L_x M N_enc) z) = true} = 0 by omega,
      Nat.cast_zero, zero_div] at hgen_pos
    exact lt_irrefl _ hgen_pos
  obtain ⟨z, hz⟩ := Finset.card_pos.1 hcard_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  refine ⟨NisanWigderson.listGenerator (fun w => encodedProgramAt M g_x w b_len)
    N_enc ((NisanWigderson.greedyMasks ℓ_seed N_enc (u - 1)).take p_eval) (List.ofFn z),
    List.mem_map.2 ⟨List.ofFn z, BitString.mem_enumList.2 List.length_ofFn, rfl⟩,
    by simp [NisanWigderson.listGenerator, hlen_masks], ?_⟩
  have hprog : (fun w : BitString N_enc => encodedProgramAt M g_x (List.ofFn w) b_len) =
      encodedSlice L_x M N_enc := by
    funext w
    have h3 : encodedProgram M g_x (List.ofFn w) N_enc =
        encodedProgram M g_x (List.ofFn w) (List.ofFn w).length := by
      rw [List.length_ofFn]
    rw [← hb_eq, ← encodedProgram, h3, encodedProgram_eq hg_x M (List.ofFn w), encodedSlice_ofFn]
  rw [NisanWigderson.listGenerator_take_greedyMasks hlen_masks, hprog, BitString.ofList_ofFn]
  exact hz

private theorem fin_cons_append_eq {s n : ℕ} (b : Bool) (z₀ : BitString s) (w : BitString n) :
    (fun i : Fin (s + 1 + n) =>
      (Fin.cons b (Fin.append z₀ w) : BitString (s + n + 1))
        (Fin.cast (by omega : s + 1 + n = s + n + 1) i)) =
      Fin.append (Fin.cons b z₀) w := by
  ext ⟨_ | k, hk⟩
  · have h0 : (Fin.cast (by omega : s + 1 + n = s + n + 1) ⟨0, hk⟩ : Fin (s + n + 1)) = 0 := rfl
    have h1 : Fin.append (Fin.cons b z₀) w ⟨0, hk⟩ =
        (Fin.cons b z₀ : BitString (s + 1)) 0 := by
      simp only [Fin.append, Fin.addCases, Nat.zero_lt_succ, ↓reduceDIte]
      rfl
    rw [h0, Fin.cons_zero, h1, Fin.cons_zero]
  · have hcast : (Fin.cast (by omega : s + 1 + n = s + n + 1) ⟨k + 1, hk⟩ : Fin (s + n + 1)) =
        Fin.succ ⟨k, by omega⟩ := rfl
    rw [hcast, Fin.cons_succ]
    by_cases hks : k < s
    · have hk1 : k + 1 < s + 1 := by omega
      have hr : Fin.append (Fin.cons b z₀) w ⟨k + 1, hk⟩ =
          (Fin.cons b z₀ : BitString (s + 1)) (Fin.succ ⟨k, hks⟩) := by
        simp [Fin.append, Fin.addCases, hk1]
      rw [hr, Fin.cons_succ]
      simp [Fin.append, Fin.addCases, hks]
    · have hk1 : ¬ k + 1 < s + 1 := by omega
      simp [Fin.append, Fin.addCases, hks, hk1]

private theorem exists_prefix_complexity_ge :
    ∀ {s n : ℕ} (f : BitString (s + n) → Bool),
      ∃ z₀ : BitString s,
        complexity Boolean.interpretation (single f) + 4 ≤
          2 ^ s * (complexity Boolean.interpretation (single fun w : BitString n =>
            f (Fin.append z₀ w)) + 4)
  | 0, n, f => by
    refine ⟨Fin.elim0, ?_⟩
    have hcast : (fun w : BitString n => f (Fin.append Fin.elim0 w)) =
        fun w => f (fun i => w (Fin.cast (zero_add n) i)) := by
      funext w
      congr 1
      ext i
      simp [Fin.append, Fin.addCases]
    rw [hcast, complexity_cast_eq (zero_add n).symm f, pow_zero, one_mul]
  | s + 1, n, f => by
    let restrict (b : Bool) : BitString (s + n) → Bool := fun u =>
      f (fun i => (Fin.cons b u : BitString (s + n + 1))
        (Fin.cast (by omega : s + 1 + n = s + n + 1) i))
    have hsplit : f = fun x : BitString (s + 1 + n) =>
        if x ⟨0, by omega⟩ then restrict true (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩)
        else restrict false (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩) := by
      funext x
      cases h0 : x ⟨0, by omega⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, restrict]
      · congr 1
        ext ⟨_ | k, hk⟩
        · simpa [Fin.cons_zero] using h0.symm
        · rfl
      · congr 1
        ext ⟨_ | k, hk⟩
        · simpa [Fin.cons_zero] using h0.symm
        · rfl
    have hite := complexity_ite_le
      (fun x : BitString (s + 1 + n) => x ⟨0, by omega⟩)
      (fun x => restrict true (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩))
      (fun x => restrict false (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩))
    rw [← hsplit] at hite
    have hsel : complexity Boolean.interpretation
        (single fun x : BitString (s + 1 + n) => x ⟨0, by omega⟩) ≤ 0 := by
      simpa only [Circuit.size_wiring] using complexity_le_of_computes
        (I := Boolean.interpretation)
        (Circuit.wiring Boolean.signature fun _ : Fin 1 => (⟨0, by omega⟩ : Fin (s + 1 + n)))
        fun x => funext fun o => by simp [Circuit.eval_wiring, single]
    have hproj_le (g : BitString (s + n) → Bool) : complexity Boolean.interpretation
        (single fun x : BitString (s + 1 + n) =>
          g (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩)) ≤
        complexity Boolean.interpretation (single g) := by
      have hin : complexity Boolean.interpretation
          (fun (x : BitString (s + 1 + n)) (j : Fin (s + n)) => x ⟨j.val + 1, by omega⟩) ≤ 0 := by
        simpa only [Circuit.size_wiring] using complexity_le_of_computes
          (I := Boolean.interpretation)
          (Circuit.wiring Boolean.signature fun j : Fin (s + n) =>
            (⟨j.val + 1, by omega⟩ : Fin (s + 1 + n)))
          fun x => funext fun j => by simp [Circuit.eval_wiring]
      have h := complexity_comp_le (I := Boolean.interpretation)
        (fun (x : BitString (s + 1 + n)) (j : Fin (s + n)) => x ⟨j.val + 1, by omega⟩) (single g)
      have heq_comp : (single g ∘
          fun (x : BitString (s + 1 + n)) (j : Fin (s + n)) => x ⟨j.val + 1, by omega⟩) =
          single fun x : BitString (s + 1 + n) =>
            g (fun j : Fin (s + n) => x ⟨j.val + 1, by omega⟩) := rfl
      rw [heq_comp] at h
      omega
    have hstep (b : Bool) (hfb : complexity Boolean.interpretation (single f) + 4 ≤
        2 * (complexity Boolean.interpretation (single (restrict b)) + 4)) :
        ∃ z : BitString (s + 1), complexity Boolean.interpretation (single f) + 4 ≤
          2 ^ (s + 1) * (complexity Boolean.interpretation
            (single fun w : BitString n => f (Fin.append z w)) + 4) := by
      obtain ⟨z₀, hz₀⟩ := exists_prefix_complexity_ge (restrict b)
      refine ⟨Fin.cons b z₀, ?_⟩
      have heq : (fun w : BitString n => f (Fin.append (Fin.cons b z₀) w)) =
          fun w => restrict b (Fin.append z₀ w) := funext fun w => by
        rw [← fin_cons_append_eq]
      calc complexity Boolean.interpretation (single f) + 4
          ≤ 2 * (complexity Boolean.interpretation (single (restrict b)) + 4) := hfb
        _ ≤ 2 * (2 ^ s * (complexity Boolean.interpretation
              (single fun w : BitString n => restrict b (Fin.append z₀ w)) + 4)) :=
            Nat.mul_le_mul_left 2 hz₀
        _ = 2 ^ (s + 1) * (complexity Boolean.interpretation
              (single fun w : BitString n => f (Fin.append (Fin.cons b z₀) w)) + 4) := by
            rw [heq, pow_succ', mul_assoc]
    have ht_le := hproj_le (restrict true)
    have hf_le := hproj_le (restrict false)
    by_cases hcmp : complexity Boolean.interpretation (single (restrict true)) ≤
        complexity Boolean.interpretation (single (restrict false))
    · exact hstep false (by omega)
    · exact hstep true (by omega)

private theorem two_pow_le_mul_pow_of_le_log (C₀ A₀ : ℕ) {e : ℕ → ℕ}
    (he : ∀ n, e n ≤ C₀ * Nat.log 2 n + A₀) (n : ℕ) :
    2 ^ e n ≤ 2 ^ A₀ * (n + 1) ^ C₀ := by
  have h2l : 2 ^ Nat.log 2 n ≤ n + 1 := by
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · exact (Nat.pow_log_le_self 2 hne).trans (Nat.le_succ _)
  calc 2 ^ e n ≤ 2 ^ (C₀ * Nat.log 2 n + A₀) := Nat.pow_le_pow_right two_pos (he n)
    _ = 2 ^ A₀ * (2 ^ Nat.log 2 n) ^ C₀ := by
        rw [pow_add, mul_comm C₀, pow_mul, mul_comm (2 ^ A₀)]
    _ ≤ 2 ^ A₀ * (n + 1) ^ C₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2l C₀)

private structure FPNWRun where
  x : List Bool
  masks : List (List Bool)
  seed : List Bool

private enc_structure encFPNWRun : FPNWRun where
  x : encBits,
  masks : (encList encBits),
  seed : encBits

private def fpNWGenRow (F : List Bool → List Bool) (M_blk K : ℕ) (pr : ℕ × List Bool)
    (r : FPNWRun) : List Bool :=
  let b := K * (Nat.log 2 r.x.length + 1) + r.x.length % K
  let tbl := F (padSentinel r.x (2 ^ (M_blk * b + pr.1)))
  let g := fun v => decide (v.length = M_blk * b) &&
    tbl.getD (BitString.lsbValue (pr.2 ++ v)) false
  NisanWigderson.listGenerator (fun w => encodedProgramAt M_blk g w b)
    (4 * (M_blk + 1) * b) r.masks r.seed

private def fpNWMasks (M_blk D_max C_off K q_seed : ℕ) (p : Polynomial ℕ)
    (x : List Bool) : List (List Bool) :=
  let u := D_max * (Nat.log 2 x.length + 1) + C_off
  let b := K * (Nat.log 2 x.length + 1) + x.length % K
  let seed := (20 * q_seed ^ 2 + 1) * u
  (NisanWigderson.greedyMasks seed (4 * (M_blk + 1) * b) (u - 1)).take (p.eval x.length)

private def fpNWHsgSingle (F : List Bool → List Bool) (M_blk D_max C_off K q_seed : ℕ)
    (p : Polynomial ℕ) (pr : ℕ × List Bool) (x : List Bool) : List (List Bool) :=
  let u := D_max * (Nat.log 2 x.length + 1) + C_off
  let seed := (20 * q_seed ^ 2 + 1) * u
  (BitString.enumList seed).map fun z =>
    fpNWGenRow F M_blk K pr ⟨x, fpNWMasks M_blk D_max C_off K q_seed p x, z⟩

private def fpNWHsg (F : List Bool → List Bool) (M_blk D_max C_off K q_seed : ℕ)
    (p : Polynomial ℕ) (pairs : List (ℕ × List Bool)) (x : List Bool) : List (List Bool) :=
  pairs.flatMap fun pr => fpNWHsgSingle F M_blk D_max C_off K q_seed p pr x

private theorem computableInPolyTime_fpNW_gen {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits)
    (M K : ℕ) (hM : 1 ≤ M) (hK1 : 1 ≤ K)
    (pr : ℕ × List Bool) (hpr_len : pr.2.length = pr.1) :
    ComputableInPolyTime (fpNWGenRow F M K pr) encFPNWRun encBits := by
  let bFn : List Bool → ℕ := fun x => K * (Nat.log 2 x.length + 1) + x.length % K
  open ComputableInPolyTime in
  let encStep := encProd encFPNWRun encBits
  have hxS : ComputableInPolyTime (fun p : FPNWRun × List Bool => p.1.x) encStep encBits := by
    fun_prop
  have hbS : ComputableInPolyTime (fun p : FPNWRun × List Bool => bFn p.1.x) encStep encUnary := by
    dsimp only [bFn]
    fun_prop
  have h2mb_s_S : ComputableInPolyTime
      (fun p : FPNWRun × List Bool => 2 ^ (M * bFn p.1.x + pr.1)) encStep encUnary :=
    binary_to_unary_bounded (by fun_prop)
      (by fun_prop : ComputableInPolyTime
        (fun p : FPNWRun × List Bool => 2 ^ (2 * M * K + pr.1) * (p.1.x.length + 1) ^ (M * K))
        encStep encUnary)
      (fun p => two_pow_le_mul_pow_of_le_log (M * K) (2 * M * K + pr.1)
        (e := fun n => M * (K * (Nat.log 2 n + 1) + n % K) + pr.1)
        (fun n => by
          have := Nat.mod_lt n hK1
          nlinarith) p.1.x.length)
  have htblS : ComputableInPolyTime
      (fun p : FPNWRun × List Bool => F (padSentinel p.1.x (2 ^ (M * bFn p.1.x + pr.1))))
      encStep encBits :=
    hF.comp (computableInPolyTime_padSentinel hxS h2mb_s_S)
  have h2_4b_S : ComputableInPolyTime (fun p : FPNWRun × List Bool => 2 ^ (4 * bFn p.1.x))
      encStep encUnary :=
    binary_to_unary_bounded (by fun_prop)
      (by fun_prop : ComputableInPolyTime
        (fun p : FPNWRun × List Bool => 2 ^ (8 * K) * (p.1.x.length + 1) ^ (4 * K))
        encStep encUnary)
      (fun p => two_pow_le_mul_pow_of_le_log (4 * K) (8 * K)
        (e := fun n => 4 * (K * (Nat.log 2 n + 1) + n % K))
        (fun n => by
          have := Nat.mod_lt n hK1
          nlinarith) p.1.x.length)
  have h2mb_poly_S : PolyBounded (fun p : FPNWRun × List Bool => (encStep p).length)
      (fun p => 2 ^ (M * bFn p.1.x)) := by
    refine (PolyBounded.of_polynomiallyBounded _
      (by fun_prop : PolynomiallyBounded fun n =>
        2 ^ (2 * M * K) * (n + 1) ^ (M * K))).mono fun p => ?_
    have hlen_le : p.1.x.length ≤ (encStep p).length := by
      dsimp only [encStep]
      enc_len [encFPNWRun_apply]
    exact (two_pow_le_mul_pow_of_le_log (M * K) (2 * M * K)
      (e := fun n => M * (K * (Nat.log 2 n + 1) + n % K))
      (fun n => by
        have := Nat.mod_lt n hK1
        nlinarith) p.1.x.length).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_le 1) _))
  have hw_S : ComputableInPolyTime
      (fun p : FPNWRun × List Bool =>
        (NisanWigderson.restrictMask p.2 p.1.seed).take (4 * (M + 1) * bFn p.1.x))
      encStep encBits := by
    have _ := NisanWigderson.computableInPolyTime_restrictMask
    polytime [encStep]
  have h2mb_s_S' : ComputableInPolyTime
      (fun p : FPNWRun × List Bool => 2 ^ (M * bFn p.1.x + pr.2.length)) encStep encUnary :=
    h2mb_s_S.of_enc_eq fun _ => congrArg encUnary (by rw [hpr_len])
  have hstep := computableInPolyTime_encodedProgFromTable M hM hbS htblS
    (const pr.2) hw_S h2_4b_S h2mb_s_S' h2mb_poly_S fun _ =>
      (Nat.mul_pos hK1 (Nat.succ_pos _)).trans_le (Nat.le_add_right _ _)
  unfold fpNWGenRow NisanWigderson.listGenerator
  exact mapToBitsWithInput (by fun_prop) hstep

private theorem computableInPolyTime_fpNW_hsg {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits)
    (M D_max C_off K q_seed : ℕ) (hM : 1 ≤ M) (hK1 : 1 ≤ K)
    (p : Polynomial ℕ) (pairs : List (ℕ × List Bool))
    (hpairs_s : ∀ pr ∈ pairs, pr.1 < M ∧ pr.2.length = pr.1) :
    ComputableInPolyTime (fpNWHsg F M D_max C_off K q_seed p pairs) encBits (encList encBits) := by
  let uFn : List Bool → ℕ := fun x => D_max * (Nat.log 2 x.length + 1) + C_off
  let bFn : List Bool → ℕ := fun x => K * (Nat.log 2 x.length + 1) + x.length % K
  let seedFn : List Bool → ℕ := fun x => (20 * q_seed ^ 2 + 1) * uFn x
  open ComputableInPolyTime in
  have hu : ComputableInPolyTime uFn encBits encUnary := by
    dsimp only [uFn]
    polytime
  have hb : ComputableInPolyTime bFn encBits encUnary := by
    dsimp only [bFn]
    polytime
  have hseed : ComputableInPolyTime seedFn encBits encUnary := by
    dsimp only [seedFn]
    polytime
  have h2seed_poly : PolyBounded (fun x : List Bool => x.length) (fun x => 2 ^ seedFn x) :=
    (PolyBounded.of_polynomiallyBounded _
      (by fun_prop : PolynomiallyBounded fun n =>
        2 ^ ((20 * q_seed ^ 2 + 1) * (D_max + C_off)) *
          (n + 1) ^ ((20 * q_seed ^ 2 + 1) * D_max))).mono fun x =>
      two_pow_le_mul_pow_of_le_log ((20 * q_seed ^ 2 + 1) * D_max)
        ((20 * q_seed ^ 2 + 1) * (D_max + C_off))
        (e := fun n => (20 * q_seed ^ 2 + 1) * (D_max * (Nat.log 2 n + 1) + C_off))
        (fun n => by nlinarith) x.length
  have hmasks : ComputableInPolyTime (fpNWMasks M D_max C_off K q_seed p) encBits
      (encList encBits) :=
    (listTakeWithInput
      (NisanWigderson.computableInPolyTime_greedyMasks hseed
        (by polytime : ComputableInPolyTime (fun x => 4 * (M + 1) * bFn x) encBits encUnary)
        (by polytime : ComputableInPolyTime (fun x => uFn x - 1) encBits encUnary)
        h2seed_poly)
      (by polytime : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits
        encUnary)).of_enc_eq fun x =>
        congrArg (encList encBits) (by
          dsimp only [Function.comp_def, fpNWMasks, seedFn, uFn, bFn])
  have hseeds : ComputableInPolyTime (fun x => BitString.enumList (seedFn x))
      encBits (encList encBits) :=
    bitsEnumList_of_polyBounded hseed h2seed_poly
  have hrun : ComputableInPolyTime
      (fun q : (List Bool × List (List Bool)) × List Bool => FPNWRun.mk q.1.1 q.1.2 q.2)
      (encProd (encProd encBits (encList encBits)) encBits) encFPNWRun := by
    polytime
  have hpar : ComputableInPolyTime
      (fun x : List Bool => (x, fpNWMasks M D_max C_off K q_seed p x))
      encBits (encProd encBits (encList encBits)) := by
    polytime
  have h_one (pr : ℕ × List Bool) (hpr : pr.2.length = pr.1) :
      ComputableInPolyTime (fpNWHsgSingle F M D_max C_off K q_seed p pr)
        encBits (encList encBits) :=
    ((mapWithInput (f := fun (q : List Bool × List (List Bool)) (z : List Bool) =>
        fpNWGenRow F M K pr ⟨q.1, q.2, z⟩)
      (hseeds.comp (fst encBits (encList encBits)))
      ((computableInPolyTime_fpNW_gen hF M K hM hK1 pr hpr).comp hrun)).comp hpar).of_enc_eq
      fun x => congrArg (encList encBits) (by
        dsimp only [Function.comp_def, fpNWHsgSingle, seedFn, uFn])
  induction pairs with
  | nil =>
    exact (const []).of_enc_eq fun x => congrArg (encList encBits) (by
      dsimp only [fpNWHsg]
      exact List.flatMap_nil)
  | cons hd tl ih =>
    have hhd := h_one hd (hpairs_s hd (List.mem_cons_self ..)).2
    have htl := ih fun pr hpr => hpairs_s pr (List.mem_cons_of_mem _ hpr)
    exact ((listAppend encBits).comp (hhd.prod htl)).of_enc_eq fun x =>
      congrArg (encList encBits) (by
        dsimp only [Function.comp_def, fpNWHsg]
        exact List.flatMap_cons)

private theorem exists_fpNW_schedule {γ : ℝ} (hγ : 0 < γ) (y₀ : ℕ)
    (p : Polynomial ℕ) {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    ∃ (M_blk D_max C_off K q_seed : ℕ) (L' : Language Bool),
      1 ≤ M_blk ∧ (40 : ℝ) ≤ γ * (M_blk : ℝ) ∧
      1 ≤ D_max ∧ 5 ≤ C_off ∧ y₀ ≤ C_off ∧ 200 * (D_max + C_off) ≤ K ∧
      8 * (M_blk + 1) * K ≤ q_seed ∧
      (∀ x r, V (x, r) = true ↔ encProd encBits encBits (x, r) ∈ L') ∧
      (∀ n, complexity Boolean.interpretation (single (L'.slice (2 * n + 1 + p.eval n))) + 2 ≤
        2 ^ (D_max * (Nat.log 2 n + 1) + C_off)) ∧
      (∀ n, p.eval n ≤ 2 ^ (D_max * (Nat.log 2 n + 1) + C_off)) ∧
      (∀ b_len, K ≤ b_len →
        (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) * b_len ^ 6 ≤ 2 ^ (b_len / 4)) := by
  set M_blk := blockFactor γ
  have hM1 : 1 ≤ M_blk := by
    dsimp only [M_blk, blockFactor]
    omega
  have hγM : (40 : ℝ) ≤ γ * (M_blk : ℝ) := by
    have hceil := (div_le_iff₀ hγ).1 (Nat.le_ceil (40 / γ))
    have hle : ((⌈40 / γ⌉₊ : ℕ) : ℝ) ≤ (M_blk : ℝ) := by
      dsimp only [M_blk, blockFactor]
      cast_linarith
    nlinarith
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ :=
    fun N => complexity Boolean.interpretation (single (L'.slice (2 * N + 1 + p.eval N)))
  have hTc : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
  obtain ⟨C_B, d_B, hCB⟩ := polynomiallyBounded_iff_le.1
    (by fun_prop : PolynomiallyBounded fun N => Tc N + 2 + p.eval N)
  obtain ⟨k_sch, hk_sch⟩ := eventually_atTop.1 (PolynomiallyBounded.eventually_lt_two_pow
    (by fun_prop : PolynomiallyBounded fun k =>
      (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) * (4 * (k + 1)) ^ 6))
  set D_max := d_B + 1
  set C_off := max 5 (max y₀ (max k_sch (Nat.log 2 (C_B + 1) + 2)))
  set K := 200 * (D_max + C_off)
  set q_seed := 8 * (M_blk + 1) * K
  have hbound (n : ℕ) : C_B * (n + 1) ^ d_B ≤ 2 ^ (D_max * (Nat.log 2 n + 1) + C_off) := by
    have hlog_n : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)
    have hd : (n + 1) ^ d_B ≤ 2 ^ (D_max * (Nat.log 2 n + 1)) := by
      refine (Nat.pow_le_pow_left hlog_n d_B).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by
        dsimp only [D_max]
        nlinarith)
    have hC : C_B ≤ 2 ^ C_off := by
      have hc : Nat.log 2 (C_B + 1) + 1 ≤ C_off := by omega
      exact (Nat.le_succ C_B).trans
        ((Nat.lt_pow_succ_log_self one_lt_two (C_B + 1)).le.trans
          (Nat.pow_le_pow_right two_pos hc))
    have hmul := Nat.mul_le_mul hC hd
    rwa [← pow_add, add_comm C_off] at hmul
  refine ⟨M_blk, D_max, C_off, K, q_seed, L', hM1, hγM, by omega, by omega, by omega, le_rfl,
    le_rfl, fun x r => hVL' (x, r), ?_, ?_, fun b_len hb_len => ?_⟩
  · intro n
    have h1 : complexity Boolean.interpretation
        (single (L'.slice (2 * n + 1 + p.eval n))) + 2 + p.eval n ≤ C_B * (n + 1) ^ d_B := hCB n
    have := hbound n
    omega
  · intro n
    have h1 := hCB n
    have := hbound n
    omega
  have hlt := hk_sch (b_len / 4) (by omega)
  have h4 : b_len ≤ 4 * (b_len / 4 + 1) := by omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 6)).trans hlt.le

private theorem fpNW_param_bounds {M_blk D_max C_off K q_seed : ℕ}
    (hD1 : 1 ≤ D_max) (hC5 : 5 ≤ C_off) (hK1 : 1 ≤ K)
    (hDC : 200 * (D_max + C_off) ≤ K) (hq_seed : 8 * (M_blk + 1) * K ≤ q_seed) (n : ℕ) :
    let u := D_max * (Nat.log 2 n + 1) + C_off
    let b := K * (Nat.log 2 n + 1) + n % K
    let seed := (20 * q_seed ^ 2 + 1) * u
    200 * u ≤ b ∧ b ≤ 2 * K * u ∧
      10 * (4 * (M_blk + 1) * b) ^ 2 < seed * (u - 1) ∧ u - 1 < 4 * (M_blk + 1) * b := by
  intro u b seed
  have h200 : 200 * u ≤ b := by
    dsimp only [u, b]
    have hL1 : C_off ≤ C_off * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hKL : 200 * (D_max + C_off) * (Nat.log 2 n + 1) ≤ K * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul_right _ hDC
    have hdist : 200 * (D_max * (Nat.log 2 n + 1) + C_off) ≤
        200 * (D_max + C_off) * (Nat.log 2 n + 1) := by nlinarith
    omega
  have hbu : b ≤ 2 * K * u := by
    have hmod : n % K < K := Nat.mod_lt _ hK1
    have hlog_u : Nat.log 2 n + 1 ≤ u := by
      have : Nat.log 2 n + 1 ≤ D_max * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_left _ hD1
      dsimp only [u]
      omega
    dsimp only [b]
    calc K * (Nat.log 2 n + 1) + n % K ≤ 2 * K * (Nat.log 2 n + 1) := by nlinarith
      _ ≤ 2 * K * u := Nat.mul_le_mul_left _ hlog_u
  have hu5 : 5 ≤ u := by
    dsimp only [u]
    omega
  have h10 : 10 * (4 * (M_blk + 1) * b) ^ 2 < seed * (u - 1) := by
    have hq : 4 * (M_blk + 1) * b ≤ q_seed * u := by
      calc 4 * (M_blk + 1) * b ≤ 4 * (M_blk + 1) * (2 * K * u) := Nat.mul_le_mul_left _ hbu
        _ = (8 * (M_blk + 1) * K) * u := by ring
        _ ≤ q_seed * u := Nat.mul_le_mul_right _ hq_seed
    have hsq : 10 * (4 * (M_blk + 1) * b) ^ 2 ≤ 10 * q_seed ^ 2 * u ^ 2 := by
      calc 10 * (4 * (M_blk + 1) * b) ^ 2 ≤ 10 * (q_seed * u) ^ 2 :=
            Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hq 2)
        _ = 10 * q_seed ^ 2 * u ^ 2 := by ring
    have h4u : 4 * u ≤ 5 * (u - 1) := by omega
    have hpos : 0 < u := by omega
    have hlt : 10 * q_seed ^ 2 * u ^ 2 < (20 * q_seed ^ 2 + 1) * u * (u - 1) := by nlinarith
    exact hsq.trans_lt hlt
  have hdn : u - 1 < 4 * (M_blk + 1) * b := by
    have h4b : b ≤ 4 * (M_blk + 1) * b := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  exact ⟨h200, hbu, h10, hdn⟩

private theorem length_listGenerator_take_greedyMasks {f : List Bool → Bool} {seed m u k : ℕ}
    (hu : 1 ≤ u) (hdm : u - 1 < m) (h10 : 10 * m ^ 2 < seed * (u - 1)) (hk : k ≤ 2 ^ u)
    (z : List Bool) :
    (NisanWigderson.listGenerator f m
      ((NisanWigderson.greedyMasks seed m (u - 1)).take k) z).length = k := by
  have hm := (by rwa [Nat.sub_add_cancel hu] : k ≤ 2 ^ (u - 1 + 1)).trans
    (NisanWigderson.two_pow_succ_le_length_greedyMasks hdm h10)
  simp [NisanWigderson.listGenerator, hm]

private theorem complexity_verifier_slice_le {L' : Language Bool} {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool}
    (hVL' : ∀ x r, V (x, r) = true ↔ encProd encBits encBits (x, r) ∈ L') {u : ℕ}
    (x : List Bool)
    (hTc_u : complexity Boolean.interpretation
      (single (L'.slice (2 * x.length + 1 + p.eval x.length))) + 2 ≤ 2 ^ u) :
    complexity Boolean.interpretation
      (single fun r : BitString (p.eval x.length) => V (x, List.ofFn r)) ≤ 2 ^ u := by
  have hsub := complexity_le_of_append_take L' (delimit x) le_rfl
    (f := fun r : BitString (p.eval x.length) => V (x, List.ofFn r)) fun r => by
      rw [List.take_of_length_le (List.length_ofFn (f := r)).le, hVL']
      rfl
  rw [length_delimit] at hsub
  exact hsub.trans hTc_u

private theorem length_mem_fpNWHsg {F : List Bool → List Bool}
    {M_blk D_max C_off K q_seed : ℕ} {p : Polynomial ℕ} {pairs : List (ℕ × List Bool)}
    (hD1 : 1 ≤ D_max) (hC5 : 5 ≤ C_off) (hK1 : 1 ≤ K)
    (hDC : 200 * (D_max + C_off) ≤ K) (hq_seed : 8 * (M_blk + 1) * K ≤ q_seed)
    (hp_u : ∀ n, p.eval n ≤ 2 ^ (D_max * (Nat.log 2 n + 1) + C_off))
    {x r : List Bool} (hr : r ∈ fpNWHsg F M_blk D_max C_off K q_seed p pairs x) :
    r.length = p.eval x.length := by
  have hpar := fpNW_param_bounds hD1 hC5 hK1 hDC hq_seed x.length
  simp only [fpNWHsg, fpNWHsgSingle, fpNWMasks, fpNWGenRow, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨pr, _, z, _, rfl⟩ := hr
  exact length_listGenerator_take_greedyMasks (by omega) hpar.2.2.2 hpar.2.2.1 (hp_u x.length) z

private theorem hit_fpNWHsg_of_sliceHard {F : List Bool → List Bool}
    {M_blk D_max C_off K q_seed : ℕ} {L' : Language Bool} {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {pairs : List (ℕ × List Bool)} {x : List Bool}
    (hM1 : 1 ≤ M_blk) (hD1 : 1 ≤ D_max) (hC5 : 5 ≤ C_off) (hK1 : 1 ≤ K)
    (hDC : 200 * (D_max + C_off) ≤ K) (hq_seed : 8 * (M_blk + 1) * K ≤ q_seed)
    (hVL' : ∀ x r, V (x, r) = true ↔ encProd encBits encBits (x, r) ∈ L')
    (hTc_u : complexity Boolean.interpretation
      (single (L'.slice (2 * x.length + 1 + p.eval x.length))) + 2 ≤
      2 ^ (D_max * (Nat.log 2 x.length + 1) + C_off))
    (hp_u : p.eval x.length ≤ 2 ^ (D_max * (Nat.log 2 x.length + 1) + C_off))
    (hsch : (2 ^ 27 * M_blk ^ 3 + 4608 * M_blk + 128) *
      (K * (Nat.log 2 x.length + 1) + x.length % K) ^ 6 ≤
      2 ^ ((K * (Nat.log 2 x.length + 1) + x.length % K) / 4))
    (pr : ℕ × List Bool) (hpr : pr ∈ pairs)
    (htbl_hard : 2 ^ (40 * (K * (Nat.log 2 x.length + 1) + x.length % K)) ≤
      complexity Boolean.interpretation (single (Language.slice
        ({w : List Bool | w.length = M_blk * (K * (Nat.log 2 x.length + 1) + x.length % K) ∧
          (F (padSentinel x
            (2 ^ (M_blk * (K * (Nat.log 2 x.length + 1) + x.length % K) + pr.1)))).getD
            (BitString.lsbValue (pr.2 ++ w)) false = true} : Language Bool)
        (M_blk * (K * (Nat.log 2 x.length + 1) + x.length % K)))))
    (hdens : 2 ^ p.eval x.length ≤ 2 * acceptCount V x (p.eval x.length)) :
    ∃ r ∈ fpNWHsg F M_blk D_max C_off K q_seed p pairs x, V (x, r) = true := by
  set u := D_max * (Nat.log 2 x.length + 1) + C_off
  set b := K * (Nat.log 2 x.length + 1) + x.length % K
  have hpar := fpNW_param_bounds hD1 hC5 hK1 hDC hq_seed x.length
  have hu5 : 5 ≤ u := by
    dsimp only [u]
    omega
  have hb1 : 1 ≤ b := by
    have : K ≤ K * (Nat.log 2 x.length + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
    dsimp only [b]
    omega
  obtain ⟨r, hr_mem, hr_len, hr_hit⟩ := nwHit_of_tableSliceHard
    (F (padSentinel x (2 ^ (M_blk * b + pr.1)))) pr.2 hM1 hu5 hb1 (by omega) hsch hp_u hpar.2.2.1
    htbl_hard (fun r => V (x, List.ofFn r)) (complexity_verifier_slice_le hVL' x hTc_u) hdens
  rw [BitString.ofFn_ofList hr_len] at hr_hit
  exact ⟨r, List.mem_flatMap.2 ⟨pr, hpr, hr_mem⟩, hr_hit⟩

/-- **Non-uniform De Morgan hardness of `F ∈ FP` ⇒ black-box NW `TargetedHSGExists`**:
if a polynomial-time multi-output function `F : List Bool → List Bool` has extracted truth tables
`ttSlice F y` requiring non-uniform De Morgan circuits of size at least `2 ^ (γ * ⌊log₂ |y|⌋)`
(`γ > 0`) for all sufficiently long `y` (equivalent to worst-case `E` non-uniform De Morgan
hardness), then black-box Nisan–Wigderson reconstruction yields `TargetedHSGExists`, hence via
[ChenTellWilliams2023] `SingleWitnessRefuterExists`, `PromiseBPP encBits ⊆ PromiseP encBits`, and
`BPP encBits = P encBits`. (Unlike [ChenTell2021]'s uniform non-black-box reconstruction, the
hardness premise here is non-uniform and reconstruction is black-box.) -/
theorem targetedHSGExists_of_instanceWise_FP_deMorgan_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {γ : ℝ} (hγ : 0 < γ) {y₀ : ℕ}
    (hhard : ∀ y : List Bool, y₀ ≤ y.length →
      (2 : ℝ) ^ (γ * (Nat.log 2 y.length : ℝ)) ≤
        complexity Boolean.interpretation (single (ttSlice F y))) :
    TargetedHSGExists ∧ SingleWitnessRefuterExists ∧
      PromiseBPP encBits ⊆ PromiseP encBits ∧ BPP encBits = P encBits := by
  have hHSG : TargetedHSGExists := by
    intro p V hV
    obtain ⟨M_blk, D_max, C_off, K, q_seed, L', hM1, hγM, hD1, hC5, hy₀C, hDC, hq_seed, hVL',
      hTc_u, hp_u, hsch⟩ := exists_fpNW_schedule hγ y₀ p hV
    have hK1 : 1 ≤ K := by omega
    refine ⟨fpNWHsg F M_blk D_max C_off K q_seed p [(0, [])],
      computableInPolyTime_fpNW_hsg hF M_blk D_max C_off K q_seed hM1 hK1 p [(0, [])]
        (fun pr hpr => by
          rw [List.mem_singleton] at hpr
          subst hpr
          exact ⟨hM1, rfl⟩),
      fun x r hr => length_mem_fpNWHsg hD1 hC5 hK1 hDC hq_seed hp_u hr, fun x hdens => ?_⟩
    set b := K * (Nat.log 2 x.length + 1) + x.length % K
    have hbK : K ≤ b := (Nat.le_mul_of_pos_right K (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    have hpad_le : x.length + 1 ≤ 2 ^ (M_blk * b) := by
      have h1 : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two _)
      have h2 : Nat.log 2 x.length + 1 ≤ M_blk * b :=
        ((Nat.le_mul_of_pos_left _ hK1).trans (Nat.le_add_right _ _)).trans
          (Nat.le_mul_of_pos_left _ hM1)
      exact h1.trans (Nat.pow_le_pow_right two_pos h2)
    set y_x := padSentinel x (2 ^ (M_blk * b))
    have hy_len : y_x.length = 2 ^ (M_blk * b) := length_padSentinel hpad_le
    have hy_y0 : y₀ ≤ y_x.length := by
      have : y₀ ≤ M_blk * b :=
        hy₀C.trans ((by omega : C_off ≤ K).trans (hbK.trans (Nat.le_mul_of_pos_left _ hM1)))
      exact hy_len.symm ▸ this.trans Nat.lt_two_pow_self.le
    have hlog_y : Nat.log 2 y_x.length = M_blk * b := by
      rw [hy_len, Nat.log_pow one_lt_two]
    have hhard_y : 2 ^ (40 * b) ≤ complexity Boolean.interpretation
        (single (Language.slice {w : List Bool | w.length = M_blk * b ∧
          (F y_x).getD (BitString.lsbValue ([] ++ w)) false = true} (M_blk * b))) := by
      have hL_eq : (Language.slice ({w : List Bool | w.length = M_blk * b ∧
          (F y_x).getD (BitString.lsbValue ([] ++ w)) false = true} : Language Bool) (M_blk * b)) =
          fun w => ttSlice F y_x (fun j => w (Fin.cast hlog_y j)) := by
        funext w
        have hval : BitString.lsbValue ([] ++ List.ofFn w) =
            (BitString.equivFin (Nat.log 2 y_x.length) (fun j => w (Fin.cast hlog_y j))).val := by
          rw [List.nil_append, ← BitString.lsbValue_ofFn]
          refine congrArg BitString.lsbValue (List.ext_getElem
            (by rw [List.length_ofFn, List.length_ofFn, hlog_y]) fun j hj₁ _ => by
              simp only [List.getElem_ofFn, Fin.cast_mk])
        rw [Bool.eq_iff_iff]
        simp only [Language.slice, ttSlice_apply, decide_eq_true_eq]
        change ((List.ofFn w).length = M_blk * b ∧
          (F y_x).getD (BitString.lsbValue ([] ++ List.ofFn w)) false = true) ↔ _
        simp only [List.length_ofFn, true_and, hval]
      rw [hL_eq, complexity_cast_eq hlog_y.symm (ttSlice F y_x)]
      have h40_r : ((40 * b : ℕ) : ℝ) ≤ γ * (Nat.log 2 y_x.length : ℝ) := by
        rw [hlog_y]
        cast_nlinarith
      have h2r : ((2 ^ (40 * b) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * (Nat.log 2 y_x.length : ℝ)) := by
        rw [show ((2 ^ (40 * b) : ℕ) : ℝ) = (2 : ℝ) ^ ((40 * b : ℕ) : ℝ) by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two h40_r
      exact_mod_cast h2r.trans (hhard y_x hy_y0)
    exact hit_fpNWHsg_of_sliceHard hM1 hD1 hC5 hK1 hDC hq_seed hVL' (hTc_u x.length)
      (hp_u x.length) (hsch b hbK) (0, []) (List.mem_singleton_self _)
      (by simpa only [add_zero] using hhard_y) hdens
  have h1 := PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation
  exact ⟨hHSG, h1.2.mp hHSG, h1.1.mpr hHSG, BPP_eq_P_of_targetedHSGExists hHSG⟩

private theorem exists_length_mod_eq_of_ge {K N₀ b : ℕ} (hK1 : 1 ≤ K)
    (hb_KK : K * (K + 2) ≤ b) (hb_N0 : K * (N₀ + 2) ≤ b) :
    ∃ N : ℕ, N₀ ≤ N ∧ K * (Nat.log 2 N + 1) + N % K = b := by
  have hq_ge : K + 2 ≤ b / K := (Nat.le_div_iff_mul_le hK1).2 (by nlinarith)
  have hN₀_q : N₀ + 1 ≤ b / K - 1 := by
    have : N₀ + 2 ≤ b / K := (Nat.le_div_iff_mul_le hK1).2 (by nlinarith)
    omega
  set P := 2 ^ (b / K - 1)
  have hKP : K < P :=
    (Nat.lt_two_pow_self (n := K)).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  set d_off := (b % K + K - P % K) % K
  have hd_off : d_off < K := Nat.mod_lt _ hK1
  set N := P + d_off
  have hN₀_le : N₀ ≤ N := by
    have hlg : Nat.log 2 N₀ ≤ N₀ := Nat.log_le_self 2 N₀
    have : N₀ < P := (Nat.lt_pow_succ_log_self one_lt_two N₀).trans_le
      (Nat.pow_le_pow_right two_pos (by omega))
    omega
  have hlog : Nat.log 2 N = b / K - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
    refine ⟨Nat.le_add_right P d_off, ?_⟩
    rw [show b / K - 1 + 1 = b / K by omega, show b / K = b / K - 1 + 1 by omega,
      pow_succ', show 2 ^ (b / K - 1) = P from rfl]
    omega
  have hmod : N % K = b % K := by
    have hPmod : P % K < K := Nat.mod_lt P hK1
    have hbr : b % K < K := Nat.mod_lt b hK1
    dsimp only [N, d_off]
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
      show P % K + (b % K + K - P % K) = b % K + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hbr]
  refine ⟨N, hN₀_le, ?_⟩
  rw [hlog, show b / K - 1 + 1 = b / K by omega, hmod]
  exact Nat.div_add_mod b K

private theorem exists_prefix_slice_hard_of_ttSlice_hard
    {F : List Bool → List Bool} {y_x : List Bool} {γ : ℝ} (hγ : 0 < γ)
    {M_blk b s e : ℕ} (he_eq : M_blk * b + s = e) (hs_lt : s < M_blk)
    (hb_M5 : M_blk + 5 ≤ b) (hγM : 40 ≤ γ / 2 * (M_blk : ℝ))
    (hy_len : y_x.length = 2 ^ e)
    (hFy_hard : (2 : ℝ) ^ (γ * (e : ℝ)) ≤
      complexity Boolean.interpretation (single (ttSlice F y_x))) :
    ∃ z₀ : BitString s,
      2 ^ (40 * b) ≤ complexity Boolean.interpretation (single (Language.slice
        ({w : List Bool | w.length = M_blk * b ∧
          (F y_x).getD (BitString.lsbValue (List.ofFn z₀ ++ w)) false = true} : Language Bool)
        (M_blk * b))) := by
  have hlog_y : Nat.log 2 y_x.length = e := by
    rw [hy_len, Nat.log_pow one_lt_two]
  have hlen_e : s + M_blk * b = Nat.log 2 y_x.length := by
    rw [hlog_y, ← he_eq, add_comm]
  let f_full : BitString (s + M_blk * b) → Bool := fun w =>
    ttSlice F y_x (fun j => w (Fin.cast hlen_e.symm j))
  have hf_full_hard : 2 ^ (40 * b + M_blk + 3) ≤
      complexity Boolean.interpretation (single f_full) := by
    have h1 := complexity_substitute_le
      (fun j : Fin (s + M_blk * b) =>
        (.inl (Fin.cast hlen_e j) : Fin (Nat.log 2 y_x.length) ⊕ Bool)) f_full
    have hsub : (fun w : BitString (Nat.log 2 y_x.length) => f_full (substitute
        (fun j : Fin (s + M_blk * b) =>
          (.inl (Fin.cast hlen_e j) : Fin (Nat.log 2 y_x.length) ⊕ Bool)) w)) =
        ttSlice F y_x := by
      funext w
      dsimp only [f_full]
      congr 1
    rw [hsub] at h1
    have h80_r : ((40 * b + M_blk + 5 : ℕ) : ℝ) ≤ γ * (e : ℝ) := by
      have hMb_e : ((M_blk * b : ℕ) : ℝ) ≤ (e : ℝ) := by
        exact_mod_cast (by omega : M_blk * b ≤ e)
      have h80 : ((40 * b + M_blk + 5 : ℕ) : ℝ) ≤ (80 : ℝ) * (b : ℝ) := by
        exact_mod_cast (by omega : 40 * b + M_blk + 5 ≤ 80 * b)
      calc ((40 * b + M_blk + 5 : ℕ) : ℝ) ≤ (80 : ℝ) * (b : ℝ) := h80
        _ ≤ (γ * (M_blk : ℝ)) * (b : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ = γ * ((M_blk * b : ℕ) : ℝ) := by
            push_cast
            ring
        _ ≤ γ * (e : ℝ) := mul_le_mul_of_nonneg_left hMb_e hγ.le
    have h2r : ((2 ^ (40 * b + M_blk + 5) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * (e : ℝ)) := by
      rw [show ((2 ^ (40 * b + M_blk + 5) : ℕ) : ℝ) =
          (2 : ℝ) ^ ((40 * b + M_blk + 5 : ℕ) : ℝ) by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two h80_r
    have h2nat : 2 ^ (40 * b + M_blk + 5) ≤
        complexity Boolean.interpretation (single (ttSlice F y_x)) := by
      exact_mod_cast h2r.trans hFy_hard
    have h4 : 2 ≤ 2 ^ (40 * b + M_blk + 3) :=
      (show 2 = 2 ^ 1 by decide) ▸ Nat.pow_le_pow_right two_pos (by omega)
    have hpow5 : 2 ^ (40 * b + M_blk + 5) = 4 * 2 ^ (40 * b + M_blk + 3) := by
      rw [show 40 * b + M_blk + 5 = (40 * b + M_blk + 3) + 2 by ring, pow_add]
      ring
    omega
  obtain ⟨z₀, hz₀⟩ := exists_prefix_complexity_ge f_full
  let f_res : BitString (M_blk * b) → Bool := fun w => f_full (Fin.append z₀ w)
  have hf_res_hard : 2 ^ (40 * b) ≤ complexity Boolean.interpretation (single f_res) := by
    have hge : 2 ^ (40 * b + M_blk + 3) ≤
        2 ^ s * (complexity Boolean.interpretation (single f_res) + 4) :=
      (Nat.le_add_right _ 4).trans ((Nat.add_le_add_right hf_full_hard 4).trans hz₀)
    have hmul : 2 ^ (40 * b + M_blk + 3) = 2 ^ M_blk * (8 * 2 ^ (40 * b)) := by
      rw [show 40 * b + M_blk + 3 = M_blk + (40 * b + 3) by ring, pow_add, pow_add]
      ring
    have hc : 8 * 2 ^ (40 * b) ≤ complexity Boolean.interpretation (single f_res) + 4 :=
      Nat.le_of_mul_le_mul_left
        (hmul ▸ hge.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hs_lt.le)))
        (Nat.two_pow_pos M_blk)
    have := Nat.one_le_two_pow (n := 40 * b)
    omega
  have hres_eq : f_res = Language.slice ({w : List Bool | w.length = M_blk * b ∧
      (F y_x).getD (BitString.lsbValue (List.ofFn z₀ ++ w)) false = true} : Language Bool)
      (M_blk * b) := by
    funext w
    have hval_eq : BitString.lsbValue (List.ofFn z₀ ++ List.ofFn w) =
        (BitString.equivFin (Nat.log 2 y_x.length)
          (fun j => Fin.append z₀ w (Fin.cast hlen_e.symm j))).val := by
      rw [← List.ofFn_fin_append, ← BitString.lsbValue_ofFn]
      refine congrArg BitString.lsbValue (List.ext_getElem
        (by rw [List.length_ofFn, List.length_ofFn, hlen_e]) fun j hj₁ _ => by
          simp only [List.getElem_ofFn, Fin.cast_mk])
    rw [Bool.eq_iff_iff]
    simp only [f_res, f_full, ttSlice_apply, Language.slice, decide_eq_true_eq]
    change _ ↔ ((List.ofFn w).length = M_blk * b ∧
      (F y_x).getD (BitString.lsbValue (List.ofFn z₀ ++ List.ofFn w)) false = true)
    simp only [List.length_ofFn, true_and, hval_eq]
  exact ⟨z₀, hres_eq ▸ hf_res_hard⟩

/-- **Infinitely-often non-uniform De Morgan hardness of `F ∈ FP` ⇒ black-box NW
`FrequentlyTargetedHSGExists`**: if `F ∈ FP` has extracted truth tables `ttSlice F y` requiring
non-uniform De Morgan circuit size at least `2 ^ (γ * e)` on all words `y` of length `2 ^ e` for
infinitely many `e : ℕ` (equivalent to i.o. `E` non-uniform De Morgan hardness), then black-box
Nisan–Wigderson reconstruction yields `FrequentlyTargetedHSGExists` and
`RP encBits ⊆ InfinitelyOften encBits (P encBits)` (distinct from [ChenTell2021]'s uniform
non-black-box setting). -/
theorem frequentlyTargetedHSG_of_instanceWise_FP_deMorgan_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hio : ∃ᶠ e : ℕ in atTop, ∀ y : List Bool, y.length = 2 ^ e →
      (2 : ℝ) ^ (γ * (e : ℝ)) ≤ complexity Boolean.interpretation (single (ttSlice F y))) :
    FrequentlyTargetedHSGExists ∧ RP encBits ⊆ InfinitelyOften encBits (P encBits) := by
  have hFT : FrequentlyTargetedHSGExists := by
    intro p V hV
    obtain ⟨M_blk, D_max, C_off, K, q_seed, L', hM1, hγM, hD1, hC5, _, hDC, hq_seed, hVL',
      hTc_u, hp_u, hsch⟩ := exists_fpNW_schedule (half_pos hγ) 0 p hV
    have hK1 : 1 ≤ K := by omega
    let pairs : List (ℕ × List Bool) :=
      (List.range M_blk).flatMap fun s => (BitString.enumList s).map fun z₀ => (s, z₀)
    have hpairs : ∀ pr ∈ pairs, pr.1 < M_blk ∧ pr.2.length = pr.1 := by
      intro pr hpr
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hpr
      obtain ⟨s, hs, z₀, hz₀, rfl⟩ := hpr
      exact ⟨hs, BitString.length_of_mem_enumList hz₀⟩
    refine ⟨fpNWHsg F M_blk D_max C_off K q_seed p pairs,
      computableInPolyTime_fpNW_hsg hF M_blk D_max C_off K q_seed hM1 hK1 p pairs hpairs,
      fun x r hr => length_mem_fpNWHsg hD1 hC5 hK1 hDC hq_seed hp_u hr, ?_⟩
    rw [Filter.frequently_atTop]
    intro N₀
    set b₀ := max (K * (K + 2)) (max (M_blk + 5) (K * (N₀ + 2)))
    obtain ⟨e, he₀, he_hard⟩ := (Filter.frequently_atTop.1 hio) (M_blk * b₀ + M_blk)
    set b := e / M_blk
    set s := e % M_blk
    have he_eq : M_blk * b + s = e := Nat.div_add_mod e M_blk
    have hs_lt : s < M_blk := Nat.mod_lt e (by omega)
    have hb_ge : b₀ ≤ b :=
      Nat.le_of_mul_le_mul_left
        (Nat.le_of_add_le_add_right (by omega : M_blk * b₀ + M_blk ≤ M_blk * b + M_blk))
        (by omega)
    have hb_KK : K * (K + 2) ≤ b := (le_max_left _ _).trans hb_ge
    have hb_M5 : M_blk + 5 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb_ge)
    have hb_N0 : K * (N₀ + 2) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb_ge)
    have hb_K : K ≤ b := by nlinarith
    obtain ⟨N, hN₀_le, hNb⟩ := exists_length_mod_eq_of_ge hK1 hb_KK hb_N0
    refine ⟨N, hN₀_le, fun x hx hdens => ?_⟩
    have hb_x : K * (Nat.log 2 x.length + 1) + x.length % K = b := hx ▸ hNb
    have hpad_len : x.length + 1 ≤ 2 ^ e := by
      have h1 : x.length + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two _)
      have h2 : Nat.log 2 x.length + 1 ≤ b :=
        hb_x ▸ (Nat.le_mul_of_pos_left _ hK1).trans (Nat.le_add_right _ _)
      have h3 : b ≤ e := he_eq ▸ (Nat.le_mul_of_pos_left _ hM1).trans (Nat.le_add_right _ _)
      exact h1.trans (Nat.pow_le_pow_right two_pos (h2.trans h3))
    set y_x := padSentinel x (2 ^ e)
    have hy_len : y_x.length = 2 ^ e := length_padSentinel hpad_len
    obtain ⟨z₀, hf_res_hard⟩ := exists_prefix_slice_hard_of_ttSlice_hard hγ he_eq hs_lt hb_M5
      hγM hy_len (he_hard y_x hy_len)
    have hpr_mem : (s, List.ofFn z₀) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨s, hs_lt, List.ofFn z₀, BitString.mem_enumList.2 List.length_ofFn, rfl⟩
    have hf_res_hard' : 2 ^ (40 * (K * (Nat.log 2 x.length + 1) + x.length % K)) ≤
        complexity Boolean.interpretation (single (Language.slice
          ({w : List Bool | w.length = M_blk * (K * (Nat.log 2 x.length + 1) + x.length % K) ∧
            (F (padSentinel x
              (2 ^ (M_blk * (K * (Nat.log 2 x.length + 1) + x.length % K) + s)))).getD
              (BitString.lsbValue (List.ofFn z₀ ++ w)) false = true} : Language Bool)
          (M_blk * (K * (Nat.log 2 x.length + 1) + x.length % K)))) := by
      rw [hb_x, he_eq]
      exact hf_res_hard
    exact hit_fpNWHsg_of_sliceHard hM1 hD1 hC5 hK1 hDC hq_seed hVL' (hTc_u x.length)
      (hp_u x.length) (hb_x.symm ▸ hsch b hb_K) (s, List.ofFn z₀) hpr_mem hf_res_hard' hdens
  exact ⟨hFT, fun _ hA => RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG hFT hA⟩

/-! ### White-box `Search-BPP ⊆ FP` dense SAT witness finder -/

private def boolOpOfNat : ℕ → Boolean.Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

private theorem boolOpOfNat_toNat (op : Boolean.Op) :
    boolOpOfNat op.toNat = op := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem computableInPolyTime_boolOpOfNat :
    ComputableInPolyTime boolOpOfNat encUnary Boolean.encOp := by
  have h01 : ComputableInPolyTime
      (fun n : ℕ => if decide (n ≤ 0) = true then Boolean.Op.const false else
        if decide (n ≤ 1) = true then Boolean.Op.const true else
        if decide (n ≤ 2) = true then Boolean.Op.not else
        if decide (n ≤ 3) = true then Boolean.Op.and else Boolean.Op.or)
      encUnary Boolean.encOp := by
    polytime
  exact h01.of_enc_eq fun n => by
    rcases n with _ | _ | _ | _ | _ <;> rfl

private noncomputable def denseCircuitRawDecoder :
    Decoder (encProd encUnary
      (encProd (encList (encProd encUnary (encList encNat))) (encList encNat))) :=
  Decoder.pair Decoder.unary
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.unary (Decoder.list Decoder.nat)))
      (Decoder.list Decoder.nat))

private noncomputable def denseSatEval : List Bool × List Bool → Bool := fun (x, w) =>
  let dec := denseCircuitRawDecoder.decode x
  let n := dec.1
  let gates := dec.2.1.map fun g => (boolOpOfNat g.1, g.2)
  let outs := dec.2.2
  Boolean.evalOutput (List.take n (w ++ List.replicate n false)) gates (outs.getD 0 0)

private theorem denseSatEval_encCircuit (c : Σ n, Circuit Boolean.signature n 1)
    (w : List Bool) :
    denseSatEval (Boolean.encCircuit 1 c, w) =
      c.2.eval Boolean.interpretation (BitString.ofList c.1 w) 0 := by
  let raw : ℕ × List (ℕ × List ℕ) × List ℕ :=
    (c.1, (c.2.code.1.map fun g => (g.1.toNat, g.2), c.2.code.2))
  have henc : Boolean.encCircuit 1 c =
      encProd encUnary
        (encProd (encList (encProd encUnary (encList encNat))) (encList encNat)) raw := by
    rw [Boolean.encCircuit_apply]
    change encProd encUnary (encProd (encList (encProd Boolean.encOp (encList encNat)))
        (encList encNat)) (c.1, c.2.code) = _
    simp only [encProd, encList, Function.Embedding.coeFn_mk, List.flatMap_map, raw]
    rfl
  dsimp only [denseSatEval]
  rw [henc, denseCircuitRawDecoder.decode_enc]
  have hgates : (raw.2.1.map fun g => (boolOpOfNat g.1, g.2)) = c.2.code.1 := by
    simp only [raw, List.map_map, Function.comp_def, boolOpOfNat_toNat, List.map_id']
  change Boolean.evalOutput (List.take c.1 (w ++ List.replicate c.1 false)) _
      (c.2.code.2.getD ((0 : Fin 1) : ℕ) 0) = _
  rw [hgates, ← Circuit.eval_ofList_eq_evalOutput (j := (0 : Fin 1))]

private theorem computableInPolyTime_denseSatEval :
    ComputableInPolyTime denseSatEval (encProd encBits encBits) encBool := by
  let encRaw := encProd encUnary
    (encProd (encList (encProd encUnary (encList encNat))) (encList encNat))
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool =>
      denseCircuitRawDecoder.decode p.1) (encProd encBits encBits) encRaw := by
    obtain ⟨_, _, hd⟩ := denseCircuitRawDecoder.computable
    exact hd.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
  have _ := computableInPolyTime_boolOpOfNat
  have hpad : ComputableInPolyTime (fun p : List Bool × List Bool =>
      List.take (denseCircuitRawDecoder.decode p.1).1
        (p.2 ++ List.replicate (denseCircuitRawDecoder.decode p.1).1 false))
      (encProd encBits encBits) encBits := by
    polytime
  have hgates : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).2.1.map fun g => (boolOpOfNat g.1, g.2))
      (encProd encBits encBits) (encList Boolean.encGate) := by
    polytime
  have hout0 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (denseCircuitRawDecoder.decode p.1).2.2.getD 0 0)
      (encProd encBits encBits) encNat := by
    polytime
  exact (Boolean.computableInPolyTime_evalOutput hpad hgates hout0).of_enc_eq fun _ => rfl

/-- **White-box `Search-BPP ⊆ FP` dense SAT witness finder**: under `SingleWitnessRefuterExists`,
there exists a deterministic polynomial-time algorithm `R` mapping any De Morgan circuit
`c = ⟨n, C⟩` (`Boolean.encCircuit 1`) to a length-`n` assignment satisfying `C` whenever `C`
accepts at least half of its `2 ^ n` inputs (`2 ^ n ≤ 2 * C.satCount`). -/
theorem exists_polyTime_deMorgan_dense_sat_finder_of_refutation
    (href : SingleWitnessRefuterExists) :
    ∃ R : (Σ n, Circuit Boolean.signature n 1) → List Bool,
      ComputableInPolyTime R (Boolean.encCircuit 1) encBits ∧
        ∀ c : Σ n, Circuit Boolean.signature n 1,
          2 ^ c.1 ≤ 2 * c.2.satCount Boolean.interpretation →
            (R c).length = c.1 ∧
              c.2.eval Boolean.interpretation (BitString.ofList c.1 (R c)) 0 = true := by
  obtain ⟨R_raw, hR_comp, hR_spec⟩ :=
    href Polynomial.X denseSatEval computableInPolyTime_denseSatEval
  refine ⟨fun c => (R_raw (Boolean.encCircuit 1 c)).take c.1, ?_, fun c hdense => ?_⟩
  · have harity : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 => c.1)
        (Boolean.encCircuit 1) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (Boolean.computableInPolyTime_arity_code 1)
    have hbits : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 =>
        Boolean.encCircuit 1 c) (Boolean.encCircuit 1) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    polytime
  · let x := Boolean.encCircuit 1 c
    have hcx : c.1 ≤ x.length := Boolean.le_length_encCircuit c
    have hof_take (u : List Bool) : BitString.ofList c.1 (u.take c.1) = BitString.ofList c.1 u := by
      funext i
      simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
        i.isLt, ↓reduceIte]
    have htake_eval : acceptCount denseSatEval x x.length =
        #{r : BitString x.length |
          c.2.eval Boolean.interpretation (BitString.ofList c.1 (List.take c.1 (List.ofFn r)))
            0 = true} :=
      congrArg Finset.card (Finset.filter_congr fun r _ => by
        rw [denseSatEval_encCircuit, hof_take])
    have heqv_card :
        #{u : BitString c.1 |
            c.2.eval Boolean.interpretation (BitString.ofList c.1 (List.ofFn u)) 0 = true} =
          c.2.satCount Boolean.interpretation :=
      congrArg Finset.card (Finset.filter_congr fun u _ => by rw [BitString.ofList_ofFn])
    have hpow : 2 ^ Polynomial.eval x.length Polynomial.X ≤
        2 * acceptCount denseSatEval x (Polynomial.eval x.length Polynomial.X) := by
      simp only [Polynomial.eval_X, htake_eval,
        BitString.card_filter_take hcx
          (fun u => c.2.eval Boolean.interpretation (BitString.ofList c.1 u) 0 = true),
        heqv_card]
      calc 2 ^ x.length = 2 ^ (x.length - c.1) * 2 ^ c.1 := by
            rw [← pow_add, Nat.sub_add_cancel hcx]
        _ ≤ 2 ^ (x.length - c.1) * (2 * c.2.satCount Boolean.interpretation) :=
            Nat.mul_le_mul_left _ hdense
        _ = 2 * (2 ^ (x.length - c.1) * c.2.satCount Boolean.interpretation) := by ring
    obtain ⟨hlen, hsat⟩ := hR_spec x hpow
    simp only [Polynomial.eval_X] at hlen
    rw [denseSatEval_encCircuit, ← hof_take] at hsat
    exact ⟨by rw [List.length_take, hlen, min_eq_left hcx], hsat⟩

/-! ### Checked boundary witnesses -/

/-- Concrete `padSentinel` and `ttSlice` evaluation, length, and injectivity witnesses. -/
private example :
    padSentinel [true, false] 4 = [true, false, true, false] ∧
    padSentinel [] 1 = [true] ∧
    (padSentinel [true, false] 4).length = 4 ∧
    ttSlice id [true, false, true, true] ![false, false] = true ∧
    ttSlice id [true, false, true, true] ![true, false] = false := by
  decide

end Cslib.Complexity
