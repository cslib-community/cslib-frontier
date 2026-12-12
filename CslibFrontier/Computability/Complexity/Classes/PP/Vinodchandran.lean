/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.PP.SumCheck
import CslibFrontier.Computability.Complexity.Classes.SBP
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Threshold
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.Sparse.Turing
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Vinodchandran's theorem: `PP ⊄ SIZE(n^k)` for every fixed `k`

For every fixed `k`, some language in `PP` requires circuits of super-`O(n ^ k)` size
(`Cslib.Complexity.exists_mem_PP_notMem_SIZE`) [Vinodchandran][Vinodchandran2005].

The proof combines five steps:

1. **`MA ⊆ PP`** (`MA_subset_PP`, [Vereshchagin][Vereshchagin1992]): transitive through `SBP`.
2. **Oracle closure of `P/poly`** (`PWithOracle_subset_PPolyOn_of_mem_PPolyOn`): via Meyer's
   `P/poly = P^SPARSE`, any `A ∈ P/poly` satisfies `P^A ⊆ P/poly`. Under `PP ⊆ P/poly`, `#P`
   threshold sets lie in `P/poly` (`mem_PP_image`), so binary search places every polynomial-time
   Boolean postprocessing of a `#P` function into `P/poly`.
3. **LFKN checkability of `#SAT` under `PP ⊆ P/poly`**
   (`SharpSATExact_mem_MA_of_PP_subset_PPolyOn`,
   [Lund, Fortnow, Karloff and Nisan][LundFortnowKarloffNisan1992]): unreduced CNF partial sums
   modulo a unary prime `p` lie in `#P`, putting the bits of reduced partial sums in `P/poly`.
   Merlin sends advice circuits for those bits; Arthur samples `p` from `SumCheck.primeList` and
   runs `SumCheck.sumCheckVerify` over `ZMod p`.
4. **`PH ⊆ MA ⊆ PP` under `PP ⊆ P/poly`** (`PH_subset_MA_of_PP_subset_PPolyOn`,
   `PH_subset_PP_of_PP_subset_PPolyOn`): by Toda's theorem [Toda1991] and parsimonious Cook–Levin,
   membership in any `PH` language reduces to one bit of `SharpSAT (r a)`, which Merlin certifies
   via `SharpSATExact`.
5. **Win–win with Kannan's theorem** (`exists_mem_PP_notMem_SIZE`): either `PP ⊄ P/poly` directly
   gives a hard `PP` language, or `PP ⊆ P/poly` collapses `PH ⊆ PP` and imports Kannan's `Σ₃`
   lower bound [Kannan1982].

## Main results

* `Cslib.Complexity.MA_subset_PP`: **`MA ⊆ PP`** [Vereshchagin][Vereshchagin1992].
* `Cslib.Complexity.mem_PP_image`: images of `PP` problems under encodings with decoders lie in
  `PP` on bit strings.
* `Cslib.Complexity.PWithOracle_subset_PPolyOn_of_mem_PPolyOn`: `P^A ⊆ P/poly` whenever
  `A ∈ P/poly`.
* `Cslib.Complexity.SharpSATExact_mem_MA_of_PP_subset_PPolyOn`: if `PP ⊆ P/poly`, then
  `SharpSATExact ∈ MA`.
* `Cslib.Complexity.PH_subset_MA_of_PP_subset_PPolyOn`: if `PP ⊆ P/poly`, then `PH ⊆ MA`.
* `Cslib.Complexity.PH_subset_PP_of_PP_subset_PPolyOn`: if `PP ⊆ P/poly`, then `PH ⊆ PP`.
* `Cslib.Complexity.exists_mem_PP_notMem_SIZE`: **Vinodchandran's theorem**: for every `k`, some
  language in `PP` lies in no class `SIZE (c (n + 1) ^ k)` [Vinodchandran][Vinodchandran2005].

## References

* [N. K. Vereshchagin, *On the power of PP*][Vereshchagin1992]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [N. V. Vinodchandran, *A note on the circuit complexity of PP*][Vinodchandran2005]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Cslib.Logic.PL Finset Turing.MultiTapeTM

/-! ### `MA ⊆ PP`, images of `PP`, and `P/poly` oracle closure -/

/-- **`MA ⊆ PP`** [Vereshchagin][Vereshchagin1992], via `MA ⊆ SBP ⊆ PP`. -/
theorem MA_subset_PP {α : Type} {enc : α ↪ List Bool} : MA enc ⊆ PP enc :=
  MA_subset_SBP.trans SBP_subset_PP

/-- **Images of problems in `PP`**: when `encB` has a decoder, `encB '' B ∈ PP encBits` by
rejecting malformed encodings (`0` accepting paths) and running the `PP` verifier on valid ones. -/
theorem mem_PP_image {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : B ∈ PP encB) : encB '' B ∈ PP encBits := by
  obtain ⟨p, V, hV, hBV⟩ := mem_PP.mp hB
  have hdec := D.computableInPolyTime
  have henc : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
  let V' (x : List Bool × List Bool) : Bool :=
    decide (encB (D.decode x.1) = x.1) && V (D.decode x.1, x.2)
  have hV' : ComputableInPolyTime V' (encProd encBits encBits) encBool := by
    polytime [V']
  have hacc_enc (b : β) :
      acceptCount V' (encB b) (p.eval (encB b).length) =
        acceptCount V b (p.eval (encB b).length) :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => by
      simp only [V', D.decode_enc, decide_true, Bool.true_and])
  refine mem_PP.mpr ⟨p, V', hV', fun w => ⟨?_, fun hgt => ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    simpa only [encBits_apply, hacc_enc b] using (hBV b).1 hb
  · simp only [encBits_apply] at hgt
    have : 0 < 2 ^ p.eval w.length := by positivity
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < acceptCount V' w (p.eval w.length))
    have hr' := (Finset.mem_filter.1 hr).2
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hr'
    rw [← hr'.1, hacc_enc] at hgt
    exact ⟨D.decode w, (hBV _).2 hgt, hr'.1⟩

/-- **`P/poly` is closed under polynomial-time Turing reductions**: `A ∈ P/poly → P^A ⊆ P/poly`
via `P/poly = P^SPARSE`. -/
theorem PWithOracle_subset_PPolyOn_of_mem_PPolyOn {α : Type} {A : Set (List Bool)}
    (hA : A ∈ PPolyOn encBits) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PPolyOn enc := by
  obtain ⟨S, hS, hAS⟩ := mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle.mp hA
  exact (PWithOracle_subset_of_mem_PWithOracle hAS enc).trans (PWithOracle_subset_PPolyOn hS enc)

/-- Under `PP ⊆ P/poly`, polynomial-time Boolean postprocessing of a `#P` function on a decodable
encoding lies in `P/poly` via binary search over its `PP` threshold oracle. -/
private theorem sharpP_post_mem_PPolyOn_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) (D : Decoder enc) {f : α → ℕ} (hf : f ∈ SharpP enc)
    {g : α × ℕ → Bool} (hg : ComputableInPolyTime g (encProd enc encNat) encBool) :
    {a | g (a, f a) = true} ∈ PPolyOn enc := by
  let T : Set (α × ℕ) := {q | q.2 ≤ f q.1}
  have hT_PP : T ∈ PP (encProd enc encNat) := by
    rw [mem_PP_iff_exists_GapP]
    have hf1 := SharpP.comp_mem hf (ComputableInPolyTime.fst enc encNat)
    have hf2 := mem_SharpP_of_polyTime (ComputableInPolyTime.snd enc encNat)
    refine ⟨fun q => ((f q.1 + f q.1 + 1 : ℕ) : ℤ) - ((q.2 + q.2 : ℕ) : ℤ),
      ⟨fun q => f q.1 + f q.1 + 1, SharpP.add_one_mem (SharpP.add_mem hf1 hf1),
        fun q => q.2 + q.2, SharpP.add_mem hf2 hf2, fun _ => rfl⟩, fun q => ?_⟩
    simp only [T, Set.mem_ofPred_eq, sub_pos, Nat.cast_lt]
    omega
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hf
  exact PWithOracle_subset_PPolyOn_of_mem_PPolyOn (hPP (mem_PP_image (D.pair .nat) hT_PP)) enc
    ⟨_, (computableInPolyTimeWithOracle_threshold hp).map_with (g := fun a v => g (a, v)) hg,
      fun _ => Iff.rfl⟩

/-! ### Sum-check prover queries and `P/poly` bit oracle -/

/-- A query to the sum-check prover: the formula, unary prime modulus, unary assigned prefix, and
unary bit index to read from the reduced partial sum modulo `modulus`. -/
private structure SumCheckQuery where
  /-- The CNF formula being summed. -/
  formula : CNF ℕ
  /-- The modulus `p` (encoded in unary). -/
  modulus : ℕ
  /-- The field values already assigned to the first variables (encoded in unary). -/
  prefixVals : List ℕ
  /-- Which binary bit of `honestSum q.formula q.modulus q.prefixVals % q.modulus` to return
  (encoded in unary). -/
  bitIdx : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `SumCheckQuery` as `encCNF` paired with unary `modulus`, `prefixVals`, and
`bitIdx`. -/
private enc_structure encSumCheckQuery : SumCheckQuery where
  formula : encCNF,
  modulus : encUnary,
  prefixVals : (encList encUnary),
  bitIdx : encUnary

private def sumCheckQueryDecoder : Decoder encSumCheckQuery :=
  (cnfDecoder.pair (Decoder.unary.pair ((Decoder.list Decoder.unary).pair Decoder.unary))).map
    (fun ⟨φ, p, r, i⟩ => ⟨φ, p, r, i⟩)
    (fun q => (q.formula, q.modulus, q.prefixVals, q.bitIdx))
    (fun ⟨_, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _⟩ => rfl)

/-- Unreduced sum of `SumCheck.evalMod` over all Boolean assignments to the remaining variables
(zero at degenerate modulus `p = 0`). -/
private def honestSum (φ : CNF ℕ) (p : ℕ) (r : List ℕ) : ℕ :=
  if p = 0 then 0
  else ∑ b : Fin (φ.numVars - r.length) → Bool,
    SumCheck.evalMod p φ (r ++ (List.ofFn b).map Bool.toNat)

/-- The `#P` counting verifier for `honestSum`: given `(q, b ++ s)`, checks `0 < q.modulus` and
that the binary value of `s` is strictly below
`SumCheck.evalMod q.modulus q.formula (q.prefixVals ++ b.map Bool.toNat)`. -/
private def honestSumVerifier (x : SumCheckQuery × List Bool) : Bool :=
  let q := x.1
  let rem := q.formula.numVars - q.prefixVals.length
  let b := x.2.take rem
  let s := x.2.drop rem
  let val := SumCheck.evalMod q.modulus q.formula (q.prefixVals ++ b.map Bool.toNat)
  decide (0 < q.modulus) && decide (BitString.boundedBinaryValue (q.modulus + 1) s < val)

private theorem honestSumVerifier_pt :
    ComputableInPolyTime honestSumVerifier (encProd encSumCheckQuery encBits) encBool := by
  have hboolToNat : ComputableInPolyTime
      (fun p : (SumCheckQuery × List Bool) × Bool => p.2.toNat)
      (encProd (encProd encSumCheckQuery encBits) encBool) encUnary :=
    (ComputableInPolyTime.ite' (ComputableInPolyTime.snd _ _) (.const 1) (.const 0)).of_enc_eq
      fun ⟨_, b⟩ => by cases b <;> rfl
  have hb : ComputableInPolyTime
      (fun x : SumCheckQuery × List Bool =>
        x.2.take (x.1.formula.numVars - x.1.prefixVals.length))
      (encProd encSumCheckQuery encBits) encBits := by
    polytime
  have hxs : ComputableInPolyTime
      (fun x : SumCheckQuery × List Bool =>
        x.1.prefixVals ++
          (x.2.take (x.1.formula.numVars - x.1.prefixVals.length)).map Bool.toNat)
      (encProd encSumCheckQuery encBits) (encList encUnary) :=
    ComputableInPolyTime.listAppend' (by polytime)
      (ComputableInPolyTime.mapWithInput (f := fun _ => Bool.toNat)
        (ComputableInPolyTime.bitsToList.comp' hb) hboolToNat)
  unfold honestSumVerifier
  exact ComputableInPolyTime.bool_and' (by polytime)
    (ComputableInPolyTime.unary_lt' (by polytime)
      (SumCheck.computableInPolyTime_evalMod (by polytime) (by polytime) hxs))

private theorem honestSum_mem_SharpP :
    (fun q : SumCheckQuery => honestSum q.formula q.modulus q.prefixVals) ∈
      SharpP encSumCheckQuery := by
  have hlen : ComputableInPolyTime
      (fun q : SumCheckQuery =>
        (q.formula.numVars - q.prefixVals.length) + (Nat.log 2 (q.modulus + 1) + 1))
      encSumCheckQuery encUnary := by
    polytime
  have hcount (q : SumCheckQuery) :
      acceptCount honestSumVerifier q
        ((q.formula.numVars - q.prefixVals.length) + (Nat.log 2 (q.modulus + 1) + 1)) =
        honestSum q.formula q.modulus q.prefixVals := by
    by_cases hmod0 : q.modulus = 0
    · simp [acceptCount, honestSumVerifier, honestSum, hmod0]
    · set rem := q.formula.numVars - q.prefixVals.length
      set w := Nat.log 2 (q.modulus + 1) + 1
      have hw_gt : q.modulus + 1 < 2 ^ w := Nat.lt_pow_succ_log_self one_lt_two (q.modulus + 1)
      have hpos : 0 < q.modulus := Nat.pos_of_ne_zero hmod0
      unfold acceptCount honestSum honestSumVerifier
      simp only [hmod0, ↓reduceIte, hpos, decide_true, Bool.true_and]
      rw [BitString.card_filter_ofFn_add rem w fun u s =>
        decide (BitString.boundedBinaryValue (q.modulus + 1) s <
          SumCheck.evalMod q.modulus q.formula (q.prefixVals ++ u.map Bool.toNat)) = true]
      refine Finset.sum_congr rfl fun b _ => ?_
      set val := SumCheck.evalMod q.modulus q.formula
        (q.prefixVals ++ (List.ofFn b).map Bool.toNat)
      have hval_lt : val < q.modulus := SumCheck.evalMod_lt hpos _ _
      have hfilt : (Finset.univ.filter fun s : Fin w → Bool =>
          decide (BitString.boundedBinaryValue (q.modulus + 1) (List.ofFn s) < val) = true) =
          Finset.univ.filter fun s : Fin w → Bool => BitString.binaryValue (List.ofFn s) < val := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          BitString.boundedBinaryValue_eq, min_lt_iff]
        omega
      rw [hfilt, BitString.card_filter_binaryValue_lt (by omega : val ≤ 2 ^ w)]
  convert mem_SharpP_of_polyTime_length honestSumVerifier_pt hlen using 1
  funext q
  exact (hcount q).symm

/-- Bit `q.bitIdx` of `honestSum q.formula q.modulus q.prefixVals % q.modulus`. -/
private def proverBitSet : Set SumCheckQuery :=
  {q | (honestSum q.formula q.modulus q.prefixVals % q.modulus).testBit q.bitIdx = true}

private theorem proverBitSet_mem_PPolyOn (hPP : PP encBits ⊆ PPolyOn encBits) :
    proverBitSet ∈ PPolyOn encSumCheckQuery := by
  have hmod : ComputableInPolyTime (fun p : SumCheckQuery × ℕ => p.1.modulus)
      (encProd encSumCheckQuery encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hrem : ComputableInPolyTime (fun p : SumCheckQuery × ℕ => p.2 % p.1.modulus)
      (encProd encSumCheckQuery encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _) hmod
  have hg : ComputableInPolyTime
      (fun p : SumCheckQuery × ℕ => (p.2 % p.1.modulus).testBit p.1.bitIdx)
      (encProd encSumCheckQuery encNat) encBool :=
    ComputableInPolyTime.binary_testBit hrem (by polytime)
  exact sharpP_post_mem_PPolyOn_of_PP_subset_PPolyOn hPP sumCheckQueryDecoder
    honestSum_mem_SharpP hg

/-! ### Sum-check parameters and length bounds -/

private def scPrimeLower (φ : CNF ℕ) : ℕ :=
  12 * (φ.numVars + 1) * (φ.vars.length + 1)

private def scPrimeBits (φ : CNF ℕ) : ℕ :=
  Nat.log 2 (6 * (φ.numVars + 1)) + 1

private def scPrimeCount (φ : CNF ℕ) : ℕ :=
  2 ^ scPrimeBits φ

private def scPrimeUpper (φ : CNF ℕ) : ℕ :=
  SumCheck.primeSearchBound (scPrimeLower φ) (scPrimeCount φ)

private def scFieldBits (φ : CNF ℕ) : ℕ :=
  Nat.log 2 (scPrimeUpper φ) + 1

private def scPrimeOf (φ : CNF ℕ) (idx : ℕ) : ℕ :=
  (SumCheck.primeList (scPrimeLower φ) (scPrimeCount φ)).getD idx 2

private theorem lt_scPrimeCount (φ : CNF ℕ) : 6 * (φ.numVars + 1) < scPrimeCount φ :=
  Nat.lt_pow_succ_log_self one_lt_two _

private theorem scPrimeCount_le (φ : CNF ℕ) : scPrimeCount φ ≤ 12 * (φ.numVars + 1) := by
  unfold scPrimeCount scPrimeBits
  rw [pow_succ, Nat.mul_comm]
  have h := Nat.pow_log_le_self 2 (by omega : 6 * (φ.numVars + 1) ≠ 0)
  omega

private theorem scPrimeUpper_pos (φ : CNF ℕ) : 0 < scPrimeUpper φ := by
  unfold scPrimeUpper SumCheck.primeSearchBound
  positivity

private theorem scPrimeUpper_lt_two_pow_scFieldBits (φ : CNF ℕ) :
    scPrimeUpper φ < 2 ^ scFieldBits φ :=
  Nat.lt_pow_succ_log_self one_lt_two _

private theorem two_pow_scFieldBits_le (φ : CNF ℕ) :
    2 ^ scFieldBits φ ≤ 2 * scPrimeUpper φ := by
  unfold scFieldBits
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (scPrimeUpper_pos φ).ne')

private theorem scPrimeLower_expand (φ : CNF ℕ) :
    scPrimeLower φ =
      12 * φ.numVars * φ.vars.length + 12 * φ.numVars + 12 * φ.vars.length + 12 := by
  unfold scPrimeLower
  ring

private theorem scPrimeUpper_le_poly {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    scPrimeUpper φ ≤ 19600 * (n + 1) ^ 4 := by
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have h1 : scPrimeLower φ ≤ 12 * (n + 1) ^ 2 := by
    rw [scPrimeLower, mul_assoc, sq]
    exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul (by omega) (by omega))
  have h2 : scPrimeCount φ ≤ 12 * (n + 1) ^ 2 :=
    (scPrimeCount_le φ).trans
      (Nat.mul_le_mul_left 12 ((by omega : φ.numVars + 1 ≤ n + 1).trans
        (Nat.le_self_pow two_ne_zero _)))
  have h46 : 46 ≤ 46 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right 46 (by positivity)
  unfold scPrimeUpper SumCheck.primeSearchBound
  calc 4 * (scPrimeLower φ + scPrimeCount φ + 46) ^ 2
      ≤ 4 * (70 * (n + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    _ = 19600 * (n + 1) ^ 4 := by ring

private theorem scFieldBits_le_linear {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    scFieldBits φ ≤ 4 * n + 20 := by
  have hpow : scPrimeUpper φ < 2 ^ (4 * n + 19) := by
    have h4 : (n + 1) ^ 4 ≤ 2 ^ (4 * n + 4) := by
      simpa only [← pow_mul, show (n + 1) * 4 = 4 * n + 4 by omega] using
        Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n + 1)).le 4
    calc scPrimeUpper φ ≤ 19600 * (n + 1) ^ 4 := scPrimeUpper_le_poly hD
      _ < 2 ^ 15 * (n + 1) ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ 2 ^ 15 * 2 ^ (4 * n + 4) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ (4 * n + 19) := by rw [← pow_add, show 15 + (4 * n + 4) = 4 * n + 19 by omega]
  have hlog := (Nat.log_lt_iff_lt_pow one_lt_two (scPrimeUpper_pos φ).ne').2 hpow
  unfold scFieldBits
  omega

private theorem scPrimeBits_le_linear {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    scPrimeBits φ ≤ 6 * n + 7 := by
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have hlog : Nat.log 2 (6 * (φ.numVars + 1)) < 6 * (φ.numVars + 1) :=
    Nat.log_lt_self 2 (by omega)
  unfold scPrimeBits
  omega

private noncomputable def scQueryBoundPoly : Polynomial ℕ :=
  Polynomial.C 120000 * (Polynomial.X + 1) ^ 5

private noncomputable def scRandPoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 26 * Polynomial.X + Polynomial.C 7

private theorem scRandLen_le (x : SharpSATTarget) :
    scPrimeBits x.formula + x.formula.numVars * scFieldBits x.formula ≤
      scRandPoly.eval (encSharpSATTarget x).length := by
  set n := (encSharpSATTarget x).length
  have hD : x.formula.vars.length ≤ n :=
    (SAT.length_vars_le x.formula).trans (encSharpSATTarget_formula_length_le x)
  have hm : x.formula.numVars ≤ n := (CNF.numVars_le_length_vars x.formula).trans hD
  refine (Nat.add_le_add (scPrimeBits_le_linear hD)
    (Nat.mul_le_mul hm (scFieldBits_le_linear hD))).trans_eq ?_
  simp only [scRandPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem length_encSumCheckQuery_le {x : SharpSATTarget} {p : ℕ} {r : List ℕ} {u t : ℕ}
    (hp : p < scPrimeUpper x.formula) (hrlen : r.length ≤ x.formula.numVars)
    (hr : ∀ a ∈ r, a < scPrimeUpper x.formula) (hu : u ≤ x.formula.vars.length)
    (ht : t < scFieldBits x.formula) :
    (encSumCheckQuery ⟨x.formula, p, r ++ [u], t⟩).length ≤
      scQueryBoundPoly.eval (encSharpSATTarget x).length := by
  set n := (encSharpSATTarget x).length
  have hcnf : (encCNF x.formula).length ≤ n := encSharpSATTarget_formula_length_le x
  have hD : x.formula.vars.length ≤ n := (SAT.length_vars_le x.formula).trans hcnf
  have hm : x.formula.numVars ≤ n := (CNF.numVars_le_length_vars x.formula).trans hD
  have hU : scPrimeUpper x.formula ≤ 19600 * (n + 1) ^ 4 := scPrimeUpper_le_poly hD
  have hW : scFieldBits x.formula ≤ 4 * n + 20 := scFieldBits_le_linear hD
  have hu_lt : u < scPrimeUpper x.formula := by
    have hB_eq := scPrimeLower_expand x.formula
    unfold scPrimeUpper SumCheck.primeSearchBound
    set s := scPrimeLower x.formula + scPrimeCount x.formula + 46
    have hs2 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
    omega
  have hlist : (encList encUnary (r ++ [u])).length ≤
      2 * ((n + 1) * scPrimeUpper x.formula) + (n + 1) := by
    rw [length_encList]
    refine (List.sum_map_le_length_mul (c := 2 * scPrimeUpper x.formula + 1) fun a ha => ?_).trans
      ?_
    · simp only [encUnary_apply, List.length_replicate]
      rcases List.mem_append.1 ha with ha | ha
      · have := hr a ha
        omega
      · rw [List.mem_singleton.1 ha]
        omega
    · simp only [List.length_append, List.length_singleton, Nat.cast_id]
      exact (Nat.mul_le_mul_right _ (by omega : r.length + 1 ≤ n + 1)).trans_eq (by ring)
  rw [encSumCheckQuery_apply, encSumCheckQueryFields, length_encProd, length_encProd,
    length_encProd]
  simp only [encUnary_apply, List.length_replicate, scQueryBoundPoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  have h1 : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by decide) (n + 1)
  have hU_mul : (n + 1) * scPrimeUpper x.formula ≤ 19600 * (n + 1) ^ 5 :=
    (Nat.mul_le_mul_left _ hU).trans_eq (by ring)
  have hU_le : scPrimeUpper x.formula ≤ 19600 * (n + 1) ^ 5 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hU_mul
  omega

private theorem scPrimeOf_props (φ : CNF ℕ) {idx : ℕ} (hidx : idx < scPrimeCount φ) :
    (scPrimeOf φ idx).Prime ∧ scPrimeLower φ < scPrimeOf φ idx ∧
      scPrimeOf φ idx < scPrimeUpper φ ∧ scPrimeOf φ idx ≤ 2 ^ scFieldBits φ := by
  have hi : idx < (SumCheck.primeList (scPrimeLower φ) (scPrimeCount φ)).length :=
    hidx.trans_le (SumCheck.le_length_primeList _ _)
  obtain ⟨hpr, hgt, hlt⟩ :=
    SumCheck.mem_primeList.1 (List.getD_eq_getElem _ 2 hi ▸ List.getElem_mem hi)
  exact ⟨hpr, hgt, hlt, (hlt.trans (scPrimeUpper_lt_two_pow_scFieldBits φ)).le⟩

/-! ### LFKN checkability of `SharpSATExact` under `PP ⊆ P/poly` -/

@[fun_prop]
private theorem scPrimeLower_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeLower (φ x)) encIn encUnary := by
  polytime [scPrimeLower]

@[fun_prop]
private theorem scPrimeBits_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeBits (φ x)) encIn encUnary := by
  polytime [scPrimeBits]

@[fun_prop]
private theorem scPrimeCount_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeCount (φ x)) encIn encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp (scPrimeBits_pt hφ)) (by polytime)
    fun x => scPrimeCount_le (φ x)

@[fun_prop]
private theorem scPrimeUpper_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeUpper (φ x)) encIn encUnary :=
  SumCheck.computableInPolyTime_primeSearchBound (scPrimeLower_pt hφ) (scPrimeCount_pt hφ)

@[fun_prop]
private theorem scFieldBits_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scFieldBits (φ x)) encIn encUnary := by
  polytime [scFieldBits]

/-- The prime selected by Arthur's first `scPrimeBits x.1.formula` random coins. -/
private def scPrimeAt (P_adv : Polynomial ℕ) (x : SharpSATTarget × List Bool) : ℕ :=
  let φ := x.1.formula
  let coins := x.2.drop (P_adv.eval (encSharpSATTarget x.1).length)
  let idx := BitString.boundedBinaryValue (scPrimeCount φ) (coins.take (scPrimeBits φ))
  scPrimeOf φ idx

/-- The stateless prover oracle decoded from Merlin's advice string `adv` for modulus `p`. -/
private def scOracleOf (S W_blk : Polynomial ℕ) (x : SharpSATTarget) (adv : List Bool) (p : ℕ)
    (rPref : List ℕ) (u : ℕ) : ℕ :=
  let n := (encSharpSATTarget x).length
  let bits := (List.range (scFieldBits x.formula)).map fun t =>
    evalAdvice (S.eval n) (W_blk.eval n) adv
      (encSumCheckQuery ⟨x.formula, p, rPref ++ [u], t⟩)
  BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) bits.reverse

/-- The `φ.numVars` field challenges extracted from Arthur's remaining coins modulo `p`. -/
private def scChallengesAt (P_adv : Polynomial ℕ) (x : SharpSATTarget × List Bool) : List ℕ :=
  let φ := x.1.formula
  let p := scPrimeAt P_adv x
  let coins := x.2.drop (P_adv.eval (encSharpSATTarget x.1).length)
  (BitString.listRows φ.numVars (scFieldBits φ) (coins.drop (scPrimeBits φ))).map fun row =>
    BitString.boundedBinaryValue (2 * scPrimeUpper φ) row % p

/-- The `MA` verifier for `SharpSATExact` parameterized by advice circuit size `S`, block width
`W_blk`, and proof length `P_adv`. -/
private def sharpSATExactMAVerifier (S W_blk P_adv : Polynomial ℕ)
    (x : SharpSATTarget × List Bool) : Bool :=
  let n := (encSharpSATTarget x.1).length
  let adv := x.2.take (P_adv.eval n)
  let p := scPrimeAt P_adv x
  decide (x.1.target ≤ 2 ^ x.1.formula.numVars) &&
    SumCheck.sumCheckVerify x.1.formula p (min p (x.1.target % p))
      (scOracleOf S W_blk x.1 adv p) (scChallengesAt P_adv x)

@[fun_prop]
private theorem scPrimeAt_pt (P_adv : Polynomial ℕ) :
    ComputableInPolyTime (scPrimeAt P_adv) (encProd encSharpSATTarget encBits) encUnary := by
  unfold scPrimeAt scPrimeOf
  have hφ : ComputableInPolyTime (fun x : SharpSATTarget × List Bool => x.1.formula)
      (encProd encSharpSATTarget encBits) encCNF := by
    polytime
  exact ComputableInPolyTime.listGetDWithInput
    (SumCheck.computableInPolyTime_primeList (scPrimeLower_pt hφ) (scPrimeCount_pt hφ))
    (by polytime) 2

private theorem scChallengesAt_pt (P_adv : Polynomial ℕ) :
    ComputableInPolyTime (scChallengesAt P_adv)
      (encProd encSharpSATTarget encBits) (encList encUnary) :=
  ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

/-- Private sum-check oracle call `(target, tape, prefixVals, point)` shared by
`scOracleBit_pt` and `scOracleAt_pt`, replacing depth-4 `.1.1.1.1` tuple chains. -/
private structure SCOracleCall where
  /-- Counting-SAT target instance. -/
  target : SharpSATTarget
  /-- Concatenated advice and randomness tape. -/
  tape : List Bool
  /-- Sum-check challenge prefix values (unary-encoded). -/
  prefixVals : List ℕ
  /-- Current univariate evaluation point (unary-encoded). -/
  point : ℕ

/-- Private right-nested encoding of `SCOracleCall` (`target`, `tape`, `prefixVals` unary list,
`point` unary). -/
private enc_structure encSCOracleCall : SCOracleCall where
  target : encSharpSATTarget,
  tape : encBits,
  prefixVals : (encList encUnary),
  point : encUnary

private theorem scOracleBit_pt (S W_blk P_adv : Polynomial ℕ) :
    ComputableInPolyTime
      (fun t : SCOracleCall × ℕ =>
        evalAdvice (S.eval (encSharpSATTarget t.1.target).length)
          (W_blk.eval (encSharpSATTarget t.1.target).length)
          (t.1.tape.take (P_adv.eval (encSharpSATTarget t.1.target).length))
          (encSumCheckQuery
            ⟨t.1.target.formula, scPrimeAt P_adv (t.1.target, t.1.tape),
              t.1.prefixVals ++ [t.1.point], t.2⟩))
      (encProd encSCOracleCall encUnary)
      encBool :=
  computableInPolyTime_evalAdvice_eval S W_blk (by polytime) (by polytime)
    (ComputableInPolyTime.encoding_comp (by polytime))

private theorem scOracleAt_pt (S W_blk P_adv : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : SCOracleCall =>
        scOracleOf S W_blk q.target
          (q.tape.take (P_adv.eval (encSharpSATTarget q.target).length))
          (scPrimeAt P_adv (q.target, q.tape)) q.prefixVals q.point)
      encSCOracleCall
      encUnary := by
  have hfb : ComputableInPolyTime
      (fun q : SCOracleCall => scFieldBits q.target.formula)
      encSCOracleCall encUnary := by
    polytime
  have hbits : ComputableInPolyTime
      (fun q : SCOracleCall =>
        (List.range (scFieldBits q.target.formula)).map fun t =>
          evalAdvice (S.eval (encSharpSATTarget q.target).length)
            (W_blk.eval (encSharpSATTarget q.target).length)
            (q.tape.take (P_adv.eval (encSharpSATTarget q.target).length))
            (encSumCheckQuery
              ⟨q.target.formula, scPrimeAt P_adv (q.target, q.tape),
                q.prefixVals ++ [q.point], t⟩))
      encSCOracleCall encBits :=
    ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.range.comp' hfb) (scOracleBit_pt S W_blk P_adv)
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime)
    (ComputableInPolyTime.bitsReverse.comp' hbits)

private theorem computableInPolyTime_sharpSATExactMAVerifier (S W_blk P_adv : Polynomial ℕ) :
    ComputableInPolyTime (sharpSATExactMAVerifier S W_blk P_adv)
      (encProd encSharpSATTarget encBits) encBool := by
  have hφ : ComputableInPolyTime (fun x : SharpSATTarget × List Bool => x.1.formula)
      (encProd encSharpSATTarget encBits) encCNF := by
    polytime
  have hK : ComputableInPolyTime (fun x : SharpSATTarget × List Bool => x.1.target)
      (encProd encSharpSATTarget encBits) encNat := by
    polytime
  have hm : ComputableInPolyTime (fun x : SharpSATTarget × List Bool => x.1.formula.numVars)
      (encProd encSharpSATTarget encBits) encUnary := by
    polytime
  have hbound : ComputableInPolyTime
      (fun x : SharpSATTarget × List Bool => decide (x.1.target ≤ 2 ^ x.1.formula.numVars))
      (encProd encSharpSATTarget encBits) encBool :=
    ComputableInPolyTime.binary_le' hK (ComputableInPolyTime.binary_two_pow.comp' hm)
  have hc₀ : ComputableInPolyTime
      (fun x : SharpSATTarget × List Bool =>
        min (scPrimeAt P_adv x) (x.1.target % scPrimeAt P_adv x))
      (encProd encSharpSATTarget encBits) encUnary :=
    ComputableInPolyTime.binary_min_unary' (scPrimeAt_pt P_adv)
      (ComputableInPolyTime.binary_mod' hK
        (ComputableInPolyTime.unary_to_binary.comp' (scPrimeAt_pt P_adv)))
  have hpack : ComputableInPolyTime
      (fun q : ((SharpSATTarget × List Bool) × List ℕ) × ℕ =>
        SCOracleCall.mk q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encSharpSATTarget encBits) (encList encUnary)) encUnary)
      encSCOracleCall := by
    polytime
  have horacle : ComputableInPolyTime
      (fun q : ((SharpSATTarget × List Bool) × List ℕ) × ℕ =>
        scOracleOf S W_blk q.1.1.1
          (q.1.1.2.take (P_adv.eval (encSharpSATTarget q.1.1.1).length))
          (scPrimeAt P_adv q.1.1) q.1.2 q.2)
      (encProd (encProd (encProd encSharpSATTarget encBits) (encList encUnary)) encUnary)
      encUnary :=
    ((scOracleAt_pt S W_blk P_adv).comp' hpack).of_enc_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
  have hver : ComputableInPolyTime
      (fun x : SharpSATTarget × List Bool =>
        SumCheck.sumCheckVerify x.1.formula (scPrimeAt P_adv x)
          (min (scPrimeAt P_adv x) (x.1.target % scPrimeAt P_adv x))
          (scOracleOf S W_blk x.1 (x.2.take (P_adv.eval (encSharpSATTarget x.1).length))
            (scPrimeAt P_adv x))
          (scChallengesAt P_adv x))
      (encProd encSharpSATTarget encBits) encBool :=
    SumCheck.computableInPolyTime_sumCheckVerify hφ (scPrimeAt_pt P_adv) hc₀
      (scChallengesAt_pt P_adv) horacle
  unfold sharpSATExactMAVerifier
  exact ComputableInPolyTime.bool_and' hbound hver

private theorem sharpSATExactMAVerifier_append (S W_blk P_adv : Polynomial ℕ)
    (x : SharpSATTarget) {adv coins : List Bool}
    (hadv : adv.length = P_adv.eval (encSharpSATTarget x).length) :
    sharpSATExactMAVerifier S W_blk P_adv (x, adv ++ coins) =
      (decide (x.target ≤ 2 ^ x.formula.numVars) &&
        let p := scPrimeOf x.formula
          (BitString.boundedBinaryValue (scPrimeCount x.formula)
            (coins.take (scPrimeBits x.formula)))
        SumCheck.sumCheckVerify x.formula p (min p (x.target % p))
          (scOracleOf S W_blk x adv p)
          ((BitString.listRows x.formula.numVars (scFieldBits x.formula)
              (coins.drop (scPrimeBits x.formula))).map fun row =>
            BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) row % p)) := by
  unfold sharpSATExactMAVerifier scChallengesAt scPrimeAt
  simp only [List.take_left' hadv, List.drop_left' hadv]

/-- On valid advice for `proverBitSet`, `scOracleOf` reproduces `SumCheck.partialSum` in `ZMod p`.
-/
private theorem scOracleOf_eq_partialSum {L_prover : Language Bool}
    (hL_spec : ∀ q : SumCheckQuery, q ∈ proverBitSet ↔ encSumCheckQuery q ∈ L_prover)
    {S W_blk : Polynomial ℕ} {α_adv : ℕ → List Bool}
    (hα_eval : ∀ n (w : List Bool), w.length ≤ scQueryBoundPoly.eval n →
      (evalAdvice (S.eval n) (W_blk.eval n) (α_adv n) w = true ↔ w ∈ L_prover))
    {x : SharpSATTarget} {p : ℕ} [Fact p.Prime] (hp_lt : p < scPrimeUpper x.formula)
    {rPref : List ℕ} (hrPref : rPref.length < x.formula.numVars)
    (hltPref : ∀ a ∈ rPref, a < p) {u : ℕ} (hu : u ≤ x.formula.vars.length) :
    ((scOracleOf S W_blk x (α_adv (encSharpSATTarget x).length) p rPref u : ℕ) : ZMod p) =
      SumCheck.partialSum x.formula ((rPref ++ [u]).map (Nat.cast : ℕ → ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  set n := (encSharpSATTarget x).length
  set W := scFieldBits x.formula
  set v := honestSum x.formula p (rPref ++ [u]) % p
  have hv_lt : v < 2 ^ W :=
    (Nat.mod_lt _ hp_prime.pos).trans (hp_lt.trans (scPrimeUpper_lt_two_pow_scFieldBits x.formula))
  have hbits_eq : ((List.range W).map fun t =>
      evalAdvice (S.eval n) (W_blk.eval n) (α_adv n)
        (encSumCheckQuery ⟨x.formula, p, rPref ++ [u], t⟩)) = BitString.lowBits W v :=
    List.map_congr_left fun t ht => by
      have hqlen := length_encSumCheckQuery_le (x := x) hp_lt hrPref.le
        (fun a ha => (hltPref a ha).trans hp_lt) hu (List.mem_range.1 ht)
      rw [Bool.eq_iff_iff, hα_eval n _ hqlen, ← hL_spec]
      rfl
  unfold scOracleOf
  dsimp only
  rw [show scFieldBits x.formula = W from rfl, hbits_eq, BitString.boundedBinaryValue_eq,
    ← BitString.binaryWord_reverse_eq_lowBits hv_lt, List.reverse_reverse,
    BitString.binaryValue_binaryWord,
    Nat.min_eq_right (hv_lt.le.trans (two_pow_scFieldBits_le x.formula))]
  simp only [v, ZMod.natCast_mod, honestSum, hp_prime.ne_zero, ↓reduceIte]
  exact SumCheck.natCast_sum_evalMod_eq_partialSum x.formula (rPref ++ [u])

private theorem sharpSATExactMAVerifier_complete {L_prover : Language Bool}
    (hL_spec : ∀ q : SumCheckQuery, q ∈ proverBitSet ↔ encSumCheckQuery q ∈ L_prover)
    {S W_blk P_adv : Polynomial ℕ} {α_adv : ℕ → List Bool}
    (hα_len : ∀ n, (α_adv n).length = P_adv.eval n)
    (hα_eval : ∀ n (w : List Bool), w.length ≤ scQueryBoundPoly.eval n →
      (evalAdvice (S.eval n) (W_blk.eval n) (α_adv n) w = true ↔ w ∈ L_prover))
    {x : SharpSATTarget} (hx : x ∈ SharpSATExact) :
    ∃ y : Fin (P_adv.eval (encSharpSATTarget x).length) → Bool,
      BoundedErrorAt encSharpSATTarget scRandPoly
        (fun z => sharpSATExactMAVerifier S W_blk P_adv (z.1, List.ofFn y ++ z.2)) x true := by
  set φ := x.formula
  set n := (encSharpSATTarget x).length
  have hK_le : x.target ≤ 2 ^ φ.numVars := hx ▸ CNF.modelCount_le_two_pow_numVars φ
  have hrand_le : scPrimeBits φ + φ.numVars * scFieldBits φ ≤ scRandPoly.eval n := scRandLen_le x
  refine ⟨BitString.ofList (P_adv.eval n) (α_adv n), ?_⟩
  dsimp only [BoundedErrorAt]
  have hall (coins : Fin (scRandPoly.eval n) → Bool) :
      sharpSATExactMAVerifier S W_blk P_adv
        (x, List.ofFn (BitString.ofList (P_adv.eval n) (α_adv n)) ++ List.ofFn coins) =
        true := by
    rw [BitString.ofFn_ofList (hα_len n), sharpSATExactMAVerifier_append S W_blk P_adv x (hα_len n)]
    change (decide (x.target ≤ 2 ^ φ.numVars) && _) = true
    simp only [hK_le, decide_true, Bool.true_and]
    have hidx_lt : BitString.binaryValue ((List.ofFn coins).take (scPrimeBits φ)) <
        scPrimeCount φ := by
      have hlen : ((List.ofFn coins).take (scPrimeBits φ)).length = scPrimeBits φ := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
      simpa only [scPrimeCount, hlen] using
        BitString.binaryValue_lt_two_pow ((List.ofFn coins).take (scPrimeBits φ))
    rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hidx_lt.le]
    obtain ⟨hp_prime, hp_gt, hp_lt, -⟩ := scPrimeOf_props φ hidx_lt
    have : Fact (scPrimeOf φ
        (BitString.binaryValue ((List.ofFn coins).take (scPrimeBits φ)))).Prime :=
      ⟨hp_prime⟩
    have hB_eq := scPrimeLower_expand φ
    rw [Nat.min_eq_right (Nat.mod_lt x.target hp_prime.pos).le]
    exact SumCheck.sumCheckVerify_complete φ (by omega) (x.target % _)
      (by rw [ZMod.natCast_mod, hx]) (scOracleOf S W_blk x (α_adv n) _)
      (fun rPref hrPref hltPref u hu =>
        scOracleOf_eq_partialSum hL_spec hα_eval hp_lt hrPref hltPref hu)
      _ (by rw [List.length_map, BitString.length_listRows])
  rw [Finset.filter_true_of_mem fun coins _ => hall coins,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Number of `(m * W)`-bit challenge strings accepted for the prime chosen by `u`. -/
private def scRowAcc (S W_blk : Polynomial ℕ) (x : SharpSATTarget) (adv : List Bool)
    (u : Fin (scPrimeBits x.formula) → Bool) : ℕ :=
  let p := scPrimeOf x.formula (BitString.binaryValue (List.ofFn u))
  #{v : Fin (x.formula.numVars * scFieldBits x.formula) → Bool |
    SumCheck.sumCheckVerify x.formula p (x.target % p) (scOracleOf S W_blk x adv p)
      ((BitString.listRows x.formula.numVars (scFieldBits x.formula) (List.ofFn v)).map
        fun row => BitString.binaryValue row % p) = true}

/-- Prime-index coin string `u` selects a prime dividing `Δ`. -/
private def scBadPrime (φ : CNF ℕ) (Δ : ℕ) (u : Fin (scPrimeBits φ) → Bool) : Bool :=
  decide (scPrimeOf φ (BitString.binaryValue (List.ofFn u)) ∣ Δ)

/-- The number of accepting `(r + m * W)`-bit coin strings splits across the sampled prime `p`
and removes the `boundedBinaryValue` clamps once each row has width `W`. -/
private theorem scSound_split (S W_blk : Polynomial ℕ) (x : SharpSATTarget) (adv : List Bool) :
    #{w : Fin (scPrimeBits x.formula + x.formula.numVars * scFieldBits x.formula) → Bool |
      (let p := scPrimeOf x.formula
        (BitString.boundedBinaryValue (scPrimeCount x.formula)
          ((List.ofFn w).take (scPrimeBits x.formula)))
      SumCheck.sumCheckVerify x.formula p (min p (x.target % p)) (scOracleOf S W_blk x adv p)
        ((BitString.listRows x.formula.numVars (scFieldBits x.formula)
            ((List.ofFn w).drop (scPrimeBits x.formula))).map fun row =>
          BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) row % p)) = true} =
      ∑ u : Fin (scPrimeBits x.formula) → Bool, scRowAcc S W_blk x adv u := by
  set φ := x.formula
  rw [BitString.card_filter_ofFn_add (scPrimeBits φ) (φ.numVars * scFieldBits φ) fun u w =>
    (let p := scPrimeOf φ (BitString.boundedBinaryValue (scPrimeCount φ) u)
    SumCheck.sumCheckVerify φ p (min p (x.target % p)) (scOracleOf S W_blk x adv p)
      ((BitString.listRows φ.numVars (scFieldBits φ) w).map fun row =>
        BitString.boundedBinaryValue (2 * scPrimeUpper φ) row % p)) = true]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu_lt : BitString.binaryValue (List.ofFn u) < scPrimeCount φ := by
    simpa only [scPrimeCount, List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
  obtain ⟨hp_prime, -, -, -⟩ := scPrimeOf_props φ hu_lt
  set p := scPrimeOf φ (BitString.binaryValue (List.ofFn u))
  refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
  dsimp only
  rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hu_lt.le,
    Nat.min_eq_right (Nat.mod_lt x.target hp_prime.pos).le,
    show (BitString.listRows φ.numVars (scFieldBits φ) (List.ofFn v)).map
        (fun row => BitString.boundedBinaryValue (2 * scPrimeUpper φ) row % p) =
      (BitString.listRows φ.numVars (scFieldBits φ) (List.ofFn v)).map
        (fun row => BitString.binaryValue row % p) from
      List.map_congr_left fun row hrow => by
        have hrow_lt : BitString.binaryValue row < 2 ^ scFieldBits φ := by
          simpa only [BitString.length_of_mem_listRows hrow] using
            BitString.binaryValue_lt_two_pow row
        rw [BitString.boundedBinaryValue_eq,
          Nat.min_eq_right (hrow_lt.le.trans (two_pow_scFieldBits_le φ))]]

/-- At most `φ.numVars` sampled primes divide a nonzero difference `Δ ≤ 2 ^ φ.numVars`, contributing
at most `1/6` of the coin space to false acceptances. -/
private theorem scSound_badPrime_sum {φ : CNF ℕ} {Δ : ℕ} (hΔ_pos : 0 < Δ)
    (hΔ_le : Δ ≤ 2 ^ φ.numVars) {f : (Fin (scPrimeBits φ) → Bool) → ℕ}
    (hf_le : ∀ u, f u ≤ 2 ^ (φ.numVars * scFieldBits φ)) :
    6 * ∑ u ∈ Finset.univ.filter (fun u => scBadPrime φ Δ u = true), f u ≤
      2 ^ (scPrimeBits φ + φ.numVars * scFieldBits φ) := by
  set ps := SumCheck.primeList (scPrimeLower φ) (scPrimeCount φ)
  have hk_len : scPrimeCount φ ≤ ps.length := SumCheck.le_length_primeList _ _
  have hbad_card : (Finset.univ.filter (fun u => scBadPrime φ Δ u = true)).card ≤ φ.numVars := by
    refine (Finset.card_le_card_of_injOn
      (fun u : Fin (scPrimeBits φ) → Bool =>
        (⟨BitString.binaryValue (List.ofFn u), by
          simpa only [scPrimeCount, List.length_ofFn] using
            BitString.binaryValue_lt_two_pow (List.ofFn u)⟩ : Fin (scPrimeCount φ)))
      (fun u hu => ?_) (fun u _ v _ huv => ?_)).trans
      (SumCheck.card_prime_dvd_le_of_le_two_pow (ps := ps) (SumCheck.nodup_primeList _ _)
        (fun p hp => (SumCheck.mem_primeList.1 hp).1) hΔ_pos hΔ_le)
    · have hu' : scPrimeOf φ (BitString.binaryValue (List.ofFn u)) ∣ Δ := by
        simpa only [scBadPrime, decide_eq_true_eq] using
          (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt_k : BitString.binaryValue (List.ofFn u) < scPrimeCount φ := by
        simpa only [scPrimeCount, List.length_ofFn] using
          BitString.binaryValue_lt_two_pow (List.ofFn u)
      have hlt : BitString.binaryValue (List.ofFn u) < ps.length := hlt_k.trans_le hk_len
      rwa [List.getD_congr_default hlt _ 2]
    · exact List.ofFn_injective (BitString.binaryValue_injective_of_length_eq
        (by rw [List.length_ofFn, List.length_ofFn]) (congrArg Fin.val huv))
  have h6m : 6 * φ.numVars ≤ 2 ^ scPrimeBits φ := by
    have := lt_scPrimeCount φ
    change 6 * φ.numVars ≤ scPrimeCount φ
    omega
  have hsum_le : ∑ u ∈ Finset.univ.filter (fun u => scBadPrime φ Δ u = true), f u ≤
      (Finset.univ.filter (fun u => scBadPrime φ Δ u = true)).card *
        2 ^ (φ.numVars * scFieldBits φ) :=
    Finset.sum_le_card_nsmul _ _ _ fun u _ => hf_le u
  calc 6 * ∑ u ∈ Finset.univ.filter (fun u => scBadPrime φ Δ u = true), f u
      ≤ (6 * (Finset.univ.filter (fun u => scBadPrime φ Δ u = true)).card) *
          2 ^ (φ.numVars * scFieldBits φ) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_left 6 hsum_le
    _ ≤ (6 * φ.numVars) * 2 ^ (φ.numVars * scFieldBits φ) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hbad_card)
    _ ≤ 2 ^ scPrimeBits φ * 2 ^ (φ.numVars * scFieldBits φ) := Nat.mul_le_mul_right _ h6m
    _ = 2 ^ (scPrimeBits φ + φ.numVars * scFieldBits φ) := (pow_add 2 _ _).symm

/-- For every prime `p` not dividing `|SharpSAT φ - K|`, fixed-prime sum-check soundness bounds
the false-acceptance probability by `1/6`. -/
private theorem scSound_goodPrime_sum (S W_blk : Polynomial ℕ) {x : SharpSATTarget}
    (adv : List Bool) :
    6 * ∑ u ∈ Finset.univ.filter (fun u => ¬scBadPrime x.formula
        (if x.target ≤ SharpSAT x.formula then SharpSAT x.formula - x.target
         else x.target - SharpSAT x.formula) u = true),
        scRowAcc S W_blk x adv u ≤
      2 ^ (scPrimeBits x.formula + x.formula.numVars * scFieldBits x.formula) := by
  set φ := x.formula
  set Δ := if x.target ≤ SharpSAT φ then SharpSAT φ - x.target else x.target - SharpSAT φ
  have hB_eq := scPrimeLower_expand φ
  rw [Finset.mul_sum]
  calc ∑ u ∈ Finset.univ.filter (fun u => ¬scBadPrime φ Δ u = true), 6 * scRowAcc S W_blk x adv u
      ≤ (Finset.univ.filter (fun u : Fin (scPrimeBits φ) → Bool => ¬scBadPrime φ Δ u = true)).card *
          2 ^ (φ.numVars * scFieldBits φ) :=
        Finset.sum_le_card_nsmul _ _ _ fun u hu => by
          have hnot : ¬scPrimeOf φ (BitString.binaryValue (List.ofFn u)) ∣ Δ := by
            simpa only [scBadPrime, decide_eq_true_eq] using (Finset.mem_filter.1 hu).2
          have hu_lt : BitString.binaryValue (List.ofFn u) < scPrimeCount φ := by
            simpa only [scPrimeCount, List.length_ofFn] using
              BitString.binaryValue_lt_two_pow (List.ofFn u)
          obtain ⟨hp_prime, hp_gt, -, hp_leW⟩ := scPrimeOf_props φ hu_lt
          dsimp only [scRowAcc]
          revert hnot hp_prime hp_gt hp_leW
          generalize scPrimeOf φ (BitString.binaryValue (List.ofFn u)) = p
          intro hnot hp_prime hp_gt hp_leW
          have : Fact p.Prime := ⟨hp_prime⟩
          have hc_ne : ((x.target % p : ℕ) : ZMod p) ≠ (SharpSAT φ : ZMod p) := by
            rw [ZMod.natCast_mod]
            intro heq
            have hmod := (ZMod.natCast_eq_natCast_iff' x.target (SharpSAT φ) p).1 heq
            apply hnot
            dsimp only [Δ]
            split_ifs with hle
            · exact (Nat.modEq_iff_dvd' hle).1 hmod
            · exact (Nat.modEq_iff_dvd' (Nat.le_of_not_ge hle)).1 hmod.symm
          have hsound := SumCheck.sumCheckVerify_sound φ (by omega : φ.vars.length < p) hp_leW
            (x.target % p) hc_ne (scOracleOf S W_blk x adv p)
          refine Nat.le_of_mul_le_mul_left ?_ hp_prime.pos
          calc p * (6 * _) = 6 * (p * _) := by ring
            _ ≤ 6 * (2 * φ.numVars * φ.vars.length * 2 ^ (φ.numVars * scFieldBits φ)) :=
                Nat.mul_le_mul_left 6 hsound
            _ = (12 * φ.numVars * φ.vars.length) * 2 ^ (φ.numVars * scFieldBits φ) := by ring
            _ ≤ p * 2 ^ (φ.numVars * scFieldBits φ) :=
                Nat.mul_le_mul_right _ (by omega : 12 * φ.numVars * φ.vars.length ≤ p)
    _ ≤ 2 ^ scPrimeBits φ * 2 ^ (φ.numVars * scFieldBits φ) :=
        Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
    _ = 2 ^ (scPrimeBits φ + φ.numVars * scFieldBits φ) := (pow_add 2 _ _).symm

private theorem sharpSATExactMAVerifier_sound (S W_blk P_adv : Polynomial ℕ)
    {x : SharpSATTarget} (hx : x ∉ SharpSATExact) :
    ∀ y : Fin (P_adv.eval (encSharpSATTarget x).length) → Bool,
      BoundedErrorAt encSharpSATTarget scRandPoly
        (fun z => sharpSATExactMAVerifier S W_blk P_adv (z.1, List.ofFn y ++ z.2)) x false := by
  set φ := x.formula
  set n := (encSharpSATTarget x).length
  intro y
  set adv := List.ofFn y
  have hadv_len : adv.length = P_adv.eval n := List.length_ofFn
  dsimp only [BoundedErrorAt]
  by_cases hK_le : x.target ≤ 2 ^ φ.numVars
  · let Vcoins (w : List Bool) : Bool :=
      let p := scPrimeOf φ (BitString.boundedBinaryValue (scPrimeCount φ) (w.take (scPrimeBits φ)))
      SumCheck.sumCheckVerify φ p (min p (x.target % p)) (scOracleOf S W_blk x adv p)
        ((BitString.listRows φ.numVars (scFieldBits φ) (w.drop (scPrimeBits φ))).map fun row =>
          BitString.boundedBinaryValue (2 * scPrimeUpper φ) row % p)
    have hV_eq (coins : Fin (scRandPoly.eval n) → Bool) :
        sharpSATExactMAVerifier S W_blk P_adv (x, adv ++ List.ofFn coins) =
          Vcoins ((List.ofFn coins).take (scPrimeBits φ + φ.numVars * scFieldBits φ)) := by
      rw [sharpSATExactMAVerifier_append S W_blk P_adv x hadv_len]
      change (decide (x.target ≤ 2 ^ φ.numVars) && Vcoins (List.ofFn coins)) = _
      simp only [hK_le, decide_true, Bool.true_and, Vcoins, List.take_take,
        Nat.min_eq_left (Nat.le_add_right (scPrimeBits φ) _), List.drop_take,
        Nat.add_sub_cancel_left, BitString.listRows_take]
    simp_rw [hV_eq]
    have hrand_le : scPrimeBits φ + φ.numVars * scFieldBits φ ≤ scRandPoly.eval n := scRandLen_le x
    refine BitString.mul_two_pow_le_mul_card_filter_take hrand_le
      (fun w => Vcoins w = false) ?_
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w : Fin (scPrimeBits φ + φ.numVars * scFieldBits φ) → Bool =>
        Vcoins (List.ofFn w) = false)
    simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htot
    suffices hacc : 6 * #{w : Fin (scPrimeBits φ + φ.numVars * scFieldBits φ) → Bool |
          Vcoins (List.ofFn w) = true} ≤
        2 * 2 ^ (scPrimeBits φ + φ.numVars * scFieldBits φ) by omega
    set Δ := if x.target ≤ SharpSAT φ then SharpSAT φ - x.target else x.target - SharpSAT φ
    have hΔ_pos : 0 < Δ := by
      have hK_ne : SharpSAT φ ≠ x.target := hx
      dsimp only [Δ]
      split_ifs <;> omega
    have hΔ_le : Δ ≤ 2 ^ φ.numVars := by
      have : SharpSAT φ ≤ 2 ^ φ.numVars := CNF.modelCount_le_two_pow_numVars φ
      dsimp only [Δ]
      split_ifs <;> omega
    rw [scSound_split S W_blk x adv, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (fun u => scBadPrime φ Δ u = true), mul_add]
    exact (Nat.add_le_add
      (scSound_badPrime_sum hΔ_pos hΔ_le fun _ => by
        simpa only [scRowAcc] using (Finset.card_filter_le _ _).trans_eq (by simp [φ]))
      (scSound_goodPrime_sum S W_blk adv)).trans_eq (by ring)
  · have hall (coins : Fin (scRandPoly.eval n) → Bool) :
        sharpSATExactMAVerifier S W_blk P_adv (x, adv ++ List.ofFn coins) = false := by
      rw [sharpSATExactMAVerifier_append S W_blk P_adv x hadv_len]
      change (decide (x.target ≤ 2 ^ φ.numVars) && _) = false
      simp only [hK_le, decide_false, Bool.false_and]
    rw [Finset.filter_true_of_mem fun coins _ => hall coins,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega

/-- **LFKN checkability of `#SAT` under `PP ⊆ P/poly`**
[Lund, Fortnow, Karloff and Nisan][LundFortnowKarloffNisan1992],
[Vinodchandran][Vinodchandran2005]: if `PP ⊆ P/poly`, then `SharpSATExact ∈ MA`. -/
theorem SharpSATExact_mem_MA_of_PP_subset_PPolyOn (hPP : PP encBits ⊆ PPolyOn encBits) :
    SharpSATExact ∈ MA encSharpSATTarget := by
  obtain ⟨L_prover, hL_PPoly, hL_spec⟩ := proverBitSet_mem_PPolyOn hPP
  obtain ⟨S, W_blk, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
    PPoly.exists_evalAdvice hL_PPoly scQueryBoundPoly
  exact ⟨P_adv, scRandPoly, sharpSATExactMAVerifier S W_blk P_adv,
    computableInPolyTime_sharpSATExactMAVerifier S W_blk P_adv, fun x =>
      ⟨sharpSATExactMAVerifier_complete hL_spec hα_len hα_eval,
        sharpSATExactMAVerifier_sound S W_blk P_adv⟩⟩

/-! ### Collapse `PP ⊆ P/poly → PH ⊆ MA ⊆ PP` and Vinodchandran's theorem -/

private noncomputable def bitSharpSATTargetPoly (B_len : Polynomial ℕ) : Polynomial ℕ :=
  2 * B_len + 1 + (B_len + 1)

private noncomputable def bitSharpSATProofPoly (B_len q_e : Polynomial ℕ) : Polynomial ℕ :=
  (B_len + 1) + q_e.comp (bitSharpSATTargetPoly B_len)

/-- `MA` verifier deciding one bit `p_bit(|enc a|)` of `SharpSAT (r a)`: Merlin sends the claimed
count `K` in `K_bits(|enc a|)` bits together with an `MA` certificate for `(r a, K) ∈ SharpSATExact`
under `(q_e, p_e, V_e)`. -/
private def bitSharpSATVerifier {α : Type} (enc : α ↪ List Bool) (r : α → CNF ℕ)
    (K_bits Q p_bit q_e p_e : Polynomial ℕ) (V_e : SharpSATTarget × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let K := BitString.binaryValue (x.2.take (K_bits.eval n))
  let inst : SharpSATTarget := ⟨r x.1, K⟩
  let m := (encSharpSATTarget inst).length
  let y_e := (x.2.drop (K_bits.eval n)).take (q_e.eval m)
  let coins_e := (x.2.drop (Q.eval n)).take (p_e.eval m)
  K.testBit (p_bit.eval n) && V_e (inst, y_e ++ coins_e)

private theorem bitSharpSATVerifier_pt {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    (hr : ComputableInPolyTime r enc encCNF)
    (K_bits Q p_bit q_e p_e : Polynomial ℕ) {V_e : SharpSATTarget × List Bool → Bool}
    (hV_e : ComputableInPolyTime V_e (encProd encSharpSATTarget encBits) encBool) :
    ComputableInPolyTime (bitSharpSATVerifier enc r K_bits Q p_bit q_e p_e V_e)
      (encProd enc encBits) encBool := by
  let encIn := encProd enc encBits
  have hwK : ComputableInPolyTime
      (fun x : α × List Bool => x.2.take (K_bits.eval (enc x.1).length)) encIn encBits := by
    polytime
  have hK : ComputableInPolyTime
      (fun x : α × List Bool => BitString.binaryValue (x.2.take (K_bits.eval (enc x.1).length)))
      encIn encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp' hwK
  have hr' : ComputableInPolyTime (fun x : α × List Bool => r x.1) encIn encCNF := by
    polytime
  have hinst : ComputableInPolyTime
      (fun x : α × List Bool =>
        (⟨r x.1, BitString.binaryValue (x.2.take (K_bits.eval (enc x.1).length))⟩ :
          SharpSATTarget))
      encIn encSharpSATTarget :=
    encSharpSATTarget_mk_polyTime hr' hK
  have hm : ComputableInPolyTime
      (fun x : α × List Bool =>
        (encSharpSATTarget
          ⟨r x.1, BitString.binaryValue (x.2.take (K_bits.eval (enc x.1).length))⟩).length)
      encIn encUnary :=
    (ComputableInPolyTime.encoding_length encSharpSATTarget).comp' hinst
  have hdrop1 : ComputableInPolyTime
      (fun x : α × List Bool => x.2.drop (K_bits.eval (enc x.1).length)) encIn encBits := by
    polytime
  have hdrop2 : ComputableInPolyTime
      (fun x : α × List Bool => x.2.drop (Q.eval (enc x.1).length)) encIn encBits := by
    polytime
  have hy_e := ComputableInPolyTime.bitsTakeWithInput hdrop1
    ((ComputableInPolyTime.unary_eval q_e).comp' hm)
  have hcoins_e := ComputableInPolyTime.bitsTakeWithInput hdrop2
    ((ComputableInPolyTime.unary_eval p_e).comp' hm)
  unfold bitSharpSATVerifier
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_testBit hK (by polytime))
    (hV_e.comp' (hinst.prod (ComputableInPolyTime.bitsAppend hy_e hcoins_e)))

private theorem bitSharpSATTarget_poly_le {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len : Polynomial ℕ} (p : Polynomial ℕ) {a : α}
    (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    {w_K : List Bool} (hw_K : w_K.length = (B_len + 1).eval (enc a).length) :
    p.eval (encSharpSATTarget ⟨r a, BitString.binaryValue w_K⟩).length ≤
      (p.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length := by
  have htarget_le :
      (encSharpSATTarget ⟨r a, BitString.binaryValue w_K⟩).length ≤
        (bitSharpSATTargetPoly B_len).eval (enc a).length := by
    simp only [encSharpSATTarget_apply, encSharpSATTargetFields, length_encProd,
      bitSharpSATTargetPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    have hbits_le : (encNat (BitString.binaryValue w_K)).length ≤
        (B_len + 1).eval (enc a).length := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      simpa only [hw_K] using BitString.binaryValue_lt_two_pow w_K
    simp only [Polynomial.eval_add, Polynomial.eval_one] at hbits_le
    omega
  exact Polynomial.eval_comp (p := p) (q := bitSharpSATTargetPoly B_len) ▸
    Polynomial.eval_mono p htarget_le

private theorem bitSharpSATVerifier_run {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len p_bit q_e p_e : Polynomial ℕ} {V_e : SharpSATTarget × List Bool → Bool}
    {a : α} (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    (y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool)
    (coins : Fin ((p_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length) → Bool) :
    bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e V_e
        (a, List.ofFn y ++ List.ofFn coins) =
      ((BitString.binaryValue ((List.ofFn y).take ((B_len + 1).eval (enc a).length))).testBit
          (p_bit.eval (enc a).length) &&
        V_e (⟨r a, BitString.binaryValue ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩,
          ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
              (q_e.eval (encSharpSATTarget
                ⟨r a, BitString.binaryValue
                  ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩).length) ++
            (List.ofFn coins).take
              (p_e.eval (encSharpSATTarget
                ⟨r a, BitString.binaryValue
                  ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩).length))) := by
  have hQ_eval : (bitSharpSATProofPoly B_len q_e).eval (enc a).length =
      (B_len + 1).eval (enc a).length +
        (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length :=
    Polynomial.eval_add
  have h1 : (List.ofFn y ++ List.ofFn coins).take ((B_len + 1).eval (enc a).length) =
      (List.ofFn y).take ((B_len + 1).eval (enc a).length) :=
    List.take_append_of_le_length (by rw [List.length_ofFn]; omega)
  have hwK : ((List.ofFn y).take ((B_len + 1).eval (enc a).length)).length =
      (B_len + 1).eval (enc a).length := by
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
  have hq' := bitSharpSATTarget_poly_le q_e hB_len hwK
  have h2 : ((List.ofFn y ++ List.ofFn coins).drop ((B_len + 1).eval (enc a).length)).take
      (q_e.eval (encSharpSATTarget ⟨r a, BitString.binaryValue
        ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩).length) =
      ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
      (q_e.eval (encSharpSATTarget ⟨r a, BitString.binaryValue
        ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩).length) := by
    rw [List.drop_append_of_le_length (by rw [List.length_ofFn]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, List.length_ofFn]; omega)]
  have h3 : (List.ofFn y ++ List.ofFn coins).drop
      ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) = List.ofFn coins :=
    List.drop_left' List.length_ofFn
  dsimp only [bitSharpSATVerifier]
  rw [h1, h2, h3]

private theorem bitSharpSATVerifier_complete {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len p_bit q_e p_e : Polynomial ℕ} {V_e : SharpSATTarget × List Bool → Bool}
    (hMA_e : IsMerlinArthurVerifier encSharpSATTarget q_e p_e V_e SharpSATExact)
    {a : α} (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    (hbit : (SharpSAT (r a)).testBit (p_bit.eval (enc a).length) = true) :
    ∃ y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool,
      BoundedErrorAt enc (p_e.comp (bitSharpSATTargetPoly B_len))
        (fun z => bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e)
          p_bit q_e p_e V_e (z.1, List.ofFn y ++ z.2))
        a true := by
  set K := SharpSAT (r a)
  have hK_lt : K < 2 ^ (B_len + 1).eval (enc a).length := by
    have h2 : (r a).numVars ≤ B_len.eval (enc a).length :=
      ((CNF.numVars_le_length_vars (r a)).trans (SAT.length_vars_le (r a))).trans hB_len
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    exact (CNF.modelCount_le_two_pow_numVars (r a)).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by omega))
  obtain ⟨u_K, hu_K⟩ := BitString.exists_binaryValue_eq hK_lt
  obtain ⟨y₀, hy₀⟩ := (hMA_e ⟨r a, K⟩).1 rfl
  have hq_le : q_e.eval (encSharpSATTarget ⟨r a, K⟩).length ≤
      (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length :=
    hu_K ▸ bitSharpSATTarget_poly_le q_e hB_len (w_K := List.ofFn u_K) List.length_ofFn
  have hp_le : p_e.eval (encSharpSATTarget ⟨r a, K⟩).length ≤
      (p_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length :=
    hu_K ▸ bitSharpSATTarget_poly_le p_e hB_len (w_K := List.ofFn u_K) List.length_ofFn
  have hQ_eval : (bitSharpSATProofPoly B_len q_e).eval (enc a).length =
      (B_len + 1).eval (enc a).length +
        (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length :=
    Polynomial.eval_add
  let y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool :=
    BitString.ofList _ (List.ofFn u_K ++ List.ofFn y₀)
  have hy_take : (List.ofFn y).take ((B_len + 1).eval (enc a).length) = List.ofFn u_K := by
    rw [BitString.ofFn_ofList_eq_take, List.take_take,
      Nat.min_eq_left (by omega : (B_len + 1).eval (enc a).length ≤ _),
      List.append_assoc, List.take_left' List.length_ofFn]
  have hy_drop : ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
      (q_e.eval (encSharpSATTarget ⟨r a, K⟩).length) = List.ofFn y₀ := by
    rw [BitString.ofFn_ofList_eq_take, List.drop_take, List.append_assoc,
      List.drop_left' List.length_ofFn, List.take_take,
      Nat.min_eq_left (by omega : q_e.eval (encSharpSATTarget ⟨r a, K⟩).length ≤
        (bitSharpSATProofPoly B_len q_e).eval (enc a).length - (B_len + 1).eval (enc a).length),
      List.take_left' List.length_ofFn]
  refine ⟨y, ?_⟩
  dsimp only [BoundedErrorAt]
  have heq (coins : Fin ((p_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length) → Bool) :
      bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e V_e
          (a, List.ofFn y ++ List.ofFn coins) =
        V_e (⟨r a, K⟩, List.ofFn y₀ ++
          (List.ofFn coins).take (p_e.eval (encSharpSATTarget ⟨r a, K⟩).length)) := by
    rw [bitSharpSATVerifier_run hB_len y coins, hy_take, hu_K, hy_drop, hbit, Bool.true_and]
  simp_rw [heq]
  exact BitString.mul_two_pow_le_mul_card_filter_take hp_le
    (fun w => V_e (⟨r a, K⟩, List.ofFn y₀ ++ w) = true) hy₀

private theorem bitSharpSATVerifier_sound {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len p_bit q_e p_e : Polynomial ℕ} {V_e : SharpSATTarget × List Bool → Bool}
    (hMA_e : IsMerlinArthurVerifier encSharpSATTarget q_e p_e V_e SharpSATExact)
    {a : α} (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    (hbit_false : (SharpSAT (r a)).testBit (p_bit.eval (enc a).length) ≠ true) :
    ∀ y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool,
      BoundedErrorAt enc (p_e.comp (bitSharpSATTargetPoly B_len))
        (fun z => bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e)
          p_bit q_e p_e V_e (z.1, List.ofFn y ++ z.2))
        a false := by
  have hQ_eval : (bitSharpSATProofPoly B_len q_e).eval (enc a).length =
      (B_len + 1).eval (enc a).length +
        (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length :=
    Polynomial.eval_add
  intro y
  dsimp only [BoundedErrorAt]
  let w_K := (List.ofFn y).take ((B_len + 1).eval (enc a).length)
  have hwK_len : w_K.length = (B_len + 1).eval (enc a).length := by
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
  let K := BitString.binaryValue w_K
  by_cases hbit : K.testBit (p_bit.eval (enc a).length) = true
  · have hK_ne : SharpSAT (r a) ≠ K := fun heq => hbit_false (heq ▸ hbit)
    have hq_le := bitSharpSATTarget_poly_le q_e hB_len hwK_len
    have hp_le := bitSharpSATTarget_poly_le p_e hB_len hwK_len
    let y_e_list := ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
      (q_e.eval (encSharpSATTarget ⟨r a, K⟩).length)
    have hye_len : y_e_list.length = q_e.eval (encSharpSATTarget ⟨r a, K⟩).length := by
      dsimp only [y_e_list, K]
      rw [List.length_take, List.length_drop, List.length_ofFn, Nat.min_eq_left (by omega)]
    have hrej := (hMA_e ⟨r a, K⟩).2 hK_ne
      (BitString.ofList (q_e.eval (encSharpSATTarget ⟨r a, K⟩).length) y_e_list)
    rw [BitString.ofFn_ofList hye_len] at hrej
    have heq (coins : Fin ((p_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length) → Bool) :
        bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e V_e
            (a, List.ofFn y ++ List.ofFn coins) =
          V_e (⟨r a, K⟩, y_e_list ++
            (List.ofFn coins).take (p_e.eval (encSharpSATTarget ⟨r a, K⟩).length)) := by
      rw [bitSharpSATVerifier_run hB_len y coins]
      change (K.testBit (p_bit.eval (enc a).length) && _) = _
      rw [hbit, Bool.true_and]
    simp_rw [heq]
    exact BitString.mul_two_pow_le_mul_card_filter_take hp_le
      (fun w => V_e (⟨r a, K⟩, y_e_list ++ w) = false) hrej
  · rw [Finset.filter_true_of_mem fun coins _ => by
        rw [bitSharpSATVerifier_run hB_len y coins]
        change (K.testBit (p_bit.eval (enc a).length) && _) = false
        rw [Bool.eq_false_iff.2 hbit, Bool.false_and]]
    simp

/-- **Collapse of `PH` into `MA` under `PP ⊆ P/poly`** [Vinodchandran][Vinodchandran2005]:
by Toda's theorem and parsimonious Cook–Levin, every `PH` problem reduces to one bit of
`SharpSAT (r a)`, certified in `MA` via `SharpSATExact`. -/
theorem PH_subset_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PH enc ⊆ MA enc := by
  intro L hL
  obtain ⟨f, hf, p_bit, hL_bit⟩ :=
    exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  obtain ⟨q_e, p_e, V_e, hV_e, hMA_e⟩ := SharpSATExact_mem_MA_of_PP_subset_PPolyOn hPP
  obtain ⟨B_len, hB_len⟩ :=
    ((ComputableInPolyTime.encoding_length encCNF).comp' hr).polyBounded.exists_polynomial
  refine ⟨bitSharpSATProofPoly B_len q_e, p_e.comp (bitSharpSATTargetPoly B_len),
    bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e V_e,
    bitSharpSATVerifier_pt hr (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e hV_e,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · exact bitSharpSATVerifier_complete hMA_e (hB_len a) (by rw [← hfr a]; exact (hL_bit a).1 ha)
  · exact bitSharpSATVerifier_sound hMA_e (hB_len a) fun hbit =>
      ha ((hL_bit a).2 (by rw [hfr a]; exact hbit))

/-- **Collapse of `PH` into `PP` under `PP ⊆ P/poly`**, combining `PH ⊆ MA` and `MA ⊆ PP`. -/
theorem PH_subset_PP_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PH enc ⊆ PP enc :=
  (PH_subset_MA_of_PP_subset_PPolyOn hPP).trans MA_subset_PP

/-- **Vinodchandran's theorem** [Vinodchandran][Vinodchandran2005]: for every fixed `k`, some
language in `PP` lies in no circuit-size class `SIZE (c (n + 1) ^ k)` (either `PP ⊄ P/poly`, or
`PP ⊆ P/poly` collapses `PH ⊆ PP` and imports Kannan's `Σ₃` lower bound). -/
theorem exists_mem_PP_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  by_cases hPP : PP encBits ⊆ PPolyOn encBits
  · exact ⟨Kannan.language k,
      PH_subset_PP_of_PP_subset_PPolyOn hPP
        (SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three k)),
      Kannan.language_notMem_SIZE k⟩
  · obtain ⟨L, hLPP, hLnP⟩ := Set.not_subset.1 hPP
    exact ⟨L, hLPP, fun c hc => hLnP (mem_PPolyOn_encBits_iff.2
      (mem_PPoly_iff_exists_mem_SIZE.2 ⟨max c k, SIZE_mono (fun n => Nat.mul_le_mul
        (le_max_left c k) (Nat.pow_le_pow_right n.succ_pos (le_max_right c k))) hc⟩))⟩

end Cslib.Complexity
