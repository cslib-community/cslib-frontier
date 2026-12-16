/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.PermanentCollapse
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-returning permanent function oracles for Kabanets–Impagliazzo

This module bridges the bit-graph oracle verification results for the 0/1 permanent
(`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification` and
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division`) to the
word-returning function-oracle complexity classes `Cslib.Complexity.PWithFunctionOracle` and
`Cslib.Complexity.NPWithFunctionOracle` ([AroraBarak07], Lemma 16.25;
[KabanetsImpagliazzo2004]), remaining inside the restricted encoded-bit-size division-free integer
and division-valid rational circuit models (`HasPolyBitSizeIntCircuits`,
`HasSubexpBitSizeIntCircuits`, `HasPolyBitSizeRatDivCircuits`,
`HasSubexpBitSizeRatDivCircuits`; unrestricted `VP ℤ` and `VPDiv ℚ` stay open under #16470 and
#891).

Specifically:

1. `Cslib.Circuits.Arithmetic.zeroOnePermanentOracle` and
   `Cslib.Circuits.Arithmetic.intPermanentOracle` package total word-returning function oracles for
   `ZeroOnePermanent` and `IntPermanent` via `Cslib.Complexity.canonicalFunctionOracle`, answering
   canonical encoded tables (`encBoolTable`, `encIntTable`) with `encNat` / `encIntBin` outputs and
   rejecting malformed query strings with `[]`.
2. Any word oracle `V` answering canonical `encIntTable` inputs with `encIntBin (IntPermanent A)`
   (whatever its behavior on malformed strings) computes `bitGraph encBoolTable ZeroOnePermanent`
   in one query (`bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent`), yielding
   `P^{bitGraph ZeroOnePermanent} ⊆ P^V`, `NP^{bitGraph ZeroOnePermanent} ⊆ NP^V`, and
   `PH ⊆ P^V` (`PH_subset_PWithFunctionOracle_intPermanent`, combining Toda + Valiant).
3. Conversely, via Goldreich's Proposition 6.22 (`metricReducible_intPermanent_zeroOnePermanent`),
   any oracle agreeing with `IntPermanent` on `encIntTable` and with a polynomial-time fallback on
   non-canonical strings computes in `FP^{bitGraph encBoolTable ZeroOnePermanent}`, so
   `P^intPermanentOracle = P^{bitGraph ZeroOnePermanent}` and
   `NP^intPermanentOracle = NP^{bitGraph ZeroOnePermanent}` (and likewise for
   `zeroOnePermanentOracle`).
4. Substituting the `NP ∩ coNP` and `NSUBEXP ∩ coNSUBEXP` permanent verification theorems yields
   `PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`,
   `NPWithFunctionOracle intPermanentOracle enc = NP enc`, and
   `PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc` across both division-free integer
   and rational-division polynomial/subexponential encoded-bit-size regimes, together with
   `NEXP ⊄ P/poly` collapse steps routed through `PH ⊆ P^V`.

## Main definitions

* `Cslib.Circuits.Arithmetic.zeroOnePermanentOracle`: canonical word-returning `ZeroOnePermanent`
  oracle (`encBoolTable → encNat`).
* `Cslib.Circuits.Arithmetic.intPermanentOracle`: canonical word-returning `IntPermanent` oracle
  (`encIntTable → encIntBin`).

## Main results

* `Cslib.Circuits.Arithmetic.intPermanent_computableInPolyTimeWithOracle`,
  `Cslib.Circuits.Arithmetic.computableInPolyTimeWithOracle_intPermanentOracle`,
  `Cslib.Circuits.Arithmetic.computableInPolyTimeWithOracle_zeroOnePermanentOracle`: `FP` oracle
  computability relative to `bitGraph encBoolTable ZeroOnePermanent`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent`,
  `Cslib.Circuits.Arithmetic.PH_subset_PWithFunctionOracle_intPermanent`: simulating
  `bitGraph encBoolTable ZeroOnePermanent` and `PH` with any word oracle answering `IntPermanent`
  on canonical tables.
* `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_eq`,
  `Cslib.Circuits.Arithmetic.NPWithFunctionOracle_intPermanentOracle_eq`,
  `Cslib.Circuits.Arithmetic.PWithFunctionOracle_zeroOnePermanentOracle_eq`,
  `Cslib.Circuits.Arithmetic.NPWithFunctionOracle_zeroOnePermanentOracle_eq`: exact equivalence of
  word-returning `P` and `NP` permanent oracles with the 0/1 permanent bit graph.
* `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP`,
  `Cslib.Circuits.Arithmetic.NPWithFunctionOracle_intPermanentOracle_eq_NP`,
  `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_ratDiv`,
  `Cslib.Circuits.Arithmetic.NPWithFunctionOracle_intPermanentOracle_eq_NP_ratDiv`: `NP ∩ coNP`
  and `NP` lowness of `intPermanentOracle`.
* `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP_subexpInt`,
  `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP_ratDiv`,
  `Cslib.Circuits.Arithmetic.PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP_subexpRatDiv`:
  `NSUBEXP` inclusions for `PWithFunctionOracle intPermanentOracle`.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_PWithFunctionOracle_intPerm_NP`,
  `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_PWithFunctionOracle_intPerm_NSUBEXP`:
  `NEXP ⊄ P/poly` collapse steps via word-returning `PWithFunctionOracle`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07], Lemma 16.25
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Chapters 6--7, public draft
  r3.pdf, February 2007][Goldreich2007Draft], Proposition 6.22
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean Probability _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Canonical word-returning permanent oracles -/

private def decBoolTable : Decoder encBoolTable :=
  Decoder.list (Decoder.list Decoder.bool)

private def decIntTable : Decoder encIntTable :=
  Decoder.list (Decoder.list Decoder.intBin)

/-- Canonical word-returning oracle for `ZeroOnePermanent`: canonical `encBoolTable` inputs
receive `encNat (ZeroOnePermanent B)`, and non-canonical words receive `[]`. -/
def zeroOnePermanentOracle (w : List Bool) : List Bool :=
  canonicalFunctionOracle decBoolTable ZeroOnePermanent encNat w

/-- On every canonical Boolean table, `zeroOnePermanentOracle` returns
`encNat (ZeroOnePermanent B)`. -/
@[simp] theorem zeroOnePermanentOracle_encBoolTable (B : List (List Bool)) :
    zeroOnePermanentOracle (encBoolTable B) = encNat (ZeroOnePermanent B) :=
  canonicalFunctionOracle_enc decBoolTable ZeroOnePermanent encNat B

/-- On malformed bit strings outside the range of `encBoolTable`, `zeroOnePermanentOracle` returns
`[]`. -/
theorem zeroOnePermanentOracle_nonCanonical {w : List Bool} (hw : ∀ B, encBoolTable B ≠ w) :
    zeroOnePermanentOracle w = [] :=
  canonicalFunctionOracle_nonCanonical decBoolTable ZeroOnePermanent encNat hw

/-- Canonical word-returning oracle for `IntPermanent`: canonical `encIntTable` inputs receive
`encIntBin (IntPermanent A)`, and non-canonical words receive `[]`. -/
def intPermanentOracle (w : List Bool) : List Bool :=
  canonicalFunctionOracle decIntTable IntPermanent encIntBin w

/-- On every canonical integer table, `intPermanentOracle` returns `encIntBin (IntPermanent A)`. -/
@[simp] theorem intPermanentOracle_encIntTable (A : List (List ℤ)) :
    intPermanentOracle (encIntTable A) = encIntBin (IntPermanent A) :=
  canonicalFunctionOracle_enc decIntTable IntPermanent encIntBin A

/-- On malformed bit strings outside the range of `encIntTable`, `intPermanentOracle` returns `[]`.
-/
theorem intPermanentOracle_nonCanonical {w : List Bool} (hw : ∀ A, encIntTable A ≠ w) :
    intPermanentOracle w = [] :=
  canonicalFunctionOracle_nonCanonical decIntTable IntPermanent encIntBin hw

/-- `IntPermanent` is polynomial-time computable relative to
`bitGraph encBoolTable ZeroOnePermanent` by Goldreich's Proposition 6.22
(`metricReducible_intPermanent_zeroOnePermanent`). -/
theorem intPermanent_computableInPolyTimeWithOracle :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) IntPermanent
      encIntTable encIntBin := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow ZeroOnePermanent.mem_SharpP
  exact metricReducible_intPermanent_zeroOnePermanent.computableInPolyTimeWithOracle
    (p := p + 1) fun B => (hp B).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by simp))

/-- Any word oracle agreeing with `IntPermanent` on canonical `encIntTable` inputs and with a
polynomial-time fallback on non-canonical words computes in polynomial time relative to
`bitGraph encBoolTable ZeroOnePermanent`. -/
theorem computableInPolyTimeWithOracle_of_intPermanent_fallback {V fallback : List Bool → List Bool}
    (hfallback : ComputableInPolyTime fallback encBits encBits)
    (hcanon : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    (hother : ∀ w, (∀ A, encIntTable A ≠ w) → V w = fallback w) :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) V encBits encBits :=
  intPermanent_computableInPolyTimeWithOracle.of_agreeOnCanonical decIntTable
    hfallback hcanon hother

/-- `intPermanentOracle` is polynomial-time computable relative to
`bitGraph encBoolTable ZeroOnePermanent`. -/
theorem computableInPolyTimeWithOracle_intPermanentOracle :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) intPermanentOracle
      encBits encBits :=
  intPermanent_computableInPolyTimeWithOracle.canonicalFunctionOracle decIntTable

/-- `zeroOnePermanentOracle` is polynomial-time computable relative to
`bitGraph encBoolTable ZeroOnePermanent`. -/
theorem computableInPolyTimeWithOracle_zeroOnePermanentOracle :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) zeroOnePermanentOracle
      encBits encBits :=
  (zeroOnePermanent_computableInPolyTimeWithOracle
    ZeroOnePermanent.mem_SharpP).canonicalFunctionOracle decBoolTable

/-! ### Simulating the 0/1 permanent bit graph via word-returning function oracles -/

private def boolTableToIntTable (B : List (List Bool)) : List (List ℤ) :=
  B.map fun row => row.map fun b => if b then (1 : ℤ) else 0

private theorem intPermanent_boolTableToIntTable (B : List (List Bool)) :
    IntPermanent (boolTableToIntTable B) = (ZeroOnePermanent B : ℤ) := by
  have hlen : (boolTableToIntTable B).length = B.length := List.length_map _
  have hsub : tableMatrix (boolTableToIntTable B) =
      ((boolTableMatrix B).map (Nat.cast : ℕ → ℤ)).submatrix
        (finCongr hlen) (finCongr hlen) := by
    ext i j
    simp only [tableMatrix_apply, Matrix.submatrix_apply, Matrix.map_apply, boolTableMatrix_apply,
      finCongr_apply]
    have hi : i.val < B.length := hlen ▸ i.isLt
    change (boolTableToIntTable B)[i.val].getD j.val 0 = ((B[i.val].getD j.val false).toNat : ℤ)
    simp only [boolTableToIntTable, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases B[i.val][j.val]? with
    | none => simp
    | some b => cases b <;> simp
  rw [IntPermanent, hsub, Cslib.ForMathlib.Matrix.permanent_submatrix_equiv, ZeroOnePermanent,
    ← Nat.coe_castRingHom, (Nat.castRingHom ℤ).map_permanent]

private theorem computableInPolyTime_boolTableToIntTable :
    ComputableInPolyTime boolTableToIntTable encBoolTable encIntTable := by
  unfold boolTableToIntTable
  fun_prop

private theorem bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_sim
    (V : List Bool → List Bool)
    (req : List (List Bool) → List Bool) (limit : List (List Bool) → ℕ)
    (decodeNat : List Bool → ℕ)
    (hreq : ComputableInPolyTime req encBoolTable encBits)
    (hlimit : ComputableInPolyTime limit encBoolTable encUnary)
    (hdec : ComputableInPolyTime decodeNat encBits encNat)
    (hspec : ∀ B : List (List Bool),
      decodeNat ((V (req B)).take (limit B)) = ZeroOnePermanent B) :
    bitGraph encBoolTable ZeroOnePermanent ∈ PWithFunctionOracle V encBits := by
  classical
  let decPerm : Decoder (encProd encBoolTable encNat) := Decoder.pair decBoolTable Decoder.nat
  let cond : List Bool → Bool := fun w =>
    decide (encProd encBoolTable encNat (decPerm.decode w) = w)
  let prog : List Bool → WordQueryComp Unit Bool := fun w =>
    if cond w then
      (fun reply => (decodeNat reply).testBit (decPerm.decode w).2) <$>
        (List.take (limit (decPerm.decode w).1) <$>
          OracleComp.query ((), req (decPerm.decode w).1))
    else
      pure false
  have hdecPerm : ComputableInPolyTime decPerm.decode encBits (encProd encBoolTable encNat) :=
    decPerm.computableInPolyTime
  have hdecEnc : ComputableInPolyTime (fun w => encProd encBoolTable encNat (decPerm.decode w))
      encBits encBits :=
    (ComputableInPolyTime.of_eq (f := encProd encBoolTable encNat) fun _ => rfl).comp hdecPerm
  have htestBit : ComputableInPolyTime
      (fun p : List Bool × List Bool => (decodeNat p.2).testBit (decPerm.decode p.1).2)
      (encProd encBits encBits) encBool :=
    binary_testBit_binary (by polytime) (by polytime)
  have hppt : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (prog w)) := by
    have hr : IsOraclePPTOn encBits encBool
        (fun w =>
          if cond w then
            (fun reply => (decodeNat reply).testBit (decPerm.decode w).2) <$>
              (List.take (limit (decPerm.decode w).1) <$>
                ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                  ((), req (decPerm.decode w).1))
          else pure false) := by
      dsimp only [cond]
      realize_ppt
    refine hr.congr fun w _ _ _ => ?_
    by_cases hc : cond w = true
    · simp only [prog, hc, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query]
    · have hcf : cond w = false := Bool.eq_false_iff.mpr hc
      simp only [prog, hcf, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
  refine ⟨prog, hppt, fun w => ?_⟩
  by_cases hw : encProd encBoolTable encNat (decPerm.decode w) = w
  · have hcond_t : cond w = true := decide_eq_true hw
    simp only [prog, hcond_t, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query]
    have hmem : w ∈ bitGraph encBoolTable ZeroOnePermanent ↔
        (ZeroOnePermanent (decPerm.decode w).1).testBit (decPerm.decode w).2 = true := by
      conv_lhs => rw [← hw]
      exact (encProd encBoolTable encNat).injective.mem_set_image
    change w ∈ bitGraph encBoolTable ZeroOnePermanent ↔
      (decodeNat ((V (req (decPerm.decode w).1)).take (limit (decPerm.decode w).1))).testBit
        (decPerm.decode w).2 = true
    rw [hmem, hspec (decPerm.decode w).1]
  · have hcond_f : cond w = false := decide_eq_false hw
    simp only [prog, hcond_f, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
    change w ∈ bitGraph encBoolTable ZeroOnePermanent ↔ (false = true)
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨x, _, rfl⟩
    exact hw (congrArg (encProd encBoolTable encNat) (decPerm.decode_enc x))

/-- Any word-returning oracle answering `IntPermanent` on canonical `encIntTable` inputs decides
`bitGraph encBoolTable ZeroOnePermanent` in polynomial time with one query (regardless of its
replies on malformed strings). -/
theorem bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A)) :
    bitGraph encBoolTable ZeroOnePermanent ∈ PWithFunctionOracle V encBits := by
  have hreq : ComputableInPolyTime (fun B => encIntTable (boolTableToIntTable B))
      encBoolTable encBits :=
    (ComputableInPolyTime.of_eq (f := encIntTable) fun _ => rfl).comp
      computableInPolyTime_boolTableToIntTable
  have hlimit : ComputableInPolyTime (fun B : List (List Bool) => B.length * B.length + 2)
      encBoolTable encUnary := by
    polytime
  have hdec : ComputableInPolyTime (fun r => (Decoder.intBin.decode r).natAbs) encBits encNat :=
    intBin_natAbs.comp Decoder.intBin.computableInPolyTime
  refine bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_sim V
    (fun B => encIntTable (boolTableToIntTable B)) (fun B => B.length * B.length + 2)
    (fun r => (Decoder.intBin.decode r).natAbs) hreq hlimit hdec fun B => ?_
  rw [hV (boolTableToIntTable B), intPermanent_boolTableToIntTable]
  have hlen : (encIntBin (ZeroOnePermanent B : ℤ)).length ≤ B.length * B.length + 2 := by
    rw [length_encIntBin, Int.natAbs_natCast]
    have hlt := zeroOnePermanent_lt_two_pow B
    have hsize : (ZeroOnePermanent B).size ≤ B.length * B.length + 1 := Nat.size_le.mpr hlt
    omega
  rw [List.take_of_length_le hlen, Decoder.intBin.decode_enc, Int.natAbs_natCast]

/-- Any word-returning oracle answering `ZeroOnePermanent` on canonical `encBoolTable` inputs
decides `bitGraph encBoolTable ZeroOnePermanent` in polynomial time with one query. -/
theorem bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_zeroOnePermanent
    {V : List Bool → List Bool} (hV : ∀ B, V (encBoolTable B) = encNat (ZeroOnePermanent B)) :
    bitGraph encBoolTable ZeroOnePermanent ∈ PWithFunctionOracle V encBits := by
  have hreq : ComputableInPolyTime (fun B => encBoolTable B) encBoolTable encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlimit : ComputableInPolyTime (fun B : List (List Bool) => B.length * B.length + 1)
      encBoolTable encUnary := by
    polytime
  refine bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_sim V encBoolTable
    (fun B => B.length * B.length + 1) Decoder.nat.decode hreq hlimit
    Decoder.nat.computableInPolyTime fun B => ?_
  rw [hV B]
  have hlen : (encNat (ZeroOnePermanent B)).length ≤ B.length * B.length + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (zeroOnePermanent_lt_two_pow B)
  rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]

/-! ### Exact oracle-class equivalences and `PH` containment -/

/-- For any word oracle answering `IntPermanent` on canonical `encIntTable` inputs,
`P^{bitGraph ZeroOnePermanent} ⊆ P^V`. -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset_PWithFunctionOracle_intPermanent
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ PWithFunctionOracle V enc :=
  PWithOracle_subset_PWithFunctionOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent hV) enc

/-- For any word oracle answering `IntPermanent` on canonical `encIntTable` inputs,
`NP^{bitGraph ZeroOnePermanent} ⊆ NP^V`. -/
theorem NPWithOracle_bitGraph_zeroOnePermanent_subset_NPWithFunctionOracle_intPermanent
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    {α : Type} (enc : α ↪ List Bool) :
    NPWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NPWithFunctionOracle V enc :=
  NPWithOracle_subset_NPWithFunctionOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent hV) enc

/-- **Toda + Valiant for word-returning integer permanent oracles**: `PH ⊆ P^V` for every word
oracle `V` answering `IntPermanent` on canonical `encIntTable` inputs. -/
theorem PH_subset_PWithFunctionOracle_intPermanent
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    {α : Type} (enc : α ↪ List Bool) :
    PH enc ⊆ PWithFunctionOracle V enc :=
  PH_subset_PWithOracle_bitGraph_zeroOnePermanent.trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset_PWithFunctionOracle_intPermanent hV enc)

/-- `P` with word-returning `intPermanentOracle` equals
`P^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem PWithFunctionOracle_intPermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc =
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  PWithFunctionOracle_eq_PWithOracle computableInPolyTimeWithOracle_intPermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent
      intPermanentOracle_encIntTable) enc

/-- `NP` with word-returning `intPermanentOracle` equals
`NP^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem NPWithFunctionOracle_intPermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle intPermanentOracle enc =
      NPWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  NPWithFunctionOracle_eq_NPWithOracle computableInPolyTimeWithOracle_intPermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent
      intPermanentOracle_encIntTable) enc

/-- `P` with word-returning `zeroOnePermanentOracle` equals
`P^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem PWithFunctionOracle_zeroOnePermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle zeroOnePermanentOracle enc =
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  PWithFunctionOracle_eq_PWithOracle computableInPolyTimeWithOracle_zeroOnePermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_zeroOnePermanent
      zeroOnePermanentOracle_encBoolTable) enc

/-- `NP` with word-returning `zeroOnePermanentOracle` equals
`NP^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem NPWithFunctionOracle_zeroOnePermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle zeroOnePermanentOracle enc =
      NPWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  NPWithFunctionOracle_eq_NPWithOracle computableInPolyTimeWithOracle_zeroOnePermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_zeroOnePermanent
      zeroOnePermanentOracle_encBoolTable) enc

/-! ### Permanent verification and lowness for `P^intPermanentOracle` and `NP^intPermanentOracle` -/

/-- Under `IntPIT ∈ NP` and polynomial bit-size division-free integer permanent circuits,
`PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm enc)

/-- Under `IntPIT ∈ NP` and polynomial bit-size division-free integer permanent circuits,
`NPWithFunctionOracle intPermanentOracle enc = NP enc`. -/
theorem NPWithFunctionOracle_intPermanentOracle_eq_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle intPermanentOracle enc = NP enc := by
  rw [NPWithFunctionOracle_intPermanentOracle_eq enc]
  exact NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP
    (bitGraph_zeroOnePermanent_mem_NP hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP hPIT hperm) enc

/-- Under `IntPIT ∈ NP` and polynomial encoded-bit-size rational circuits with division,
`PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NP_inter_coNP_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NP enc ∩ coNP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv hPIT hperm enc)

/-- Under `IntPIT ∈ NP` and polynomial encoded-bit-size rational circuits with division,
`NPWithFunctionOracle intPermanentOracle enc = NP enc`. -/
theorem NPWithFunctionOracle_intPermanentOracle_eq_NP_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle intPermanentOracle enc = NP enc := by
  rw [NPWithFunctionOracle_intPermanentOracle_eq enc]
  exact NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP
    (bitGraph_zeroOnePermanent_mem_NP_of_ratDiv hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv hPIT hperm) enc

/-- Under `IntPIT ∈ NSUBEXP` and polynomial bit-size division-free integer permanent circuits,
`PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_subset_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm))

/-- Under `IntPIT ∈ NP` and subexponential bit-size division-free integer permanent circuits,
`PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP_subexpInt
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_subset_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm))

/-- Under `IntPIT ∈ NSUBEXP` and polynomial encoded-bit-size rational circuits with division,
`PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP_ratDiv
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_subset_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm))

/-- Under `IntPIT ∈ NP` and subexponential encoded-bit-size rational circuits with division,
`PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc`. -/
theorem PWithFunctionOracle_intPermanentOracle_subset_NSUBEXP_subexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc ⊆ NSUBEXP enc :=
  (PWithFunctionOracle_intPermanentOracle_eq enc).subset.trans
    (PWithOracle_subset_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm))

/-! ### Kabanets–Impagliazzo `NEXP ⊄ P/poly` collapse through word-returning `P^IntPermanent` -/

private theorem NEXP_subset_PWithFunctionOracle_intPermanent_of_PPoly
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    NEXP encBits ⊆ PWithFunctionOracle V encBits := by
  rw [NEXP_eq_MA_of_NEXP_subset_PPoly hN encBits]
  exact (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2)).trans
    (PH_subset_PWithFunctionOracle_intPermanent hV encBits)

/-- **Collapse step via word-returning integer permanent oracle (`NP` case)**: if a word oracle
`V` answers `IntPermanent` on canonical `encIntTable` inputs and `P^V ⊆ NP` on bit strings, then
`NEXP ⊄ P/poly`. -/
theorem exists_NEXP_notMem_PPoly_of_PWithFunctionOracle_intPerm_NP
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    (hsub : PWithFunctionOracle V encBits ⊆ NP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  exact not_NEXP_subset_NP
    ((NEXP_subset_PWithFunctionOracle_intPermanent_of_PPoly hV h).trans hsub)

/-- **Collapse step via word-returning integer permanent oracle (`NSUBEXP` case, Arora–Barak
Lemma 16.25 route)**: if a word oracle `V` answers `IntPermanent` on canonical `encIntTable`
inputs and `P^V ⊆ NSUBEXP` on bit strings, then `NEXP ⊄ P/poly`. -/
theorem exists_NEXP_notMem_PPoly_of_PWithFunctionOracle_intPerm_NSUBEXP
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    (hsub : PWithFunctionOracle V encBits ⊆ NSUBEXP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  exact not_NEXP_subset_NSUBEXP
    ((NEXP_subset_PWithFunctionOracle_intPermanent_of_PPoly hV h).trans hsub)

end Cslib.Circuits.Arithmetic
