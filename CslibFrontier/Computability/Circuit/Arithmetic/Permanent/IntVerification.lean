/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.BitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.ModPIT
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Complexity.Reduction.EncTuring
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.Verification
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness
import CslibFrontier.Computability.Complexity.Problems.Permanent.FunctionOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit

/-!
# Verifying the integer-matrix permanent with guessed arithmetic circuits

This module extends the restricted-model, division-allowed, and unrestricted-circuit
Kabanets–Impagliazzo verifications of
`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification`,
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.Verification`, and
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted` from 0/1 matrices
(`Cslib.Complexity.ZeroOnePermanent`) to general integer matrices
(`Cslib.Complexity.IntPermanent`) under `Cslib.Complexity.encIntTable` and the length-delimited
signed bit-graph oracle
`Cslib.Complexity.bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))`
[Arora and Barak, Lemma 16.25][AroraBarak07].

Rather than duplicating modular recovery, affine-line reconstruction, or large-prime modular
evaluation, the bridge first proves unconditionally that the delimited integer-permanent bit graph
lies in `PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits`: Goldreich's
Proposition 6.22 metric reduction `Cslib.Complexity.metricReducible_intPermanent_zeroOnePermanent`
together with `ZeroOnePermanent.mem_SharpP`, `SharpP.exists_le_two_pow`, and
`MetricReducible.computableInPolyTimeWithOracle` puts `IntPermanent` in polynomial time relative
to `bitGraph encBoolTable ZeroOnePermanent`, and postcomposing `delimCode encIntBin` with total
decoding and `binary_testBit_binary` places its bit graph in the same oracle class. Composing
with `Permanent.Verification`, `Division.Verification`, and `Unrestricted` via
`PWithOracle_subset_of_mem_PWithOracle`, `compl_mem_PWithOracle`, and `PWithOracle_subset_NSUBEXP`
yields polynomial and subexponential verification theorems across all three circuit models.

## Restricted-model scope

Relative to [Arora and Barak, Lemma 16.25][AroraBarak07] (#16470, #891):
* Division-free bit-size bounds (`HasPolyBitSizeIntCircuits` / `HasSubexpBitSizeIntCircuits`
  under `IntPIT`) and bounded-bit circuits with division (`HasPolyBitSizeRatDivCircuits` /
  `HasSubexpBitSizeRatDivCircuits` under `IntPIT`) verify `IntPermanent` under single-output
  integer PIT (`encIntArithCircuit 1`), while unrestricted constant-free integer circuits
  (`permFamily ℤ ∈ VP ℤ` and `HasSubexpSizeCircuits`) verify `IntPermanent` under large-prime
  modular PIT (`ModPIT ∈ NP encModPIT` / `NSUBEXP encModPIT`).
* The oracle interface here is bit-graph access to `delimCode encIntBin ∘ IntPermanent`
  (`bitGraph` and `EncTuringReducible`); the word-returning `PWithFunctionOracle` counterpart
  lives in `CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.FunctionOracle`.
* `IntPIT ∈ NP` and `ModPIT ∈ NP` weaken `ZEROP ∈ P`, while `NP ∩ coNP` strengthens `NP`.

## Main results

* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NP` and
  `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_coNP`: under `IntPIT ∈ NP` and polynomial
  bit-size division-free integer circuits for `permFamily ℤ`, the delimited integer-permanent
  bit graph lies in `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_intPermanent_subset` and
  `Cslib.Circuits.Arithmetic.mem_NP_inter_coNP_of_encTuringReducible_intPermanent`: `P` with the
  delimited integer-permanent bit-graph oracle (and every language `EncTuringReducible` to
  `IntPermanent`) lies in `NP ∩ coNP` under the same hypotheses.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`, and
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`:
  subexponential verification regimes for division-free bit-size integer circuits.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NP_of_ratDiv`,
  `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_coNP_of_ratDiv`,
  `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_intPermanent_subset_of_ratDiv`, and
  `Cslib.Circuits.Arithmetic.mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_ratDiv`:
  same `NP ∩ coNP` and `EncTuringReducible` conclusions under `IntPIT ∈ NP` and
  `HasPolyBitSizeRatDivCircuits` for `permFamily ℚ`.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`,
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`,
  `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpRatDiv`, and
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpRatDiv`:
  subexponential verification regimes for bounded-bit division circuits.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NP_of_ModPIT`,
  `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_coNP_of_ModPIT`,
  `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_intPermanent_subset_of_ModPIT`, and
  `Cslib.Circuits.Arithmetic.mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_ModPIT`:
  same `NP ∩ coNP` and `EncTuringReducible` conclusions under `ModPIT ∈ NP encModPIT` and
  unrestricted `permFamily ℤ ∈ VP ℤ`.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`,
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`,
  `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`, and
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`:
  subexponential verification regimes for unrestricted integer arithmetic circuits under `ModPIT`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM Cslib.Complexity

/-- Unconditionally reduce the delimited integer-matrix permanent bit graph to the 0/1-permanent
bit graph via `metricReducible_intPermanent_zeroOnePermanent`. -/
private theorem bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
  let D' : Decoder (encProd encIntTable encNat) :=
    (Decoder.list (Decoder.list Decoder.intBin)).pair Decoder.nat
  have hdec : ComputableInPolyTime D'.decode encBits (encProd encIntTable encNat) :=
    D'.computableInPolyTime
  have hdelim :
      ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent)
        (fun w => delimCode encIntBin (IntPermanent (D'.decode w).1)) encBits encNat :=
    (intPermanent_computableInPolyTimeWithOracle_zeroOnePermanent.map
      (computableInPolyTime_delimCode encIntBin)).preprocess
      ((ComputableInPolyTime.fst encIntTable encNat).comp hdec)
  let check : List Bool → ℕ → Bool := fun w d =>
    decide (encProd encIntTable encNat (D'.decode w) = w) && d.testBit (D'.decode w).2
  have hdec1 :
      ComputableInPolyTime (fun q : List Bool × ℕ => D'.decode q.1)
        (encProd encBits encNat) (encProd encIntTable encNat) :=
    hdec.comp (ComputableInPolyTime.fst encBits encNat)
  have hcheck :
      ComputableInPolyTime (fun q : List Bool × ℕ => check q.1 q.2)
        (encProd encBits encNat) encBool :=
    (hdec1.encoding_comp.decide_eq' (ComputableInPolyTime.fst encBits encNat)).bool_and'
      (ComputableInPolyTime.binary_testBit_binary
        (ComputableInPolyTime.snd encBits encNat)
        ((ComputableInPolyTime.snd encIntTable encNat).comp hdec1))
  refine ⟨fun w => check w (delimCode encIntBin (IntPermanent (D'.decode w).1)),
    hdelim.map_with hcheck, fun w => ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [D'.decode_enc]
    exact ⟨rfl, hx⟩
  · rintro ⟨hw, hbit⟩
    exact ⟨D'.decode w, hbit, hw⟩

private theorem PWithOracle_bitGraph_intPermanent_subset_of_zeroOne
    (hsub : ∀ {α : Type} (enc : α ↪ List Bool),
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc)
    {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc :=
  (PWithOracle_subset_of_mem_PWithOracle
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent enc).trans (hsub enc)

private theorem mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_subset
    {α : Type} {enc : α ↪ List Bool} {L : Set α} [DecidablePred (· ∈ L)]
    (hsub : PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc)
    (hL : EncTuringReducible enc encIntTable encBool encIntBin
      (fun a => decide (a ∈ L)) IntPermanent) :
    L ∈ NP enc ∩ coNP enc := by
  obtain ⟨f, hf, hfeq⟩ :=
    hL.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encIntTable _)
  refine hsub ⟨f, hf, fun a => ?_⟩
  rw [congrFun hfeq a, decide_eq_true_eq]

private theorem bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (hpos : bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits)
    (hneg : (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP hpos hneg bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent

private theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (hpos : bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits)
    (hneg : (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP hpos hneg
    (compl_mem_PWithOracle bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent)

/-- **Integer-matrix permanent verification, `NP` side.** If `IntPIT ∈ NP` and the generic
permanent has division-free integer circuits of polynomial bit size, then the length-delimited
signed bit graph of `IntPermanent` lies in `NP`. -/
theorem bitGraph_intPermanent_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).1

/-- **Integer-matrix permanent verification, `coNP` side.** Under the same hypotheses, the
length-delimited signed bit graph of `IntPermanent` lies in `coNP`. -/
theorem bitGraph_intPermanent_mem_coNP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ coNP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).2

/-- **Oracle collapse for the integer-matrix permanent (restricted-model polynomial regime).**
Under `IntPIT ∈ NP` and polynomial bit-size division-free integer circuits for `permFamily ℤ`,
every language in `P` with access to the length-delimited bit graph of `IntPermanent` lies in
`NP ∩ coNP` [Arora and Barak, Lemma 16.25][AroraBarak07] (division-free circuits with constant
bit-size bounds, `IntPIT ∈ NP` weakening `ZEROP ∈ P`, `NP ∩ coNP` strengthening `NP`, and
delimited bit-graph oracle access rather than a word-returning `PWithFunctionOracle`). -/
theorem PWithOracle_bitGraph_intPermanent_subset (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc :=
  PWithOracle_bitGraph_intPermanent_subset_of_zeroOne
    (fun enc => PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm enc) enc

/-- **Functional Turing reduction to `IntPermanent`.** Any language with a polynomial-time
functional Turing reduction (`EncTuringReducible`) to `IntPermanent` lies in `NP ∩ coNP` under
`IntPIT ∈ NP` and polynomial bit-size division-free integer circuits for the permanent. -/
theorem mem_NP_inter_coNP_of_encTuringReducible_intPermanent
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits)
    {α : Type} {enc : α ↪ List Bool} {L : Set α} [DecidablePred (· ∈ L)]
    (hL : EncTuringReducible enc encIntTable encBool encIntBin
      (fun a => decide (a ∈ L)) IntPermanent) :
    L ∈ NP enc ∩ coNP enc :=
  mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_subset
    (PWithOracle_bitGraph_intPermanent_subset hPIT hperm enc) hL

/-- **Integer-matrix permanent verification, subexponential `IntPIT` regime (positive side).** -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent

/-- **Integer-matrix permanent verification, subexponential `IntPIT` regime (complement side).** -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_mem_PWithOracle bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent)

/-- **Integer-matrix permanent verification, subexponential-circuit regime (positive side).** -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent

/-- **Integer-matrix permanent verification, subexponential-circuit regime (complement side).** -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_mem_PWithOracle bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent)

/-! ### Bounded-bit rational-division circuits (`IntPIT` + `HasPolyBitSizeRatDivCircuits`) -/

/-- Under `IntPIT ∈ NP` and polynomial bit-size circuits with division for `permFamily ℚ`, the
delimited integer-matrix permanent bit graph lies in `NP`. -/
theorem bitGraph_intPermanent_mem_NP_of_ratDiv (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).1

/-- Under `IntPIT ∈ NP` and polynomial bit-size circuits with division for `permFamily ℚ`, the
delimited integer-matrix permanent bit graph lies in `coNP`. -/
theorem bitGraph_intPermanent_mem_coNP_of_ratDiv (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ coNP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).2

/-- Under `IntPIT ∈ NP` and polynomial bit-size circuits with division for `permFamily ℚ`, `P`
with the delimited integer-matrix permanent bit-graph oracle lies in `NP ∩ coNP`. -/
theorem PWithOracle_bitGraph_intPermanent_subset_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc :=
  PWithOracle_bitGraph_intPermanent_subset_of_zeroOne
    (fun enc => PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv hPIT hperm enc) enc

/-- Under `IntPIT ∈ NP` and polynomial bit-size circuits with division for `permFamily ℚ`, every
language with an `EncTuringReducible` reduction to `IntPermanent` lies in `NP ∩ coNP`. -/
theorem mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits)
    {α : Type} {enc : α ↪ List Bool} {L : Set α} [DecidablePred (· ∈ L)]
    (hL : EncTuringReducible enc encIntTable encBool encIntBin
      (fun a => decide (a ∈ L)) IntPermanent) :
    L ∈ NP enc ∩ coNP enc :=
  mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_subset
    (PWithOracle_bitGraph_intPermanent_subset_of_ratDiv hPIT hperm enc) hL

/-- Under `IntPIT ∈ NSUBEXP` and polynomial bit-size circuits with division for `permFamily ℚ`,
the delimited integer-matrix permanent bit graph lies in `NSUBEXP`. -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)

/-- Complement counterpart of `bitGraph_intPermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`. -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)

/-- Under `IntPIT ∈ NP` and subexponential bit-size circuits with division for `permFamily ℚ`,
the delimited integer-matrix permanent bit graph lies in `NSUBEXP`. -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)

/-- Complement counterpart of `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpRatDiv`. -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)

/-! ### Unrestricted integer arithmetic circuits (`ModPIT` + `VP ℤ` / `HasSubexpSizeCircuits`) -/

/-- Under `ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the delimited integer-matrix
permanent bit graph lies in `NP`. -/
theorem bitGraph_intPermanent_mem_NP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).1

/-- Under `ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the delimited integer-matrix
permanent bit graph lies in `coNP`. -/
theorem bitGraph_intPermanent_mem_coNP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ coNP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).2

/-- Under `ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, `P` with the delimited
integer-matrix permanent bit-graph oracle lies in `NP ∩ coNP`. -/
theorem PWithOracle_bitGraph_intPermanent_subset_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc :=
  PWithOracle_bitGraph_intPermanent_subset_of_zeroOne
    (fun enc => PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT hPIT hperm enc) enc

/-- Under `ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, every language with an
`EncTuringReducible` reduction to `IntPermanent` lies in `NP ∩ coNP`. -/
theorem mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_ModPIT
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ)
    {α : Type} {enc : α ↪ List Bool} {L : Set α} [DecidablePred (· ∈ L)]
    (hL : EncTuringReducible enc encIntTable encBool encIntBin
      (fun a => decide (a ∈ L)) IntPermanent) :
    L ∈ NP enc ∩ coNP enc :=
  mem_NP_inter_coNP_of_encTuringReducible_intPermanent_of_subset
    (PWithOracle_bitGraph_intPermanent_subset_of_ModPIT hPIT hperm enc) hL

/-- Under `ModPIT ∈ NSUBEXP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the delimited integer-matrix
permanent bit graph lies in `NSUBEXP`. -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm)

/-- Complement counterpart of `bitGraph_intPermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`. -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm)

/-- Under `ModPIT ∈ NP encModPIT` and subexponential-size integer arithmetic circuits for
`permFamily ℤ`, the delimited integer-matrix permanent bit graph lies in `NSUBEXP`. -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm)

/-- Complement counterpart of `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`. -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_intPermanent_mem_NSUBEXP_of_zeroOne
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm)

/-! ### Concrete witnesses -/

-- Concrete delimited bit-graph witness checks for signed integer matrices and model-level
-- instantiations of the `RatDiv` and `ModPIT`/`VP ℤ` verification bridges.
private example : IntPermanent [[-1, 2], [3, 4]] = 2 := by decide

private example : IntPermanent [[1, -2], [3, 4]] = -2 := by decide

private example :
    delimCode encIntBin (IntPermanent [[-1, 2], [3, 4]]) ≠
      delimCode encIntBin (IntPermanent [[1, -2], [3, 4]]) :=
  fun h => by have := delimCode_injective encIntBin h; contradiction

private example (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈
      NP encBits ∩ coNP encBits ∩ NSUBEXP encBits :=
  ⟨⟨bitGraph_intPermanent_mem_NP_of_ratDiv hPIT hperm,
      bitGraph_intPermanent_mem_coNP_of_ratDiv hPIT hperm⟩,
    bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm.subexp⟩

private example (hPIT : ModPIT ∈ NP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈
      NP encBits ∩ coNP encBits ∩ NSUBEXP encBits :=
  ⟨⟨bitGraph_intPermanent_mem_NP_of_ModPIT hPIT hperm,
      bitGraph_intPermanent_mem_coNP_of_ModPIT hPIT hperm⟩,
    bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT
      (VP.hasSubexpSizeCircuits hperm)⟩

end Cslib.Circuits.Arithmetic
