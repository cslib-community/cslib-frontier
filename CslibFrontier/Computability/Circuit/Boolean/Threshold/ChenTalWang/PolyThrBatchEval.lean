/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyThrBatchSpec
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate `MultiTapeTM` complexity step for batched `POLY_{𝔽₂} ∘ THR` column counting

This module provides an **intermediate algorithmic complexity step** toward `#16252`, proving the
deterministic native `MultiTapeTM` running-time and space bounds for `polyThrColumnCounts`
modeled after [ChenTalWang2026], Lemma 5.3 / Appendix A.4; it is an internal pipeline step feeding
`CAPPSymAlg.lean` and `CAPPSym.lean`, not a standalone registered cited endpoint. It compiles an
`n`-input `POLY_{𝔽₂} ∘ THR` circuit `(gs, P)` and live-coordinate list `I ⊆ [n]` into a single
`SymAndThrInstance` (`AND_2 ∘ THR`) in streaming `linearPolyBox` time, evaluates its all-column
count table with one call to `SymAnd.computableInO_symAndThrCountList`, and reduces modulo
`2 ^ (|I| + 1)`.

Crucially, the width parameter `polyThrBatchBaseW` depends only polynomially on `n`, `|I|`, the
encoded length of `gs`, `P.degree`, `log |P.terms|`, and the maximum encoded monomial length —
never linearly on `|P.terms|` — so that super-polynomial-size polynomials `P` of degree
`n^{1 - ε/6}` are handled in time strictly linear in `|P.terms|` and `polyThrBatchN`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.PolyThrBatchIn`, `.encPolyThrBatchIn`: input structure
  `(n, live, gates, poly)` and its binary-tape encoding (with unary `n`).
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrBatchBaseW`, `.polyThrBatchN`,
  `.polyThrColumnCountsTime`, `.ethrPowStepN`, `.ethrPowStepW`: width, streaming count, step, and
  combined time/space envelopes.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.length_encIntLTFCode_le_of_bits`: encoding-length bound for
  an integer LTF gate in terms of weight count and bit-width.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrToEthrList_box`: `linearPolyBox`
  certificate for the `polyThrToEthrList` stage.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_ethrPowStep`: `linearPolyBox` certificate for
  one `ethrPowStep` power-accumulation step.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrAmpEthrs_box`: `linearPolyBox`
  certificate for the `polyThrAmpEthrs` amplification stage.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrBatchInst_box`: `linearPolyBox`
  certificate for compiling `polyThrBatchInst`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrColumnCounts`: unconditional native
  `MultiTapeTM` `ComputableInOWithOutput` certificate for `polyThrColumnCounts`.
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrColumnCountsTime_le_of_regime`: simplification of
  `polyThrColumnCountsTime` in Williams's rectangular matrix-multiplication regime.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Lemma 5.3 & Appendix A.4][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Public input type, envelopes, and encoding-length bound -/

/-- Input parameters `(n, live, gates, poly)` for batched `POLY_{𝔽₂} ∘ THR` column counting. -/
structure PolyThrBatchIn where
  /-- Ambient Boolean input dimension `n`. -/
  n : ℕ
  /-- Live variable index list `I ⊆ [n]`. -/
  live : List ℕ
  /-- Bottom integer LTF gates `gs`. -/
  gates : List IntLTFCode
  /-- Top `𝔽₂`-polynomial `P` over the bottom LTF gates. -/
  poly : F2Poly
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `PolyThrBatchIn` (unary `n`, binary `live`, `gates`, `poly`). -/
enc_structure encPolyThrBatchIn : PolyThrBatchIn where
  n : encUnary, live : (encList encNat), gates : (encList encIntLTFCode), poly : encF2Poly

/-- Polynomial-scale width parameter for `PolyThrBatchIn` (depends only logarithmically on
`p.poly.terms.length`). -/
@[expose] def polyThrBatchBaseW (p : PolyThrBatchIn) : ℕ :=
  p.n + (encList encNat p.live).length + (encList encIntLTFCode p.gates).length +
    p.poly.degree + p.poly.terms.length.size +
    listMax (fun mon => (encList encNat mon).length) p.poly.terms + 2

/-- Streaming list-size envelope for building `polyThrBatchInst`. -/
@[expose] def polyThrBatchN (p : PolyThrBatchIn) : ℕ :=
  (2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2) *
    (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2)

/-- Combined time and space envelope for `polyThrColumnCounts`. -/
@[expose] def polyThrColumnCountsTime (c : ℕ) (p : PolyThrBatchIn) : ℕ :=
  linearPolyBox (encPolyThrBatchIn p).length
    (polyThrBatchN p + 2 ^ (compIndices p.n p.live).length)
    (polyThrBatchBaseW p) c +
    symAndThrEvalTime c (polyThrBatchInst p.n p.live p.gates p.poly)

/-- Encoding length of an `IntLTFCode` with at most `n` weights and bit-width at most `W`. -/
theorem length_encIntLTFCode_le_of_bits {n W : ℕ} {L : IntLTFCode}
    (hlen : L.weights.length ≤ n) (hW : ltfBits L ≤ W) :
    (encIntLTFCode L).length ≤ (4 * n + 1) * (W + 1) := by
  have hws : (encList encIntBin L.weights).length ≤ n * (2 * W + 1) :=
    (length_encList_le encIntBin L.weights fun w hw => by
      rw [length_encIntBin]
      exact ((le_listMax (f := fun z : ℤ => z.natAbs.size + 1) hw).trans
        (le_max_right _ _)).trans hW).trans (Nat.mul_le_mul_right _ hlen)
  have hth : (encIntBin L.threshold).length ≤ W :=
    (length_encIntBin L.threshold).le.trans ((le_max_left _ _).trans hW)
  rw [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd]
  dsimp only
  nlinarith

/-! ### 2. Internal structures, size bounds, and polynomial-time building blocks -/

private structure PolyThrStepElem where
  n : ℕ
  base : ℕ
  gates : List IntLTFCode
  remMon : List ℕ
  acc : IntLTFCode

private instance : Inhabited PolyThrStepElem := ⟨⟨0, 0, [], [], ⟨[], 0⟩⟩⟩

private enc_structure encPolyThrStepElem : PolyThrStepElem where
  n : encUnary, base : encNat, gates : (encList encIntLTFCode),
  remMon : (encList encNat), acc : encIntLTFCode

attribute [local fun_prop] encPolyThrStepElem_n_polyTime encPolyThrStepElem_base_polyTime
  encPolyThrStepElem_gates_polyTime encPolyThrStepElem_remMon_polyTime
  encPolyThrStepElem_acc_polyTime encPolyThrStepElem_mk_polyTime

private structure PolyThrLiveIn where
  n : ℕ
  live : List ℕ

private instance : Inhabited PolyThrLiveIn := ⟨⟨0, []⟩⟩

private enc_structure encPolyThrLiveIn : PolyThrLiveIn where
  n : encUnary, live : (encList encNat)

attribute [local fun_prop] encPolyThrLiveIn_n_polyTime encPolyThrLiveIn_live_polyTime
  encPolyThrLiveIn_mk_polyTime

private theorem polyThrBatchBaseW_bounds (p : PolyThrBatchIn) :
    let B := polyThrBatchBaseW p
    p.n ≤ B ∧ p.live.length ≤ B ∧ p.gates.length ≤ B ∧ listMax ltfBits p.gates ≤ B ∧
    polyThrBaseBits p.n p.gates ≤ 20 * B ∧
    polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 := by
  intro B
  have hB2 : 2 ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hn : p.n ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hI : p.live.length ≤ B :=
    (length_le_length_encList encNat p.live).trans (by dsimp only [B, polyThrBatchBaseW]; omega)
  have hgs : p.gates.length ≤ B :=
    (length_le_length_encList encIntLTFCode p.gates).trans
      (by dsimp only [B, polyThrBatchBaseW]; omega)
  have hwb : listMax ltfBits p.gates ≤ B :=
    listMax_le fun g hg =>
      (ltfBits_le_encIntLTFCode g).trans (by
        have h1 : (encIntLTFCode g).length ≤ (encList encIntLTFCode p.gates).length :=
          (List.le_sum_of_mem
            (List.mem_map_of_mem (f := fun z => (encIntLTFCode z).length) hg)).trans
            (sum_length_le_length_encList encIntLTFCode p.gates)
        dsimp only [B, polyThrBatchBaseW]
        omega)
  have hbase : polyThrBaseBits p.n p.gates ≤ 20 * B := by
    have hsz : (p.n + 4).size ≤ p.n + 4 := Nat.size_le_self _
    unfold polyThrBaseBits
    omega
  have hamp : polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 := by
    have hdeg : p.poly.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
    have hnsz : (p.n + 1).size ≤ p.n + 1 := Nat.size_le_self _
    have hmul : p.poly.degree * polyThrBaseBits p.n p.gates ≤ B * (20 * B) :=
      Nat.mul_le_mul hdeg hbase
    unfold polyThrAmpBaseBits
    nlinarith
  exact ⟨hn, hI, hgs, hwb, hbase, hamp⟩

private theorem polyThrEsMaxLen_le_polyThrBatchN (p : PolyThrBatchIn) :
    polyThrEsMaxLen p.n p.gates p.poly ≤ polyThrBatchN p := by
  have h1 : 1 ≤ (2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2) :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have h2 : polyThrEsMaxLen p.n p.gates p.poly ≤
      (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2) :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  unfold polyThrBatchN
  calc polyThrEsMaxLen p.n p.gates p.poly
      = 1 * polyThrEsMaxLen p.n p.gates p.poly := (Nat.one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul h1 h2

private theorem size_polyThrBatchN_le (p : PolyThrBatchIn) :
    (polyThrBatchN p).size ≤ 64 * (polyThrBatchBaseW p + 1) ^ 3 := by
  set B := polyThrBatchBaseW p
  obtain ⟨hn, hI, _, hwb, _, _⟩ := polyThrBatchBaseW_bounds p
  have hdeg : p.poly.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have htsz : p.poly.terms.length.size ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hdor_sz : (dorMaxLen p.n p.gates + 1).size ≤ 4 * B + 10 := by
    have h1 := Nat.size_add_le_max (dorMaxLen p.n p.gates) 1
    have h2 : (dorMaxLen p.n p.gates).size ≤
        max (2 : ℕ).size (listMax ltfBits p.gates * ((p.n + 1) * (p.n + 2))).size + 1 :=
      Nat.size_add_le_max _ _
    have hm1 := Nat.size_mul_le (listMax ltfBits p.gates) ((p.n + 1) * (p.n + 2))
    have hm2 := Nat.size_mul_le (p.n + 1) (p.n + 2)
    have hs1 : (listMax ltfBits p.gates).size ≤ B := (Nat.size_le_self _).trans hwb
    have hs2 : (p.n + 1).size ≤ B + 1 := (Nat.size_le_self _).trans (by omega)
    have hs3 : (p.n + 2).size ≤ B + 2 := (Nat.size_le_self _).trans (by omega)
    have h2s : (2 : ℕ).size = 2 := by decide
    have h1s : (1 : ℕ).size = 1 := by decide
    omega
  have hes_sz : (polyThrEsMaxLen p.n p.gates p.poly + 1).size ≤ 16 * (B + 1) ^ 2 := by
    have h1 := Nat.size_add_le_max (polyThrEsMaxLen p.n p.gates p.poly) 1
    have h2 := Nat.size_mul_le (p.poly.terms.length + 1)
      ((dorMaxLen p.n p.gates + 1) ^ p.poly.degree)
    have h3 := Nat.size_add_le_max p.poly.terms.length 1
    have h4 := Nat.size_pow_le (dorMaxLen p.n p.gates + 1) p.poly.degree
    have h1s : (1 : ℕ).size = 1 := by decide
    have hmul : p.poly.degree * (dorMaxLen p.n p.gates + 1).size ≤ B * (4 * B + 10) :=
      Nat.mul_le_mul hdeg hdor_sz
    have : (polyThrEsMaxLen p.n p.gates p.poly + 1).size ≤ B + B * (4 * B + 10) + 5 := by
      unfold polyThrEsMaxLen at h1 ⊢
      omega
    nlinarith
  have hm1 := Nat.size_mul_le ((2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2))
    ((polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2))
  have hm2 := Nat.size_mul_le (2 * p.live.length + 2) (2 ^ (2 * p.live.length + 2))
  have h2p : (2 ^ (2 * p.live.length + 2)).size ≤ 2 * B + 3 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlin : (2 * p.live.length + 2).size ≤ 2 * B + 2 := (Nat.size_le_self _).trans (by omega)
  have hpow := Nat.size_pow_le (polyThrEsMaxLen p.n p.gates p.poly + 1) (2 * p.live.length + 2)
  have hmul : (2 * p.live.length + 2) * (polyThrEsMaxLen p.n p.gates p.poly + 1).size ≤
      (2 * B + 2) * (16 * (B + 1) ^ 2) := Nat.mul_le_mul (by omega) hes_sz
  unfold polyThrBatchN
  nlinarith

private theorem polyThrBatchIn_proj_box (W : PolyThrBatchIn → ℕ) :
    let N := polyThrBatchN
    ComputableInOWithOutput PolyThrBatchIn.n encPolyThrBatchIn encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) ∧
    ComputableInOWithOutput PolyThrBatchIn.live encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) ∧
    ComputableInOWithOutput PolyThrBatchIn.gates encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) ∧
    ComputableInOWithOutput (fun p : PolyThrBatchIn => p.poly.terms) encPolyThrBatchIn
      (encList (encList encNat))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) := by
  have htuple : ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (p.n, p.live, p.gates, p.poly))
      encPolyThrBatchIn encPolyThrBatchInFields
      (fun p => (encPolyThrBatchIn p).length) (fun p => (encPolyThrBatchIn p).length) :=
    ComputableInOWithOutput.of_eq fun p => (encPolyThrBatchIn_apply p).symm
  exact ⟨htuple.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    (htuple.snd'.snd'.snd'.of_enc_eq fun p => by rw [encF2Poly_apply, encF2PolyFields]).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base⟩

@[local fun_prop]
private theorem computableInPolyTime_trivialEthr :
    ComputableInPolyTime trivialEthr encUnary encIntLTFCode :=
  encIntLTFCode_mk_polyTime
    (ComputableInPolyTime.replicate id' (const (encOut := encIntBin) (0 : ℤ)))
    (const (0 : ℤ))

@[local fun_prop]
private theorem computableInPolyTime_combineEthrPair :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (IntLTFCode × IntLTFCode) => combineEthrPair q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode))
      encIntLTFCode := by
  let Q := (ℕ × ℕ) × (IntLTFCode × IntLTFCode)
  let encQ := encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode)
  have hB : ComputableInPolyTime (fun q : Q => (q.1.2 : ℤ)) encQ encIntBin :=
    intBin_natCast.comp (by polytime : ComputableInPolyTime (fun q : Q => q.1.2) encQ encNat)
  have hRng : ComputableInPolyTime (fun q : Q => List.range q.1.1) encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp (by polytime)
  have hStep : ComputableInPolyTime
      (fun p : Q × ℕ => (p.1.1.2 : ℤ) * p.1.2.1.weights.getD p.2 0 + p.1.2.2.weights.getD p.2 0)
      (encProd encQ encUnary) encIntBin :=
    intBin_add'
      (intBin_mul' (hB.comp (fst _ _)) (listGetDWithInput (by polytime) (snd _ _) 0))
      (listGetDWithInput (by polytime) (snd _ _) 0)
  have hws : ComputableInPolyTime
      (fun q : Q => (List.range q.1.1).map fun i =>
        (q.1.2 : ℤ) * q.2.1.weights.getD i 0 + q.2.2.weights.getD i 0)
      encQ (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput hRng hStep
  have hth : ComputableInPolyTime
      (fun q : Q => (q.1.2 : ℤ) * q.2.1.threshold + q.2.2.threshold) encQ encIntBin :=
    intBin_add' (intBin_mul' hB (by polytime)) (by polytime)
  exact encIntLTFCode_mk_polyTime hws hth

@[local fun_prop]
private theorem computableInPolyTime_polyThrBaseBits :
    ComputableInPolyTime (fun q : ℕ × List IntLTFCode => polyThrBaseBits q.1 q.2)
      encArityIntLTFList encUnary := by
  let encQ := encProd encUnary (encList encIntLTFCode)
  have hmax : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => listMax ltfBits q.2)
      encQ encUnary :=
    ((unary_foldl_max 0).comp
      ((ComputableInPolyTime.map computableInPolyTime_ltfBits).comp (snd _ _))).of_enc_eq fun q =>
      congrArg encUnary (by
        dsimp only [Function.comp_def]; rw [List.foldl_map, foldl_max_eq_listMax, Nat.zero_max])
  have hsz : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => (q.1 + 4).size) encQ encUnary :=
    binary_size.comp (unary_to_binary.comp (by polytime))
  exact unary_add' (unary_add' (unary_mul' (const 2) hmax) (unary_mul' (const 3) hsz)) (const 18)

@[local fun_prop]
private theorem computableInPolyTime_polyThrBase :
    ComputableInPolyTime (fun q : ℕ × List IntLTFCode => polyThrBase q.1 q.2)
      encArityIntLTFList encNat :=
  (binary_two_pow.comp computableInPolyTime_polyThrBaseBits).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_polyThrAmpBaseBits :
    ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrAmpBaseBits q.1.1 q.1.2 q.2)
      (encProd encArityIntLTFList encUnary) encUnary := by
  have hsz : ComputableInPolyTime (fun q : (ℕ × List IntLTFCode) × ℕ => (q.1.1 + 1).size)
      (encProd encArityIntLTFList encUnary) encUnary :=
    binary_size.comp (unary_to_binary.comp (by polytime))
  have hbb := computableInPolyTime_polyThrBaseBits.comp (fst encArityIntLTFList encUnary)
  exact unary_add' (unary_add' hsz (unary_mul' (snd encArityIntLTFList encUnary) hbb)) (const 2)

@[local fun_prop]
private theorem computableInPolyTime_polyThrAmpBase :
    ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrAmpBase q.1.1 q.1.2 q.2)
      (encProd encArityIntLTFList encUnary) encNat :=
  (binary_two_pow.comp computableInPolyTime_polyThrAmpBaseBits).of_enc_eq fun _ => rfl

private def polyThrToEthrTaggedStep (e : PolyThrStepElem) : List PolyThrStepElem :=
  (polyThrToEthrStep e.n e.base e.gates (e.remMon, e.acc)).map fun st =>
    ⟨e.n, e.base, e.gates, st.1, st.2⟩

private theorem computableInPolyTime_polyThrToEthrTaggedStep :
    ComputableInPolyTime polyThrToEthrTaggedStep encPolyThrStepElem
      (encList encPolyThrStepElem) := by
  let encE := encPolyThrStepElem
  have hEmpty := (listIsEmpty' encNat).comp (encPolyThrStepElem_remMon_polyTime id')
  have hHead := listHeadDWithInput (encPolyThrStepElem_remMon_polyTime id') (const 0)
  have hTail := (listTail encNat).comp (encPolyThrStepElem_remMon_polyTime id')
  have hInRng := binary_lt' hHead
    (unary_to_binary.comp
      ((length_list encIntLTFCode).comp (encPolyThrStepElem_gates_polyTime id')))
  have hGate : ComputableInPolyTime
      (fun e : PolyThrStepElem => e.gates.getD (e.remMon.headD 0) ⟨[], 0⟩) encE encIntLTFCode :=
    (optionGetDWithInput (listGetElem?_binary_with (encPolyThrStepElem_gates_polyTime id') hHead)
      (const ⟨[], 0⟩)).of_enc_eq fun e =>
        congrArg encIntLTFCode (by simp [List.getD_eq_getElem?_getD])
  have hDor := computableInPolyTime_thrToDorEthr.comp
    ((encPolyThrStepElem_n_polyTime id').prod hGate)
  have hcomb : ComputableInPolyTime
      (fun q : PolyThrStepElem × IntLTFCode => combineEthrPair q.1.n q.1.base q.1.acc q.2)
      (encProd encE encIntLTFCode) encIntLTFCode :=
    computableInPolyTime_combineEthrPair.comp (by polytime : ComputableInPolyTime
      (fun q : PolyThrStepElem × IntLTFCode => ((q.1.n, q.1.base), (q.1.acc, q.2)))
      (encProd encE encIntLTFCode)
      (encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode)))
  have hElem : ComputableInPolyTime
      (fun q : PolyThrStepElem × IntLTFCode =>
        PolyThrStepElem.mk q.1.n q.1.base q.1.gates q.1.remMon.tail
          (combineEthrPair q.1.n q.1.base q.1.acc q.2))
      (encProd encE encIntLTFCode) encE :=
    encPolyThrStepElem_mk_polyTime
      (encPolyThrStepElem_n_polyTime (fst _ _))
      (encPolyThrStepElem_base_polyTime (fst _ _))
      (encPolyThrStepElem_gates_polyTime (fst _ _))
      (hTail.comp (fst _ _)) hcomb
  have hConsBranch := ComputableInPolyTime.ite hInRng
    (ComputableInPolyTime.mapWithInput
      (f := fun e E => PolyThrStepElem.mk e.n e.base e.gates e.remMon.tail
        (combineEthrPair e.n e.base e.acc E)) hDor hElem) (const [])
  have hNilBranch : ComputableInPolyTime (fun e : PolyThrStepElem => [e]) encE (encList encE) :=
    (ComputableInPolyTime.cons encE).comp (id'.prod (const []))
  refine (ComputableInPolyTime.ite hEmpty hNilBranch hConsBranch).of_enc_eq fun e =>
    congrArg (encList encE) ?_
  rcases e with ⟨n, B, gs, mon, acc⟩
  cases mon with
  | nil => simp [polyThrToEthrTaggedStep, polyThrToEthrStep]
  | cons j rest =>
    by_cases hj : j < gs.length <;> simp [polyThrToEthrTaggedStep, polyThrToEthrStep, hj]

/-! ### 3. Streaming `polyThrToEthrList` stage -/

private theorem polyThrTerms_len_le_batchN (p : PolyThrBatchIn) :
    p.poly.terms.length ≤ polyThrBatchN p :=
  ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))).trans
    (polyThrEsMaxLen_le_polyThrBatchN p)

private theorem polyThrTerms_mem_enc_le (p : PolyThrBatchIn) {mon : List ℕ}
    (hmon : mon ∈ p.poly.terms) :
    (encList encNat mon).length ≤ polyThrBatchBaseW p := by
  have h1 := le_listMax (f := fun m => (encList encNat m).length) hmon
  unfold polyThrBatchBaseW
  omega

private theorem computableInO_polyThrDegree_box :
    ∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => p.poly.degree) encPolyThrBatchIn
      encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  obtain ⟨_, _, _, hterms⟩ := polyThrBatchIn_proj_box B
  have hstep : ComputableInPolyTime (fun q : ℕ × List ℕ => max q.1 q.2.length)
      (encProd encUnary (encList encNat)) encUnary :=
    unary_max.comp (by polytime : ComputableInPolyTime (fun q : ℕ × List ℕ => (q.1, q.2.length))
      (encProd encUnary (encList encNat)) (encProd encUnary encUnary))
  have hpref : ∃ c, ∀ p : PolyThrBatchIn, ∀ j ≤ p.poly.terms.length,
      (encUnary ((p.poly.terms.take j).foldl (fun a m => max a m.length) 0)).length ≤
        c * (B p + 1) := by
    refine ⟨1, fun p j _ => ?_⟩
    have hval : ((p.poly.terms.take j).map List.length).foldl max 0 ≤ p.poly.degree :=
      List.foldl_max_le (Nat.zero_le _) fun _ hk => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
        exact le_listMax (f := List.length) (List.mem_of_mem_take hm)
    rw [List.foldl_map] at hval
    rw [encUnary_apply, List.length_replicate]
    exact hval.trans (by dsimp only [B, polyThrBatchBaseW]; omega)
  obtain ⟨d, hfold⟩ := computableInO_listFoldl_box (encIn := encPolyThrBatchIn) (N := N) (W := B)
    (computableInO_const_box 1 (0 : ℕ)) hterms hstep
    ⟨1, fun p => (polyThrTerms_len_le_batchN p).trans (by dsimp only [N]; omega)⟩
    ⟨1, fun p mon hmon => (polyThrTerms_mem_enc_le p hmon).trans (by dsimp only [B]; omega)⟩ hpref
  refine ⟨d, hfold.of_enc_eq fun p => congrArg encUnary ?_⟩
  simpa [F2Poly.degree] using (foldl_max_eq_listMax p.poly.terms List.length 0).symm

private theorem polyThrToEthrTaggedStep_iter_bounds (p : PolyThrBatchIn)
    {k : ℕ} (hk : k ≤ p.poly.degree) :
    let init := p.poly.terms.map fun mon =>
      PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates mon (trivialEthr p.n)
    ((fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init) =
      ((fun L => L.flatMap (polyThrToEthrStep p.n (polyThrBase p.n p.gates) p.gates))^[k]
        (p.poly.terms.map fun mon => (mon, trivialEthr p.n))).map
          (fun st => PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates st.1 st.2) ∧
    ((fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init).length ≤ polyThrBatchN p ∧
    ∀ e ∈ (fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init,
      (encPolyThrStepElem e).length ≤ 500 * ((polyThrBatchBaseW p + 1) ^ 3 + 1) := by
  have htag_eq : ∀ j,
      (fun L => L.flatMap polyThrToEthrTaggedStep)^[j]
        (p.poly.terms.map fun mon =>
          PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates mon (trivialEthr p.n)) =
      ((fun L => L.flatMap (polyThrToEthrStep p.n (polyThrBase p.n p.gates) p.gates))^[j]
        (p.poly.terms.map fun mon => (mon, trivialEthr p.n))).map
          (fun st => PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates st.1 st.2) :=
    fun j => by
    induction j with
    | zero => simp [List.map_map, Function.comp_def]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', List.flatMap_map,
        List.map_flatMap]
      rfl
  set B := polyThrBatchBaseW p
  obtain ⟨hn, _, _, _, hbb, _⟩ := polyThrBatchBaseW_bounds p
  refine ⟨htag_eq k, ?_, ?_⟩
  · rw [htag_eq k, List.length_map]
    have h1 := length_polyThrToEthrStep_iter_le p.n p.gates k
      (p.poly.terms.map fun mon => (mon, trivialEthr p.n))
    rw [List.length_map] at h1
    have h2 : p.poly.terms.length * (dorMaxLen p.n p.gates + 1) ^ k ≤
        polyThrEsMaxLen p.n p.gates p.poly := by
      unfold polyThrEsMaxLen
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
    exact (h1.trans h2).trans (polyThrEsMaxLen_le_polyThrBatchN p)
  · intro e he
    rw [htag_eq k] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨orig, horig, hsuf⟩, hwl, hwb⟩ :=
      mem_polyThrToEthrStep_iter_bounds p.n p.gates p.poly k q hq
    have hmon_enc : (encList encNat q.1).length ≤ B := by
      obtain ⟨pref, hpref⟩ := hsuf
      have hsub : (encList encNat q.1).length ≤ (encList encNat orig).length := by
        rw [← hpref, encList_append, List.length_append]
        omega
      exact hsub.trans ((le_listMax (f := fun m => (encList encNat m).length) horig).trans
        (by dsimp only [B, polyThrBatchBaseW]; omega))
    have hacc_enc : (encIntLTFCode q.2).length ≤ 100 * (B + 1) ^ 3 := by
      have hdegB : p.poly.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
      have hkb : 1 + k * polyThrBaseBits p.n p.gates ≤ 20 * B ^ 2 + 1 := by
        have := Nat.mul_le_mul (hk.trans hdegB) hbb
        nlinarith
      have h1 := length_encIntLTFCode_le_of_bits hwl.le (hwb.trans hkb)
      nlinarith
    have hgs_enc : (encList encIntLTFCode p.gates).length ≤ B := by
      dsimp only [B, polyThrBatchBaseW]
      omega
    have hbsz : (encNat (polyThrBase p.n p.gates)).length ≤ polyThrBaseBits p.n p.gates + 1 := by
      rw [length_encNat_eq_size, polyThrBase]
      exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hB3 : B ≤ (B + 1) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    enc_len [encPolyThrStepElem_apply, encPolyThrStepElemFields]

private theorem computableInO_polyThrStepInit_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn =>
        p.poly.terms.map fun mon =>
          PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates mon (trivialEthr p.n))
      encPolyThrBatchIn (encList encPolyThrStepElem)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 3) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 3) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  have hBW3 (p : PolyThrBatchIn) : B p ≤ W3 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨h11, _, h21, hterms⟩ := polyThrBatchIn_proj_box W3
  obtain ⟨_, hbase⟩ := computableInO_comp_polyTime_box (computableInO_prod_box h11 h21)
    computableInPolyTime_polyThrBase ⟨4, fun p => by
      have hB : polyThrBatchBaseW p ≤ W3 p := hBW3 p
      dsimp only [polyThrBatchBaseW] at hB
      enc_len⟩
  have htag := computableInO_prod_box h11 (computableInO_prod_box hbase h21)
  have htag_sz : (fun p : PolyThrBatchIn =>
      (encProd encUnary (encProd encNat (encList encIntLTFCode))
        (p.n, (polyThrBase p.n p.gates, p.gates))).length) ≼ W3 :=
    ⟨60, fun p => by
      have h5 : polyThrBaseBits p.n p.gates ≤ 20 * W3 p :=
        (polyThrBatchBaseW_bounds p).2.2.2.2.1.trans (Nat.mul_le_mul_left 20 (hBW3 p))
      have hbsz : (encNat (polyThrBase p.n p.gates)).length ≤ polyThrBaseBits p.n p.gates + 1 := by
        rw [length_encNat_eq_size, polyThrBase]
        exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      have hB : polyThrBatchBaseW p ≤ W3 p := hBW3 p
      dsimp only [polyThrBatchBaseW] at hB
      enc_len⟩
  have htriv_map : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List IntLTFCode)) × List ℕ =>
        PolyThrStepElem.mk q.1.1 q.1.2.1 q.1.2.2 q.2 (trivialEthr q.1.1))
      (encProd (encProd encUnary (encProd encNat (encList encIntLTFCode))) (encList encNat))
      encPolyThrStepElem := by polytime
  exact computableInO_streamMapWith_box htag hterms htriv_map htag_sz
    ⟨1, fun p => (polyThrTerms_len_le_batchN p).trans (by omega)⟩
    ⟨1, fun p mon hmon => (polyThrTerms_mem_enc_le p hmon).trans ((hBW3 p).trans (by omega))⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for the `polyThrToEthrList` stage. -/
theorem computableInO_polyThrToEthrList_box :
    ∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => polyThrToEthrList p.n p.gates p.poly)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  have hBW3 (p : PolyThrBatchIn) : B p ≤ W3 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨_, hinit⟩ := computableInO_polyThrStepInit_box
  obtain ⟨_, hdeg0⟩ := computableInO_polyThrDegree_box
  obtain ⟨_, hdegB⟩ := computableInO_comp_polyTime_box hdeg0 unary_to_binary
    ⟨1, fun p => by enc_len [B, polyThrBatchBaseW]⟩
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box (hdegB.weaken_linearPolyBox_width hBW3) hinit
    computableInPolyTime_polyThrToEthrTaggedStep
    ⟨1, fun p =>
      (by dsimp only [B, polyThrBatchBaseW]; omega : p.poly.degree ≤ B p).trans
      ((hBW3 p).trans (by omega))⟩
    ⟨500, fun p k hk => by
      obtain ⟨_, hlen, hmem⟩ := polyThrToEthrTaggedStep_iter_bounds p hk
      exact ⟨hlen.trans (by omega), hmem⟩⟩
  obtain ⟨dfin, hfin⟩ := computableInO_streamMap_box hiter (encPolyThrStepElem_acc_polyTime id')
    ⟨1, fun p => (polyThrToEthrTaggedStep_iter_bounds p le_rfl).2.1.trans (by omega)⟩
    ⟨500, fun p e he => (polyThrToEthrTaggedStep_iter_bounds p le_rfl).2.2 e he⟩
  refine ⟨3 * dfin, hfin.collapse_linearPolyBox_pow_width.of_enc_eq fun p =>
    congrArg (encList encIntLTFCode) ?_⟩
  rw [(polyThrToEthrTaggedStep_iter_bounds p le_rfl).1, List.map_map, polyThrToEthrList]
  rfl

/-! ### 4. Streaming `ethrPowStep` and iterated `polyThrAmpEthrs` -/

/-- Streaming list-size envelope for one `ethrPowStep` power-accumulation step. -/
@[expose] def ethrPowStepN (st : EthrPowState) : ℕ :=
  st.acc.length +
    (st.curPow.length + 1) * (st.baseEthrs.length + 1) * (st.coeffs.getD (st.stepIdx + 1) 0 + 1)

/-- Polynomial-scale width parameter for one `ethrPowStep` power-accumulation step. -/
@[expose] def ethrPowStepW (st : EthrPowState) : ℕ :=
  st.n + (encNat st.base).length + (encNat st.stepIdx).length +
    (encList encNat st.coeffs).length + (ethrPowStepN st).size +
    listMax (fun E => (encIntLTFCode E).length) st.baseEthrs +
    listMax (fun E => (encIntLTFCode E).length) st.curPow +
    listMax (fun E => (encIntLTFCode E).length) st.acc + 2

private theorem ethrPowState_proj_box :
    let N := ethrPowStepN
    let W2 (st : EthrPowState) := (ethrPowStepW st + 1) ^ 2
    ComputableInOWithOutput EthrPowState.n encEthrPowState encUnary
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.base encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.stepIdx encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.coeffs encEthrPowState (encList encNat)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.baseEthrs encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.curPow encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.acc encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) := by
  have htuple : ComputableInOWithOutput
      (fun st : EthrPowState =>
        (st.n, st.base, st.stepIdx, st.coeffs, st.baseEthrs, st.curPow, st.acc))
      encEthrPowState encEthrPowStateFields
      (fun st => (encEthrPowState st).length) (fun st => (encEthrPowState st).length) :=
    ComputableInOWithOutput.of_eq fun st => (encEthrPowState_apply st).symm
  exact ⟨htuple.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.snd'.snd'.snd'.snd'.fst'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    htuple.snd'.snd'.snd'.snd'.snd'.snd'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base⟩

private theorem computableInO_ethrPowNextIdx :
    ∃ d, ComputableInOWithOutput (fun st : EthrPowState => st.stepIdx + 1) encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  obtain ⟨_, _, hidx, _, _, _, _⟩ := ethrPowState_proj_box
  obtain ⟨d, hres⟩ := computableInO_comp_polyTime_box hidx
    (by polytime : ComputableInPolyTime (fun x : ℕ => x + 1) encNat encNat)
    ⟨1, fun st => by
      dsimp only
      have h1 : (encNat st.stepIdx).length ≤ ethrPowStepW st := by unfold ethrPowStepW; omega
      have h2 : ethrPowStepW st ≤ (ethrPowStepW st + 1) ^ 2 :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      omega⟩
  exact ⟨d, hres.of_enc_eq fun _ => rfl⟩

private theorem length_encIntLTFCode_combineEthrPair_le (n B : ℕ) (E1 E2 : IntLTFCode) :
    (encIntLTFCode (combineEthrPair n B E1 E2)).length ≤
      (4 * n + 1) * (B.size + ltfBits E1 + ltfBits E2 + 4) := by
  have hwb : ltfBits (combineEthrPair n B E1 E2) ≤
      B.size + ltfBits E1 + ltfBits E2 + 3 := by
    have hcomb : ∀ w1 w2 : ℤ,
        w1.natAbs.size + 1 ≤ ltfBits E1 → w2.natAbs.size + 1 ≤ ltfBits E2 →
        ((B : ℤ) * w1 + w2).natAbs.size + 1 ≤ B.size + ltfBits E1 + ltfBits E2 + 3 :=
      fun w1 w2 h1 h2 => by
        have htri := Nat.size_le_size (Int.natAbs_add_le ((B : ℤ) * w1) w2)
        have hadd := Nat.size_add_le_max ((B : ℤ) * w1).natAbs w2.natAbs
        have hmul : ((B : ℤ) * w1).natAbs.size ≤ B.size + w1.natAbs.size := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.size_mul_le _ _
        omega
    have hget : ∀ (L : IntLTFCode) (i : ℕ),
        (L.weights.getD i 0).natAbs.size + 1 ≤ ltfBits L := fun L i => by
      by_cases hi : i < L.weights.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact (le_listMax (f := fun w : ℤ => w.natAbs.size + 1) (List.getElem_mem hi)).trans
          (le_max_right _ _)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        simpa using one_le_ltfBits L
    rw [ltfBits]
    refine max_le (hcomb _ _ (le_max_left _ _) (le_max_left _ _)) (listMax_le fun w hw => ?_)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact hcomb _ _ (hget E1 i) (hget E2 i)
  exact length_encIntLTFCode_le_of_bits (weights_length_combineEthrPair n B E1 E2).le hwb

private theorem computableInO_ethrPowNextPow :
    ∃ d, ComputableInOWithOutput
      (fun st : EthrPowState => st.curPow.flatMap fun E1 =>
        st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2)
      encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  let N := ethrPowStepN
  let W := ethrPowStepW
  let W2 (st : EthrPowState) := (W st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : W st ≤ W2 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hn, hbase, _, _, hEs, hcur, _⟩ := ethrPowState_proj_box
  have hNsz : (fun st => (N st).size) ≼ W2 :=
    ⟨1, fun st => (by dsimp only [N, W, ethrPowStepW]; omega : (N st).size ≤ W st).trans
      ((hW_W2 st).trans (by omega))⟩
  have hpar_sz : (fun st => (encProd encUnary encNat (st.n, st.base)).length) ≼ W2 :=
    ⟨4, fun st => by
      have hW := hW_W2 st
      dsimp only [W2, W, ethrPowStepW] at hW ⊢
      enc_len⟩
  have hcur_len : (fun st => st.curPow.length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := Nat.le_mul_of_pos_right (st.curPow.length + 1)
        (Nat.mul_pos (by omega : 0 < st.baseEthrs.length + 1)
          (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
      rw [Nat.mul_assoc]
      omega⟩
  have hprod_len : (fun st => st.curPow.length * st.baseEthrs.length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := (Nat.mul_le_mul (by omega : st.curPow.length ≤ st.curPow.length + 1)
        (by omega : st.baseEthrs.length ≤ st.baseEthrs.length + 1)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
      omega⟩
  have hcur_mem : ∃ c, ∀ st, ∀ E ∈ st.curPow, (encIntLTFCode E).length ≤ c * (W2 st + 1) :=
    ⟨1, fun st E hE => ((le_listMax (f := fun L => (encIntLTFCode L).length) hE).trans
      (by dsimp only [W, ethrPowStepW]; omega)).trans ((hW_W2 st).trans (by omega))⟩
  have hEs_mem : ∃ c, ∀ st, ∀ E ∈ st.baseEthrs, (encIntLTFCode E).length ≤ c * (W2 st + 1) :=
    ⟨1, fun st E hE => ((le_listMax (f := fun L => (encIntLTFCode L).length) hE).trans
      (by dsimp only [W, ethrPowStepW]; omega)).trans ((hW_W2 st).trans (by omega))⟩
  obtain ⟨_, htagCur⟩ := computableInO_streamMapWith_box (computableInO_prod_box hn hbase) hcur id'
    hpar_sz hcur_len hcur_mem
  have htagCur_mem : ∃ c, ∀ st, ∀ q ∈ st.curPow.map ((st.n, st.base), ·),
      (encProd (encProd encUnary encNat) encIntLTFCode q).length ≤ c * (W2 st + 1) :=
    ⟨10, fun st q hq => by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hq
      have h1 := le_listMax (f := fun L => (encIntLTFCode L).length) hE
      have hW := hW_W2 st
      dsimp only [W2, W, ethrPowStepW] at hW ⊢
      enc_len⟩
  have hcomb_pt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × IntLTFCode) × IntLTFCode =>
        combineEthrPair q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encNat) encIntLTFCode) encIntLTFCode)
      encIntLTFCode :=
    computableInPolyTime_combineEthrPair.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × IntLTFCode) × IntLTFCode => (q.1.1, (q.1.2, q.2)))
      (encProd (encProd (encProd encUnary encNat) encIntLTFCode) encIntLTFCode)
      (encProd (encProd encUnary encNat) (encProd encIntLTFCode encIntLTFCode)))
  obtain ⟨d, hnext⟩ := computableInO_cartProd_box htagCur hEs
    hcomb_pt hNsz (by simpa using hprod_len) htagCur_mem hEs_mem
  exact ⟨d, hnext.of_enc_eq fun st =>
    congrArg (encList encIntLTFCode) (by simp [List.flatMap_map])⟩

private theorem ethrPowNextPow_enc_le (st : EthrPowState) {E : IntLTFCode}
    (hE : E ∈ st.curPow.flatMap fun E1 => st.baseEthrs.map fun E2 =>
      combineEthrPair st.n st.base E1 E2) :
    (encIntLTFCode E).length ≤ 24 * ((ethrPowStepW st + 1) ^ 2 + 1) := by
  simp only [List.mem_flatMap, List.mem_map] at hE
  obtain ⟨E1, hE1, E2, hE2, rfl⟩ := hE
  have h1 := length_encIntLTFCode_combineEthrPair_le st.n st.base E1 E2
  have hb1 := (ltfBits_le_encIntLTFCode E1).trans
    (le_listMax (f := fun L => (encIntLTFCode L).length) hE1)
  have hb2 := (ltfBits_le_encIntLTFCode E2).trans
    (le_listMax (f := fun L => (encIntLTFCode L).length) hE2)
  have hBsz : st.base.size = (encNat st.base).length := (length_encNat_eq_size st.base).symm
  have hsumW : st.base.size + ltfBits E1 + ltfBits E2 + 4 ≤ 4 * ethrPowStepW st := by
    rw [hBsz]; unfold ethrPowStepW at hb1 hb2 ⊢; omega
  have hmul := Nat.mul_le_mul
    (show 4 * st.n + 1 ≤ 5 * (ethrPowStepW st + 1) by unfold ethrPowStepW; omega)
    (hsumW.trans (by omega : 4 * ethrPowStepW st ≤ 4 * (ethrPowStepW st + 1)))
  nlinarith

private theorem computableInO_ethrPowReps_box :
    ∃ d, ComputableInOWithOutput
      (fun st : EthrPowState =>
        (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).flatMap fun _ =>
          st.curPow.flatMap fun E1 => st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2)
      encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  let N := ethrPowStepN
  let W := ethrPowStepW
  let W2 (st : EthrPowState) := (W st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : W st ≤ W2 st :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨_, _, _, hcoeffs, _, _, _⟩ := ethrPowState_proj_box
  obtain ⟨_, hidx1⟩ := computableInO_ethrPowNextIdx
  have hNsz : (fun st => (N st).size) ≼ W2 :=
    ⟨1, fun st => (by dsimp only [N, W, ethrPowStepW]; omega : (N st).size ≤ W st).trans
      ((hW_W2 st).trans (by omega))⟩
  obtain ⟨_, hnext'⟩ := computableInO_ethrPowNextPow
  have hget_pt : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.getD q.2 0)
      (encProd (encList encNat) encNat) encNat :=
    (optionGetDWithInput
      (listGetElem?_binary_with
        (by polytime : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1)
          (encProd (encList encNat) encNat) (encList encNat))
        (by polytime : ComputableInPolyTime (fun q : List ℕ × ℕ => q.2)
          (encProd (encList encNat) encNat) encNat))
      (const 0)).of_enc_eq fun q => congrArg encNat (by simp [List.getD_eq_getElem?_getD])
  obtain ⟨_, hcNext⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hcoeffs hidx1)
    hget_pt ⟨4, fun st => by
      have h1 : (encNat (st.stepIdx + 1)).length ≤ (encNat st.stepIdx).length + 2 := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        have := Nat.size_add_le_max st.stepIdx 1
        have h1s : (1 : ℕ).size = 1 := by decide
        omega
      have hW := hW_W2 st
      dsimp only [W2, W, ethrPowStepW] at hW ⊢
      enc_len⟩
  have hcNext_len : (fun st => st.coeffs.getD (st.stepIdx + 1) 0) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      have h1 := Nat.le_mul_of_pos_left (st.coeffs.getD (st.stepIdx + 1) 0 + 1)
        (Nat.mul_pos (by omega : 0 < st.curPow.length + 1)
          (by omega : 0 < st.baseEthrs.length + 1))
      omega⟩
  have hcNext_sz : (fun st => (encNat (st.coeffs.getD (st.stepIdx + 1) 0)).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hcNext_len hNsz)
  obtain ⟨_, hrng⟩ := computableInO_listRange_box hcNext hcNext_len hcNext_sz
  have hrng_mem : ∃ c, ∀ st, ∀ t ∈ List.range (st.coeffs.getD (st.stepIdx + 1) 0),
      (encNat t).length ≤ c * (W2 st + 1) :=
    ⟨hcNext_sz.choose, fun st t ht => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp ht).le).trans
        ((length_encNat_eq_size _).symm.le.trans (hcNext_sz.choose_spec st))⟩
  have hreps_prod_len : (fun st : EthrPowState =>
      (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).length *
        (st.curPow.flatMap fun E1 =>
          st.baseEthrs.map fun E2 => combineEthrPair st.n st.base E1 E2).length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      simp only [List.length_range, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have h1 : st.coeffs.getD (st.stepIdx + 1) 0 * (st.curPow.length * st.baseEthrs.length) ≤
          (st.curPow.length + 1) * (st.baseEthrs.length + 1) *
            (st.coeffs.getD (st.stepIdx + 1) 0 + 1) := by
        calc _ = st.curPow.length * st.baseEthrs.length *
              st.coeffs.getD (st.stepIdx + 1) 0 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
      omega⟩
  obtain ⟨d, hreps⟩ := computableInO_cartProd_box hrng hnext' (snd _ _) hNsz hreps_prod_len
    hrng_mem ⟨24, fun st _ hE => ethrPowNextPow_enc_le st hE⟩
  exact ⟨d, hreps.of_enc_eq fun st => congrArg (encList encIntLTFCode) (by simp)⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for one `ethrPowStep` power-accumulation step. -/
theorem computableInO_ethrPowStep :
    ∃ d, ComputableInOWithOutput ethrPowStep encEthrPowState encEthrPowState
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st) (ethrPowStepW st) d)
      (fun st =>
        linearPolyBox (encEthrPowState st).length (ethrPowStepN st) (ethrPowStepW st) d) := by
  let N := ethrPowStepN
  let W := ethrPowStepW
  let W2 (st : EthrPowState) := (W st + 1) ^ 2
  obtain ⟨hn, hbase, _, hcoeffs, hEs, _, hacc⟩ := ethrPowState_proj_box
  obtain ⟨_, hidx1⟩ := computableInO_ethrPowNextIdx
  obtain ⟨_, hnext'⟩ := computableInO_ethrPowNextPow
  obtain ⟨_, hreps'⟩ := computableInO_ethrPowReps_box
  have hacc' := computableInO_append_box hacc hreps'
  have hout := computableInO_prod_box hn (computableInO_prod_box hbase
    (computableInO_prod_box hidx1 (computableInO_prod_box hcoeffs
      (computableInO_prod_box hEs (computableInO_prod_box hnext' hacc')))))
  obtain ⟨d0, hres⟩ : ∃ d0, ComputableInOWithOutput ethrPowStep encEthrPowState encEthrPowState
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) d0)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) d0) :=
    ⟨_, hout.of_enc_eq (encOut := encEthrPowState) (g := ethrPowStep) fun st =>
      encEthrPowState_apply (ethrPowStep st)⟩
  exact ⟨2 * d0, hres.collapse_linearPolyBox_pow_width⟩

private theorem polyThrAmp_iter_spec (p : PolyThrBatchIn) (j : ℕ) :
    let st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
      (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
    st.n = p.n ∧ st.base = polyThrAmpBase p.n p.gates p.poly.degree ∧ st.stepIdx = j ∧
    st.coeffs = parityAmpModTwoPow (p.live.length + 1) ∧
    st.baseEthrs = polyThrToEthrList p.n p.gates p.poly ∧
    st.curPow.length = (polyThrToEthrList p.n p.gates p.poly).length ^ j ∧
    st.acc.length = ∑ t ∈ Finset.range j,
      (parityAmpModTwoPow (p.live.length + 1)).getD (t + 1) 0 *
        (polyThrToEthrList p.n p.gates p.poly).length ^ (t + 1) ∧
    (∀ E ∈ st.curPow, E.weights.length = p.n ∧
      ltfBits E ≤ 1 + j * polyThrAmpBaseBits p.n p.gates p.poly.degree) ∧
    (∀ E ∈ st.acc, E.weights.length = p.n ∧
      ltfBits E ≤ 1 + j * polyThrAmpBaseBits p.n p.gates p.poly.degree) := by
  have h := ethrPowStep_iter_spec (n := p.n)
    (bE := polyThrAmpBaseBits p.n p.gates p.poly.degree)
    (coeffs := parityAmpModTwoPow (p.live.length + 1))
    (Es := polyThrToEthrList p.n p.gates p.poly)
    (fun _ hE => ltfAbsSum_mem_polyThrToEthrList_lt_ampBase p.n p.gates p.poly hE)
    (fun _ hE => ltfBits_mem_polyThrToEthrList_le_ampBaseBits p.n p.gates p.poly hE) j
  simpa only [polyThrAmpBase] using
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

private theorem ethrPowStep_iter_count_bounds (p : PolyThrBatchIn)
    {j : ℕ} (hj : j ≤ 2 * p.live.length + 1) :
    let st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
      (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
    st.acc.length ≤ polyThrBatchN p ∧ ethrPowStepN st ≤ 8 * polyThrBatchN p := by
  obtain ⟨_, _, _, hco, hes, hclen, halen, _, _⟩ := polyThrAmp_iter_spec p j
  set st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
    (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
  set N := polyThrBatchN p
  have hEs_le : (polyThrToEthrList p.n p.gates p.poly).length ≤
      polyThrEsMaxLen p.n p.gates p.poly + 1 :=
    (length_polyThrToEthrList_le _ _ _).trans (Nat.le_succ _)
  have hcoeff_le : ∀ t, (parityAmpModTwoPow (p.live.length + 1)).getD t 0 ≤
      2 ^ (p.live.length + 1) := fun t => by
    by_cases ht : t < (parityAmpModTwoPow (p.live.length + 1)).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact (mem_parityAmpModTwoPow_lt _ (List.getElem_mem ht)).le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]
      simp
  have hacc_N : st.acc.length ≤ N := by
    rw [halen]
    calc ∑ t ∈ Finset.range j,
          (parityAmpModTwoPow (p.live.length + 1)).getD (t + 1) 0 *
            (polyThrToEthrList p.n p.gates p.poly).length ^ (t + 1)
        ≤ ∑ _t ∈ Finset.range j,
          2 ^ (p.live.length + 1) *
            (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2) :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul (hcoeff_le _)
            ((Nat.pow_le_pow_left hEs_le _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by have := Finset.mem_range.mp ht; omega)))
      _ = j * (2 ^ (p.live.length + 1) *
            (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2)) := by simp
      _ ≤ N := by
          unfold N polyThrBatchN
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _
            (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hN_st : ethrPowStepN st ≤ 8 * N := by
    unfold ethrPowStepN
    have hc1 : st.curPow.length + 1 ≤ 2 * (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ j := by
      rw [hclen]
      have h1 := Nat.pow_le_pow_left hEs_le j
      have h2 := Nat.one_le_pow j (polyThrEsMaxLen p.n p.gates p.poly + 1) (Nat.succ_pos _)
      omega
    have hc2 : st.baseEthrs.length + 1 ≤ 2 * (polyThrEsMaxLen p.n p.gates p.poly + 1) := by
      rw [hes]
      omega
    have hcf : st.coeffs.getD (st.stepIdx + 1) 0 + 1 ≤ 2 ^ (p.live.length + 2) := by
      rw [hco]
      have := hcoeff_le (st.stepIdx + 1)
      have := Nat.one_le_two_pow (n := p.live.length + 1)
      rw [pow_succ]
      omega
    have hpow : (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ j *
        (polyThrEsMaxLen p.n p.gates p.poly + 1) ≤
        (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h2le : 4 * 2 ^ (p.live.length + 2) ≤
        7 * ((2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2)) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (show p.live.length + 2 ≤ 2 * p.live.length + 2 by omega)
      nlinarith
    have hterm : (st.curPow.length + 1) * (st.baseEthrs.length + 1) *
        (st.coeffs.getD (st.stepIdx + 1) 0 + 1) ≤ 7 * N := calc
      _ ≤ (2 * (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ j) *
            (2 * (polyThrEsMaxLen p.n p.gates p.poly + 1)) * 2 ^ (p.live.length + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hcf
      _ = (4 * 2 ^ (p.live.length + 2)) *
            ((polyThrEsMaxLen p.n p.gates p.poly + 1) ^ j *
              (polyThrEsMaxLen p.n p.gates p.poly + 1)) := by ring
      _ ≤ (7 * ((2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2))) *
            (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2) :=
          Nat.mul_le_mul h2le hpow
      _ = 7 * N := by unfold N polyThrBatchN; ring
    omega
  exact ⟨hacc_N, hN_st⟩

private theorem length_encIntLTFCode_amp_le (p : PolyThrBatchIn)
    {E : IntLTFCode} (hwl : E.weights.length = p.n)
    (hwb : ltfBits E ≤
      1 + (2 * p.live.length + 1) * polyThrAmpBaseBits p.n p.gates p.poly.degree) :
    (encIntLTFCode E).length ≤ 400 * (polyThrBatchBaseW p + 1) ^ 4 := by
  set B := polyThrBatchBaseW p
  obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds p
  change p.n ≤ B at hnB
  change p.live.length ≤ B at hIB
  change polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 at hampB
  have hmul : (2 * p.live.length + 1) * polyThrAmpBaseBits p.n p.gates p.poly.degree ≤
      (2 * B + 1) * (25 * B ^ 2) := Nat.mul_le_mul (by omega) hampB
  have h1 := length_encIntLTFCode_le_of_bits hwl.le (hwb.trans (Nat.add_le_add_left hmul 1))
  have hfac1 : 4 * p.n + 1 ≤ 4 * (B + 1) := by omega
  have hfac2 : 1 + (2 * B + 1) * (25 * B ^ 2) + 1 ≤ 100 * (B + 1) ^ 3 := by
    have hs : B ^ 2 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ B) 2
    have hm : (2 * B + 1) * (25 * B ^ 2) ≤ (2 * (B + 1)) * (25 * (B + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 25 hs)
    have hp : (2 * (B + 1)) * (25 * (B + 1) ^ 2) = 50 * (B + 1) ^ 3 := by ring
    have hpos : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  exact h1.trans ((Nat.mul_le_mul hfac1 hfac2).trans_eq (by ring))

private theorem ethrPowStep_iter_width_bounds (p : PolyThrBatchIn)
    {j : ℕ} (hj : j ≤ 2 * p.live.length + 1) :
    let st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
      (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
    let B := polyThrBatchBaseW p
    listMax (fun E => (encIntLTFCode E).length) st.baseEthrs ≤ 400 * (B + 1) ^ 4 ∧
    listMax (fun E => (encIntLTFCode E).length) st.curPow ≤ 400 * (B + 1) ^ 4 ∧
    listMax (fun E => (encIntLTFCode E).length) st.acc ≤ 400 * (B + 1) ^ 4 ∧
    (encList encNat st.coeffs).length ≤ 10 * (B + 1) ^ 2 ∧
    (encNat st.base).length ≤ 25 * B ^ 2 + 1 ∧
    (encNat st.stepIdx).length ≤ 2 * B + 1 ∧
    ethrPowStepW st ≤ 1600 * (B + 1) ^ 4 := by
  have hN_st := (ethrPowStep_iter_count_bounds p hj).2
  obtain ⟨hn, hba, hstidx, hco, hes, _, _, hcmem, hamem⟩ := polyThrAmp_iter_spec p j
  set st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
    (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
  set B := polyThrBatchBaseW p
  obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds p
  change p.n ≤ B at hnB
  change p.live.length ≤ B at hIB
  change polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 at hampB
  have hEs_max : listMax (fun E => (encIntLTFCode E).length) st.baseEthrs ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le p
      (weights_length_mem_polyThrToEthrList _ _ _ (hes ▸ hE))
      ((ltfBits_mem_polyThrToEthrList_le_ampBaseBits p.n p.gates p.poly (hes ▸ hE)).trans
        (by have := Nat.le_mul_of_pos_left (polyThrAmpBaseBits p.n p.gates p.poly.degree)
              (by omega : 0 < 2 * p.live.length + 1); omega))
  have hCur_max : listMax (fun E => (encIntLTFCode E).length) st.curPow ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le p (hcmem E hE).1
      ((hcmem E hE).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1))
  have hAcc_max : listMax (fun E => (encIntLTFCode E).length) st.acc ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le p (hamem E hE).1
      ((hamem E hE).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1))
  have hCoeffs_enc : (encList encNat st.coeffs).length ≤ 10 * (B + 1) ^ 2 := by
    rw [hco]
    have h1 := length_encList_le encNat (parityAmpModTwoPow (p.live.length + 1)) fun c hc => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le.mpr (mem_parityAmpModTwoPow_lt _ hc)).trans
        (by omega : p.live.length + 1 ≤ B + 1)
    rw [length_parityAmpModTwoPow] at h1
    exact h1.trans ((Nat.mul_le_mul (by omega : 2 * (p.live.length + 1) ≤ 2 * (B + 1))
      (by omega : 2 * (B + 1) + 1 ≤ 3 * (B + 1))).trans (by nlinarith))
  have hBase_enc : (encNat st.base).length ≤ 25 * B ^ 2 + 1 := by
    rw [hba, polyThrAmpBase, length_encNat_eq_size]
    exact (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))).trans (by omega)
  have hNsz : (ethrPowStepN st).size ≤ 64 * (B + 1) ^ 3 + 4 := by
    have h1 := (Nat.size_le_size hN_st).trans (Nat.size_mul_le 8 (polyThrBatchN p))
    have h8 : (8 : ℕ).size = 4 := by decide
    have h2 : (polyThrBatchN p).size ≤ 64 * (B + 1) ^ 3 := size_polyThrBatchN_le p
    omega
  have hidx_enc : (encNat st.stepIdx).length ≤ 2 * B + 1 := by
    rw [hstidx, length_encNat_eq_size]; exact (Nat.size_le_self _).trans (by omega)
  refine ⟨hEs_max, hCur_max, hAcc_max, hCoeffs_enc, hBase_enc, hidx_enc, ?_⟩
  unfold ethrPowStepW
  have hB1 : B ≤ (B + 1) ^ 4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hB2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hB3 : (B + 1) ^ 3 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hBsq : B ^ 2 ≤ (B + 1) ^ 4 := (Nat.pow_le_pow_left (Nat.le_succ B) 2).trans hB2
  have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [hn]; omega

private theorem ethrPowStep_iter_box_bounds (p : PolyThrBatchIn)
    {j : ℕ} (hj : j ≤ 2 * p.live.length + 1) :
    let st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
      (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
    ethrPowStepN st ≤ 8 * polyThrBatchN p ∧
    ethrPowStepW st ≤ 1600 * (polyThrBatchBaseW p + 1) ^ 4 ∧
    (encEthrPowState st).length ≤
      25000 * (polyThrBatchN p + 1) * (polyThrBatchBaseW p + 1) ^ 4 := by
  have ⟨hacc_N, hN_st⟩ := ethrPowStep_iter_count_bounds p hj
  have ⟨hEs_max, hCur_max, hAcc_max, hCoeffs_enc, hBase_enc, hidx_enc, hW_st⟩ :=
    ethrPowStep_iter_width_bounds p hj
  obtain ⟨hn, _, _, _, hes, hclen, _, _, _⟩ := polyThrAmp_iter_spec p j
  set st := ethrPowStep^[j] (ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
    (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
  set B := polyThrBatchBaseW p
  set N := polyThrBatchN p
  have hnB : p.n ≤ B := (polyThrBatchBaseW_bounds p).1
  have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlist_enc (L : List IntLTFCode) (hL : L.length ≤ N)
      (hM : listMax (fun E => (encIntLTFCode E).length) L ≤ 400 * (B + 1) ^ 4) :
      (encList encIntLTFCode L).length ≤ 801 * ((N + 1) * (B + 1) ^ 4) :=
    (length_encList_le encIntLTFCode L fun E hE =>
      (le_listMax (f := fun a => (encIntLTFCode a).length) hE).trans hM).trans <|
      (Nat.mul_le_mul (by omega : L.length ≤ N + 1) (by omega : _ ≤ 801 * (B + 1) ^ 4)).trans_eq
        (by ring)
  have hEsN : st.baseEthrs.length ≤ N :=
    hes ▸ (length_polyThrToEthrList_le _ _ _).trans (polyThrEsMaxLen_le_polyThrBatchN p)
  have hCurN : st.curPow.length ≤ N := hclen ▸
    ((Nat.pow_le_pow_left ((length_polyThrToEthrList_le _ _ _).trans (Nat.le_succ _)) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : j ≤ 2 * p.live.length + 2))).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))
  have hL1 := hlist_enc st.baseEthrs hEsN hEs_max
  have hL2 := hlist_enc st.curPow hCurN hCur_max
  have hL3 := hlist_enc st.acc hacc_N hAcc_max
  have hB_le : B ≤ (B + 1) ^ 4 ∧ (B + 1) ^ 2 ≤ (B + 1) ^ 4 ∧ B ^ 2 ≤ (B + 1) ^ 4 := by
    have h2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    exact ⟨(Nat.le_succ _).trans (Nat.le_self_pow (by decide) _), h2,
      (Nat.pow_le_pow_left (Nat.le_succ B) 2).trans h2⟩
  have hprod1 : (B + 1) ^ 4 ≤ (N + 1) * (B + 1) ^ 4 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨hN_st, hW_st, ?_⟩
  rw [Nat.mul_assoc]
  enc_len [encEthrPowState_apply, encEthrPowStateFields]

private theorem computableInO_polyThrAmpInit_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn =>
        ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
          (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly))
      encPolyThrBatchIn encEthrPowState
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let B := polyThrBatchBaseW
  obtain ⟨h11, h12, h21, _⟩ := polyThrBatchIn_proj_box B
  obtain ⟨_, hEs⟩ := computableInO_polyThrToEthrList_box
  obtain ⟨_, hdegU⟩ := computableInO_polyThrDegree_box
  obtain ⟨_, hcoeffs⟩ := computableInO_comp_polyTime_box h12
    (computableInPolyTime_parityAmpModTwoPow.comp (by polytime : ComputableInPolyTime
      (fun I : List ℕ => I.length + 1) (encList encNat) encUnary))
    ⟨1, fun p => by dsimp only [B, polyThrBatchBaseW]; omega⟩
  obtain ⟨_, hampBase⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (computableInO_prod_box h11 h21) hdegU)
    computableInPolyTime_polyThrAmpBase ⟨12, fun p => by enc_len [B, polyThrBatchBaseW]⟩
  obtain ⟨_, htriv⟩ := computableInO_comp_polyTime_box h11
    ((ComputableInPolyTime.cons encIntLTFCode).comp
      (computableInPolyTime_trivialEthr.prod (const [])))
    ⟨1, fun p => by enc_len [B, polyThrBatchBaseW]⟩
  have hinit_raw := computableInO_prod_box h11 (computableInO_prod_box hampBase
    (computableInO_prod_box (computableInO_const_box (encA := encNat) 1 (0 : ℕ))
      (computableInO_prod_box hcoeffs (computableInO_prod_box hEs
        (computableInO_prod_box htriv
          (computableInO_const_box (encA := encList encIntLTFCode) 1 ([] : List IntLTFCode)))))))
  exact ⟨_, hinit_raw.of_enc_eq fun _ => encEthrPowState_apply _⟩

private theorem polyThrAmp_iter_loop_le (ds D : ℕ) (hD : 4 * ds + 6 ≤ D) :
    let N := polyThrBatchN
    let B := polyThrBatchBaseW
    let R (p : PolyThrBatchIn) :=
      25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
    let Bnd (p : PolyThrBatchIn) := 25000 * (N p + 1) * (B p + 1) ^ 4
    (fun p : PolyThrBatchIn =>
      (2 * p.live.length + 1 + 1) *
        (R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2)) ≼
    fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D := by
  intro N B R Bnd
  let cS := 50016 + 8 * 1601 ^ ds
  refine ⟨3 * cS, fun p => ?_⟩
  have hI : p.live.length ≤ B p := (polyThrBatchBaseW_bounds p).2.1
  have h4 : (B p + 1) ^ 4 ≤ (B p + 1) ^ (4 * ds + 4) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hpow : (1600 * (B p + 1) ^ 4 + 1) ^ ds ≤ 1601 ^ ds * (B p + 1) ^ (4 * ds + 4) :=
    ((Nat.pow_le_pow_left
      (show 1600 * (B p + 1) ^ 4 + 1 ≤ 1601 * (B p + 1) ^ 4 by
        have := Nat.one_le_pow 4 (B p + 1) (Nat.succ_pos _); omega) ds).trans_eq
      (by rw [Nat.mul_pow, ← pow_mul])).trans
      (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : 4 * ds ≤ 4 * ds + 4)))
  have hsq : ((encNat (2 * p.live.length + 1)).length + 1) ^ 2 ≤ 16 * (B p + 1) ^ 4 := by
    rw [length_encNat_eq_size]
    have h1 : (2 * p.live.length + 1).size + 1 ≤ 4 * (B p + 1) :=
      (Nat.add_le_add_right (Nat.size_le_self _) 1).trans (by omega)
    have h2 : (B p + 1) ^ 2 ≤ (B p + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    nlinarith
  have h1 := Nat.mul_le_mul (by omega : 8 * N p + 1 ≤ 8 * (N p + 1)) hpow
  have h2 : (B p + 1) ^ 4 ≤ (N p + 1) * (B p + 1) ^ (4 * ds + 4) :=
    h4.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hsum : R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2 ≤
      cS * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) := by dsimp only [R, Bnd, cS]; nlinarith
  have hprod : (B p + 1) * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) ≤
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    ((by ring : _ = (N p + 1) * ((B p + 1) * (B p + 1) ^ (4 * ds + 4))).le.trans
      (Nat.mul_le_mul_left _ (pow_succ' (B p + 1) _ ▸
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans (Nat.le_add_left _ _)
  have hmul := Nat.mul_le_mul (by omega : 2 * p.live.length + 1 + 1 ≤ 3 * (B p + 1)) hsum
  nlinarith

/-- `linearPolyBox` `MultiTapeTM` certificate for the `polyThrAmpEthrs` amplification stage. -/
theorem computableInO_polyThrAmpEthrs_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrAmpEthrs p.n p.live.length p.gates p.poly)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  obtain ⟨_, h12, _, _⟩ := polyThrBatchIn_proj_box B
  obtain ⟨dcnt, hcnt0⟩ := computableInO_comp_polyTime_box h12
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun I : List ℕ => 2 * I.length + 1) (encList encNat) encUnary))
    ⟨1, fun p => by dsimp only [B, polyThrBatchBaseW]; omega⟩
  have hcnt := hcnt0.of_enc_eq (g := fun p : PolyThrBatchIn => 2 * p.live.length + 1) fun _ => rfl
  obtain ⟨dinit, hinit⟩ := computableInO_polyThrAmpInit_box
  obtain ⟨ds, hstep⟩ := computableInO_ethrPowStep
  let R (p : PolyThrBatchIn) :=
    25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
  let Bnd (p : PolyThrBatchIn) := 25000 * (N p + 1) * (B p + 1) ^ 4
  let init (p : PolyThrBatchIn) :=
    ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
      (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly)
  have hmono : ∀ p j, j ≤ 2 * p.live.length + 1 →
      linearPolyBox (encEthrPowState (ethrPowStep^[j] (init p))).length
        (ethrPowStepN _) (ethrPowStepW _) ds ≤ R p := fun p j hj => by
    obtain ⟨hN, hW, hE⟩ := ethrPowStep_iter_box_bounds p hj
    exact linearPolyBox_mono hE hN hW le_rfl
  have hiter := ComputableInOWithOutput.iterate hcnt hinit hstep (R := R) (Q := R) (B := Bnd)
    hmono hmono (fun p j hj => (ethrPowStep_iter_box_bounds p hj).2.2)
  have hacc := (hiter.of_enc_eq (encOut := encEthrPowStateFields)
    (g := fun p => let st := ethrPowStep^[2 * p.live.length + 1] (init p)
      (st.n, st.base, st.stepIdx, st.coeffs, st.baseEthrs, st.curPow, st.acc))
    fun _ => (encEthrPowState_apply _).symm).snd'.snd'.snd'.snd'.snd'.snd'
  let D := max (max dcnt dinit) (4 * ds + 6)
  have hbox {d : ℕ} (hd : d ≤ D) :
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) d) ≼
        fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd
  have hT := ((hbox (d := dcnt) (by omega)).add (hbox (d := dinit) (by omega))).add
    (polyThrAmp_iter_loop_le ds D (by omega))
  have hS : (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dcnt +
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinit + R p + Bnd p +
      (encNat (2 * p.live.length + 1)).length) ≼
      fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    (BigOLe.of_le fun p => by
      have h1 : R p + Bnd p + (encNat (2 * p.live.length + 1)).length ≤
          (2 * p.live.length + 1 + 1) *
            (R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2) :=
        (by nlinarith : R p + Bnd p + (encNat (2 * p.live.length + 1)).length ≤
          R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [R, Bnd, N, B] at h1 ⊢
      omega).trans hT
  exact ⟨D, (hacc.weaken hT hS).of_enc_eq fun _ => rfl⟩

/-! ### 5. Batch instance compilation and Lemma 5.3 complexity -/

private theorem polyThrBatch_list_lengths_le (p : PolyThrBatchIn) :
    2 ^ p.live.length ≤ polyThrBatchN p ∧
    (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length ≤ polyThrBatchN p ∧
    (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length * 2 ^ p.live.length ≤
      polyThrBatchN p := by
  have h2I : 2 ^ p.live.length ≤ polyThrBatchN p := by
    have h1 : 2 ^ p.live.length ≤ 2 ^ (2 * p.live.length + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    unfold polyThrBatchN
    exact h1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))))
  have hamp : (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length ≤ polyThrBatchN p := by
    have h1 := length_polyThrAmpEthrs_le p.n p.live.length p.gates p.poly
    have h2 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega : 2 * p.live.length + 1 ≤ 2 * p.live.length + 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (by omega : p.live.length + 1 ≤ 2 * p.live.length + 2)))
      (Nat.pow_le_pow_right (Nat.succ_pos (polyThrEsMaxLen p.n p.gates p.poly))
        (by omega : 2 * p.live.length + 1 ≤ 2 * p.live.length + 2))
    exact h1.trans h2
  have hprod : (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length * 2 ^ p.live.length ≤
      polyThrBatchN p := by
    have h1 := gates_length_polyThrBatchInst_le p.n p.live p.gates p.poly
    simp only [polyThrBatchInst, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_allMasks] at h1
    have h2 : (2 * p.live.length + 1) * 2 ^ (2 * p.live.length + 1) *
        (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 1) ≤ polyThrBatchN p := by
      unfold polyThrBatchN
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    exact h1.trans h2
  exact ⟨h2I, hamp, hprod⟩

private theorem polyThrLiveIn_box :
    let W4 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 4
    (∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => PolyThrLiveIn.mk p.n p.live)
      encPolyThrBatchIn encPolyThrLiveIn
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (W4 p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (W4 p) d)) ∧
    (fun p : PolyThrBatchIn => (encPolyThrLiveIn ⟨p.n, p.live⟩).length) ≼ W4 := by
  let W4 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 4
  have hBW4 (p : PolyThrBatchIn) : polyThrBatchBaseW p ≤ W4 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨h11, h12, _, _⟩ := polyThrBatchIn_proj_box W4
  refine ⟨⟨_, (computableInO_prod_box h11 h12).of_enc_eq
    (encC := encPolyThrLiveIn) (g := fun p : PolyThrBatchIn => PolyThrLiveIn.mk p.n p.live)
    fun p => encPolyThrLiveIn_apply ⟨p.n, p.live⟩⟩, ?_⟩
  refine ⟨4, fun p => ?_⟩
  have h1 : p.n + (encList encNat p.live).length ≤ polyThrBatchBaseW p := by
    unfold polyThrBatchBaseW
    omega
  have hB : polyThrBatchBaseW p ≤ (polyThrBatchBaseW p + 1) ^ 4 := hBW4 p
  enc_len [encPolyThrLiveIn_apply, encPolyThrLiveInFields]

private theorem computableInO_polyThrBatchGates_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (polyThrBatchInst p.n p.live p.gates p.poly).gates)
      encPolyThrBatchIn (encList (encList encIntLTFCode))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 4) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 4) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W4 (p : PolyThrBatchIn) := (B p + 1) ^ 4
  have hBW4 (p : PolyThrBatchIn) : B p ≤ W4 p :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨⟨_, h1⟩, h1_sz⟩ := polyThrLiveIn_box
  obtain ⟨_, hIlen0⟩ := computableInO_comp_polyTime_box h1
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : PolyThrLiveIn => q.live.length) encPolyThrLiveIn encUnary)) h1_sz
  obtain ⟨_, hys⟩ := computableInO_allMasks_box
    (hIlen0.of_enc_eq (g := fun p : PolyThrBatchIn => p.live.length) fun _ => rfl)
    ⟨1, fun p => (polyThrBatch_list_lengths_le p).1.trans (by omega)⟩
    ⟨1, fun p => ((polyThrBatchBaseW_bounds p).2.1.trans (hBW4 p)).trans
      (by dsimp only [W4, B]; omega)⟩
  obtain ⟨_, hamp0⟩ := computableInO_polyThrAmpEthrs_box
  have hamp_len : (fun p : PolyThrBatchIn =>
      (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length) ≼ N :=
    ⟨1, fun p => (polyThrBatch_list_lengths_le p).2.1.trans (by dsimp only [N]; omega)⟩
  have hamp_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ E ∈ polyThrAmpEthrs p.n p.live.length p.gates p.poly,
        (encIntLTFCode E).length ≤ c * (W4 p + 1) :=
    ⟨400, fun p E hE =>
      (length_encIntLTFCode_amp_le p
        (weights_length_mem_polyThrAmpEthrs p.n p.live.length p.gates p.poly hE)
        (ltfBits_mem_polyThrAmpEthrs_le p.n p.live.length p.gates p.poly hE)).trans
        (by dsimp only [W4, B]; omega)⟩
  obtain ⟨_, htagAmp⟩ := computableInO_streamMapWith_box h1 (hamp0.weaken_linearPolyBox_width hBW4)
    id' h1_sz hamp_len hamp_mem
  have htagAmp_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ q ∈ (polyThrAmpEthrs p.n p.live.length p.gates p.poly).map (PolyThrLiveIn.mk p.n p.live, ·),
        (encProd encPolyThrLiveIn encIntLTFCode q).length ≤ c * (W4 p + 1) := by
    obtain ⟨c1, hc1⟩ := h1_sz
    obtain ⟨c2, hc2⟩ := hamp_mem
    refine ⟨2 * c1 + c2 + 1, fun p q hq => ?_⟩
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hq
    have h1' := hc1 p
    have h2' := hc2 p E hE
    simp only [length_encProd]
    dsimp only [W4, B] at h1' h2' ⊢
    rw [add_mul, add_mul, one_mul, mul_assoc]
    omega
  have hys_mem : ∃ c, ∀ p : PolyThrBatchIn, ∀ y ∈ allMasks p.live.length,
      (encBits y).length ≤ c * (W4 p + 1) :=
    ⟨1, fun p y hy => by
      rw [allMasks_eq, List.mem_map] at hy
      obtain ⟨_, _, rfl⟩ := hy
      rw [encBits_apply, BitString.length_lowBits]
      exact (polyThrBatchBaseW_bounds p).2.1.trans ((hBW4 p).trans (by omega))⟩
  have hgate_pt : ComputableInPolyTime
      (fun q : (PolyThrLiveIn × IntLTFCode) × List Bool =>
        ethrToTwoLTFs (reindexHardwireLTFCode q.1.1.n q.1.1.live q.1.2 q.2))
      (encProd (encProd encPolyThrLiveIn encIntLTFCode) encBits) (encList encIntLTFCode) :=
    computableInPolyTime_ethrToTwoLTFs.comp
      (computableInPolyTime_reindexHardwireLTFCode.comp (by polytime : ComputableInPolyTime
        (fun q : (PolyThrLiveIn × IntLTFCode) × List Bool => ((q.1.1.n, q.1.1.live), (q.1.2, q.2)))
        _ _))
  obtain ⟨d, hgates⟩ := computableInO_cartProd_box htagAmp hys hgate_pt
    ⟨64, fun p => (size_polyThrBatchN_le p).trans (Nat.mul_le_mul_left 64
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 3 ≤ 4)).trans (Nat.le_succ _)))⟩
    ⟨1, fun p => by
      dsimp only; rw [List.length_map, length_allMasks]
      exact (polyThrBatch_list_lengths_le p).2.2.trans (by omega)⟩
    htagAmp_mem hys_mem
  exact ⟨d, hgates.of_enc_eq fun p => congrArg (encList (encList encIntLTFCode))
    (by rw [polyThrBatchInst, List.flatMap_map])⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for compiling `polyThrBatchInst`. -/
theorem computableInO_polyThrBatchInst_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrBatchInst p.n p.live p.gates p.poly)
      encPolyThrBatchIn encSymAndThrInstance
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W4 (p : PolyThrBatchIn) := (B p + 1) ^ 4
  obtain ⟨⟨_, h1⟩, h1_sz⟩ := polyThrLiveIn_box
  have hcompLen_pt : ComputableInPolyTime
      (fun q : PolyThrLiveIn => (compIndices q.n q.live).length) encPolyThrLiveIn encNat :=
    unary_to_binary.comp ((length_list encNat).comp (computableInPolyTime_compIndices.comp
      (by polytime : ComputableInPolyTime (fun q : PolyThrLiveIn => (q.n, q.live))
        encPolyThrLiveIn encCoordSubset)))
  obtain ⟨_, hcompLen0⟩ := computableInO_comp_polyTime_box h1 hcompLen_pt h1_sz
  have hcompLen := hcompLen0.of_enc_eq
    (g := fun p : PolyThrBatchIn => (polyThrBatchInst p.n p.live p.gates p.poly).n) fun _ => rfl
  obtain ⟨_, hgates⟩ := computableInO_polyThrBatchGates_box
  obtain ⟨d0, hinst⟩ : ∃ d0, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrBatchInst p.n p.live p.gates p.poly)
      encPolyThrBatchIn encSymAndThrInstance
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) d0)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W4 p) d0) :=
    ⟨_, (computableInO_prod_box hcompLen hgates).of_enc_eq
      (encOut := encSymAndThrInstance)
      (g := fun p : PolyThrBatchIn => polyThrBatchInst p.n p.live p.gates p.poly)
      fun p => encSymAndThrInstance_apply (polyThrBatchInst p.n p.live p.gates p.poly)⟩
  exact ⟨4 * d0, hinst.collapse_linearPolyBox_pow_width⟩

/-- Intermediate native `MultiTapeTM` `ComputableInOWithOutput` certificate for
`polyThrColumnCounts` (a step of [ChenTalWang2026], Lemma 5.3 / Appendix A.4). -/
theorem computableInO_polyThrColumnCounts :
    ∃ c, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrColumnCounts p.n p.live p.gates p.poly)
      encPolyThrBatchIn (encList encNat)
      (polyThrColumnCountsTime c) (polyThrColumnCountsTime c) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  let NTot (p : PolyThrBatchIn) := N p + 2 ^ (compIndices p.n p.live).length
  obtain ⟨dinst, hinst⟩ := computableInO_polyThrBatchInst_box
  obtain ⟨ceval, heval⟩ := SymAnd.computableInO_symAndThrCountList
  let E2 (p : PolyThrBatchIn) :=
    linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinst +
      symAndThrEvalTime ceval (polyThrBatchInst p.n p.live p.gates p.poly)
  have hcnt_box : ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (polyThrBatchInst p.n p.live p.gates p.poly).countList)
      encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1) :=
    (heval.comp hinst).weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h12 : ComputableInOWithOutput PolyThrBatchIn.live encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1) := by
    have hbase : ComputableInOWithOutput PolyThrBatchIn.live encPolyThrBatchIn (encList encNat)
        (fun p => (encPolyThrBatchIn p).length) (fun p => (encPolyThrBatchIn p).length) :=
      (ComputableInOWithOutput.of_eq fun p => (encPolyThrBatchIn_apply p).symm).snd'.fst'
    exact hbase.weaken
      (BigOLe.of_le fun p => (Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (BigOLe.of_le fun p => (Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  obtain ⟨_, hk1⟩ := computableInO_comp_polyTime_box h12
    (by polytime : ComputableInPolyTime (fun I : List ℕ => I.length + 1)
      (encList encNat) encUnary)
    ⟨1, fun p => by
      dsimp only
      have h1 : (encList encNat p.live).length ≤ B p := by dsimp only [B, polyThrBatchBaseW]; omega
      have h2 : B p ≤ W3 p := (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
      omega⟩
  have hk1_sz : (fun p : PolyThrBatchIn => (encUnary (p.live.length + 1)).length) ≼ W3 :=
    ⟨2, fun p => by
      have hI := (polyThrBatchBaseW_bounds p).2.1
      have hB : B p ≤ W3 p := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
      dsimp only [B] at hB
      enc_len⟩
  have hcnt_len : (fun p : PolyThrBatchIn =>
      (polyThrBatchInst p.n p.live p.gates p.poly).countList.length) ≼ NTot :=
    ⟨1, fun p => by
      dsimp only
      rw [SymAndThrInstance.length_countList]
      dsimp only [polyThrBatchInst, NTot]
      omega⟩
  have hcnt_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ v ∈ (polyThrBatchInst p.n p.live p.gates p.poly).countList,
        (encNat v).length ≤ c * (W3 p + 1) :=
    ⟨64, fun p v hv => by
      rw [length_encNat_eq_size]
      have h1 := SymAndThrInstance.countList_le_gates_length _ hv
      have h2 := gates_length_polyThrBatchInst_le p.n p.live p.gates p.poly
      have h3 : (polyThrBatchInst p.n p.live p.gates p.poly).gates.length ≤ N p := by
        refine h2.trans ?_
        unfold N polyThrBatchN
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      exact ((Nat.size_le_size (h1.trans h3)).trans (size_polyThrBatchN_le p)).trans
        (Nat.mul_le_mul_left 64 (Nat.le_succ _))⟩
  obtain ⟨dmap, hmap⟩ := computableInO_streamMapWith_box hk1 hcnt_box
    (binary_mod_two_pow (snd encUnary encNat) (fst encUnary encNat)) hk1_sz hcnt_len hcnt_mem
  let c := max (max dinst ceval) (3 * dmap)
  have hbound : (fun p : PolyThrBatchIn => linearPolyBox (E2 p) (NTot p) (W3 p) dmap) ≼
      polyThrColumnCountsTime c :=
    linearPolyBox_pow_width_add_weaken (fun _ => Nat.le_add_right _ _)
      (fun p => by
        unfold symAndThrEvalTime
        split_ifs <;>
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      (by omega) (by omega)
  exact ⟨c, (hmap.weaken hbound hbound).of_enc_eq fun _ => rfl⟩

/-- Simplification of `polyThrColumnCountsTime c ⟨n, I, gs, P⟩` in Williams's rectangular
matrix-multiplication regime: when `I.length ≤ n` and
`(4 * M * (max 1 (M * 2)) ^ 2) ^ 9 ≤ 2 ^ ((n' + 1) / 2)` for
`M = (polyThrBatchInst n I gs P).gates.length` and `n' = (compIndices n I).length`, the total
runtime is bounded by `O(E + (polyThrBatchN + 2 ^ n' + 1) * (polyThrBatchBaseW + 1) ^ (3c + 3))`.
-/
theorem polyThrColumnCountsTime_le_of_regime (c : ℕ) {n : ℕ} {I : List ℕ} {gs : List IntLTFCode}
    {P : F2Poly} (hI : I.length ≤ n)
    (hreg : let inst := polyThrBatchInst n I gs P
      (4 * inst.gates.length * (max 1 (inst.gates.length * 2)) ^ 2) ^ 9 ≤
        2 ^ (((compIndices n I).length + 1) / 2)) :
    let p : PolyThrBatchIn := ⟨n, I, gs, P⟩
    polyThrColumnCountsTime c p ≤
      (46 * 11 ^ c * 80 ^ (c + 1) + 1) *
        ((encPolyThrBatchIn p).length +
          (polyThrBatchN p + 2 ^ (compIndices n I).length + 1) *
            (polyThrBatchBaseW p + 1) ^ (3 * c + 3)) := by
  intro p
  set inst := polyThrBatchInst n I gs P
  set B := polyThrBatchBaseW p
  have hK : inst.maxFanIn ≤ 2 := maxFanIn_polyThrBatchInst_le n I gs P
  have hreg' : (4 * inst.gates.length *
      (max 1 (inst.gates.length * inst.maxFanIn)) ^ inst.maxFanIn) ^ 9 ≤
      2 ^ ((inst.n + 1) / 2) := by
    have hm : max 1 (inst.gates.length * inst.maxFanIn) ≤ max 1 (inst.gates.length * 2) :=
      max_le_max_left 1 (Nat.mul_le_mul_left _ hK)
    have hp : (max 1 (inst.gates.length * inst.maxFanIn)) ^ inst.maxFanIn ≤
        (max 1 (inst.gates.length * 2)) ^ 2 :=
      (Nat.pow_le_pow_left hm _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) hK)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp) 9).trans hreg
  have hw : ∀ g ∈ inst.gates, ∀ L ∈ g, L.weights.length ≤ inst.n := fun g hg L hL =>
    (weights_length_polyThrBatchInst n I gs P hg hL).le
  have heval := symAndThrEvalTime_le_of_regime c hreg' hw
  have hP_le : inst.n + inst.maxFanIn + inst.maxWeightBits + 1 ≤ 80 * (B + 1) ^ 3 := by
    obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds p
    change n ≤ B at hnB
    change I.length ≤ B at hIB
    change polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 at hampB
    have hn_inst : inst.n ≤ B :=
      ((List.length_filter_le _ _).trans (by simp)).trans hnB
    have hW_inst := maxWeightBits_polyThrBatchInst_le hI gs P
    have hnsz : (n + 1).size ≤ B + 1 := (Nat.size_le_self _).trans (by omega)
    have hmul : (2 * I.length + 1) * polyThrAmpBaseBits n gs P.degree ≤
        (2 * B + 1) * (25 * B ^ 2) := Nat.mul_le_mul (by omega) hampB
    nlinarith
  have hP_pow : (inst.n + inst.maxFanIn + inst.maxWeightBits + 1) ^ (c + 1) ≤
      80 ^ (c + 1) * (B + 1) ^ (3 * c + 3) :=
    (Nat.pow_le_pow_left hP_le (c + 1)).trans_eq (by
      rw [Nat.mul_pow, ← pow_mul, show 3 * (c + 1) = 3 * c + 3 by ring])
  have heval2 : symAndThrEvalTime c inst ≤
      46 * 11 ^ c * 80 ^ (c + 1) *
        ((polyThrBatchN p + 2 ^ (compIndices n I).length + 1) * (B + 1) ^ (3 * c + 3)) := by
    have h2m : 2 ^ inst.n + 1 ≤ polyThrBatchN p + 2 ^ (compIndices n I).length + 1 := by
      dsimp only [inst, polyThrBatchInst]
      omega
    calc symAndThrEvalTime c inst
        ≤ 46 * 11 ^ c * ((2 ^ inst.n + 1) *
            (inst.n + inst.maxFanIn + inst.maxWeightBits + 1) ^ (c + 1)) := heval
      _ ≤ 46 * 11 ^ c * ((polyThrBatchN p + 2 ^ (compIndices n I).length + 1) *
            (80 ^ (c + 1) * (B + 1) ^ (3 * c + 3))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2m hP_pow)
      _ = _ := by ring
  have hbox : linearPolyBox (encPolyThrBatchIn p).length
      (polyThrBatchN p + 2 ^ (compIndices n I).length) B c ≤
      (encPolyThrBatchIn p).length +
        (polyThrBatchN p + 2 ^ (compIndices n I).length + 1) * (B + 1) ^ (3 * c + 3) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))) _
  unfold polyThrColumnCountsTime
  have hC1 : 1 ≤ 46 * 11 ^ c * 80 ^ (c + 1) + 1 := Nat.succ_pos _
  nlinarith

end Cslib.Circuits.Boolean.ChenTalWang
