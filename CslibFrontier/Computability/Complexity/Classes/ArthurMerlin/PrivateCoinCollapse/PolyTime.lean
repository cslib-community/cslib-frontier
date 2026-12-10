/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Exec
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.ProductBounds
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Completeness
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Soundness
import CslibFrontier.Computability.Complexity.Classes.IP.Games.GoldwasserSipser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Analysis.Asymptotics.CostBoundCombinators
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-time `IP[2]` verifier and `AM ∩ coAM` collapse bridge

Compiles any polynomial-time family `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily` of
decoupled `InstanceSpec` specifications into a 2-message polynomial-time private-coin interactive
proof system in `Cslib.Complexity.IPk enc 2`, and uses the Goldwasser–Sipser and Babai–Moran
equivalence `IPk_eq_AM` to deduce membership in `AM enc` and `AM enc ∩ coAM enc`.

All definitions and theorems in this module are original formalizations.

## Main definitions

* `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily`: polynomial-time family of correlated
  non-adaptive reduction instances and tag parameters.
* `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily.spec`: concrete `InstanceSpec` at `a`.
* `Cslib.Complexity.PrivateCoinCollapse.PolyTimeSpecFamily.compl`: complement family negating `F`.

## Main results

* `Cslib.Complexity.PrivateCoinCollapse.size_comp_poly`: helper lifting unary poly-time size
  parameters to `(enc (aOf x)).length`.
* `Cslib.Complexity.PrivateCoinCollapse.mem_AM_of_polyTimeSpecFamily`: `L ∈ AM enc` from
  per-instance completeness/soundness good-oracle witnesses.
* `Cslib.Complexity.PrivateCoinCollapse.mem_AM_inter_coAM_of_polyTimeSpecFamily`: simultaneous
  `L ∈ AM enc ∩ coAM enc`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Turing.MultiTapeTM GameShape

/-! ### Polynomial-time specification families -/

/-- Encoding of an instance together with a tagged `(y, s)` query pair. -/
abbrev encTaggedQuery {α : Type} (enc : α ↪ List Bool) : α × (List Bool × ℕ) ↪ List Bool :=
  encProd enc (encProd encBits encUnary)

/-- A polynomial-time family of correlated non-adaptive `InstanceSpec` instances parameterized by
`a : α` with encoding `enc : α ↪ List Bool`. Numeric size parameters `q, m, P, yMax, sMax : ℕ → ℕ`
are required to be unary-computable in polynomial time, which captures both explicit polynomials
and polynomially bounded functions such as `2 ^ d(|x|) - 1`. -/
structure PolyTimeSpecFamily {α : Type} (enc : α ↪ List Bool) extends
    SpecFamilyData α (fun a => (enc a).length) where
  q_poly : ComputableInPolyTime q encUnary encUnary
  m_poly : ComputableInPolyTime m encUnary encUnary
  P_poly : ComputableInPolyTime P encUnary encUnary
  yMax_poly : ComputableInPolyTime yMax encUnary encUnary
  sMax_poly : ComputableInPolyTime sMax encUnary encUnary
  Q_poly : ComputableInPolyTime Q (encProd enc (encProd encUnary encBits))
    (encProd encBits encUnary)
  F_poly : ComputableInPolyTime F (encProd enc (encProd encBits encBits)) encBool
  tagOf_poly : ComputableInPolyTime tagOf (encTaggedQuery enc) encUnary
  isNonTrivial_poly : ComputableInPolyTime isNonTrivial (encTaggedQuery enc) encBool
  smallAns_poly : ComputableInPolyTime smallAns (encTaggedQuery enc) encBool
  bWeight_poly : ComputableInPolyTime bWeight (encProd enc encUnary) encUnary

/-- The concrete `InstanceSpec` induced by `fam` on input `a : α`. -/
@[expose] def PolyTimeSpecFamily.spec {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (a : α) : InstanceSpec :=
  fam.toSpecFamilyData.spec a

/-- Negate the acceptance predicate `F` while preserving all query/histogram data. -/
@[expose] def PolyTimeSpecFamily.compl {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) : PolyTimeSpecFamily enc :=
  { fam with
    F := fun x => !(fam.F x)
    F_poly := ComputableInPolyTime.bool_not.comp fam.F_poly }

/-- Composition helper lifting a unary poly-time size parameter `f` to `f (enc (aOf x)).length`. -/
lemma size_comp_poly {α : Type} {enc : α ↪ List Bool} {γ : Type} {encIn : γ ↪ List Bool}
    {aOf : γ → α} {f : ℕ → ℕ} (ha : ComputableInPolyTime aOf encIn enc)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun x => f (enc (aOf x)).length) encIn encUnary :=
  hf.comp ((ComputableInPolyTime.encoding_length enc).comp ha)

end Cslib.Complexity.PrivateCoinCollapse

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Turing.MultiTapeTM GameShape

private enc_structure encMsgCtx (α : Type) (enc : α ↪ List Bool) : MsgCtx α where
  inp : enc, coins : encBits, piTab : (encList encUnary), band : encUnary

/-! ### Polynomial transcript and coin upper bounds -/

private noncomputable def coinPoly (qB mB PB : Polynomial ℕ) : Polynomial ℕ :=
  let npiU := Polynomial.C 32 * (Polynomial.C 10000 * qB * PB) ^ 2 *
    (Polynomial.C 2000 * PB + Polynomial.C 1)
  let kiU := Polynomial.C 2 * qB + (PB + Polynomial.C 1) + Polynomial.C 40
  let kjU := Polynomial.C 5000 * qB + Polynomial.C 40
  let mtotU := qB + mB + Polynomial.C 1
  let whU := Polynomial.C 2 * mtotU
  let wuU := mtotU
  let naU := Polynomial.C 5000 * (qB + Polynomial.C 1) ^ 2
  let nbU := Polynomial.C 5000 * qB ^ 2
  npiU * (kiU + mB) + kjU + naU * (mB + qB * (whU + wuU)) + nbU * (kiU + mB + whU)

private lemma paramNpi_le_of_le {q P qU PU : ℕ} (hq : q ≤ qU) (hP : P ≤ PU) :
    paramNpi q P ≤ 32 * (10000 * qU * PU) ^ 2 * (2000 * PU + 1) := by
  have hmul : 32 * (10000 * q * P) ^ 2 ≤ 32 * (10000 * qU * PU) ^ 2 := by gcongr
  have hlog : max 1 (Nat.clog 2 (2000 * P)) ≤ 2000 * PU + 1 :=
    max_le (Nat.le_add_left 1 _)
      (((Cslib.CostIsBigO.clog_two_le_self (2000 * P)).trans
        (Nat.mul_le_mul_left 2000 hP)).trans (Nat.le_succ _))
  exact Nat.mul_le_mul hmul hlog

private lemma coinLen_le_eval_of_le {q m P : ℕ} {qB mB PB : Polynomial ℕ} {n : ℕ}
    (hq : q ≤ qB.eval n) (hm : m ≤ mB.eval n) (hP : P ≤ PB.eval n) :
    coinLen q m P ≤ (coinPoly qB mB PB).eval n := by
  set qU := qB.eval n; set mU := mB.eval n; set PU := PB.eval n
  have hnpi := paramNpi_le_of_le hq hP
  have hki : paramKi q P ≤ 2 * qU + (PU + 1) + 40 := by
    have := (Cslib.CostIsBigO.clog_two_le_self q).trans hq
    have := (Cslib.CostIsBigO.clog_two_le_self (P + 1)).trans (Nat.add_le_add_right hP 1)
    dsimp [paramKi]; omega
  have hkj : paramKj q ≤ 5000 * qU + 40 := by
    have := (Cslib.CostIsBigO.clog_two_le_self (paramR q)).trans (Nat.mul_le_mul_left 5000 hq)
    dsimp [paramKj, paramR] at this ⊢; omega
  have hwh : paramWH q m ≤ 2 * (qU + mU + 1) := by
    have := (Cslib.CostIsBigO.clog_two_le_self q).trans hq
    dsimp [paramWH, paramMtot]; omega
  have hwu : paramWu q m ≤ qU + mU + 1 := by
    have := (Cslib.CostIsBigO.clog_two_le_self q).trans hq
    dsimp [paramWu, paramMtot]; omega
  dsimp only [coinLen, coinPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  dsimp only [paramNA, paramNB]
  gcongr

private noncomputable def msg1Poly (qB mB PB yB sB : Polynomial ℕ) : Polynomial ℕ :=
  let npiU := Polynomial.C 32 * (Polynomial.C 10000 * qB * PB) ^ 2 *
    (Polynomial.C 2000 * PB + Polynomial.C 1)
  let naU := Polynomial.C 5000 * (qB + Polynomial.C 1) ^ 2
  let nbU := Polynomial.C 5000 * qB ^ 2
  let optU := Polynomial.C 1 + (yB + Polynomial.C 1) + yB + (sB + Polynomial.C 1) +
    Polynomial.C 2 * (qB + mB + Polynomial.C 1) + (qB + mB + Polynomial.C 1)
  PB * (npiU + Polynomial.C 1) + Polynomial.C 5000 * qB + (naU * qB + nbU) * optU

private lemma msg1Len_le_eval_of_le {q m P Y S : ℕ} {qB mB PB yB sB : Polynomial ℕ} {n : ℕ}
    (hq : q ≤ qB.eval n) (hm : m ≤ mB.eval n) (hP : P ≤ PB.eval n)
    (hY : Y ≤ yB.eval n) (hS : S ≤ sB.eval n) :
    msg1Len q m P Y S ≤ (msg1Poly qB mB PB yB sB).eval n := by
  set qU := qB.eval n; set mU := mB.eval n; set PU := PB.eval n
  set YU := yB.eval n; set SU := sB.eval n
  have hnpi := paramNpi_le_of_le hq hP
  have h1 : Nat.clog 2 (paramNpi q P + 1) ≤
      32 * (10000 * qU * PU) ^ 2 * (2000 * PU + 1) + 1 :=
    (Cslib.CostIsBigO.clog_two_le_self _).trans (Nat.add_le_add_right hnpi 1)
  have h2 : Nat.clog 2 (paramR q) ≤ 5000 * qU := by
    have := (Cslib.CostIsBigO.clog_two_le_self (paramR q)).trans (Nat.mul_le_mul_left 5000 hq)
    simpa [paramR] using this
  have h3 : optWidth q m Y S ≤
      1 + (YU + 1) + YU + (SU + 1) + 2 * (qU + mU + 1) + (qU + mU + 1) := by
    have := (Cslib.CostIsBigO.clog_two_le_self (Y + 1)).trans (Nat.add_le_add_right hY 1)
    have := (Cslib.CostIsBigO.clog_two_le_self (S + 1)).trans (Nat.add_le_add_right hS 1)
    have := (Cslib.CostIsBigO.clog_two_le_self q).trans hq
    dsimp [optWidth, paramWH, paramWu, paramMtot]; omega
  dsimp only [msg1Len, msg1Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  dsimp only [paramNA, paramNB]
  gcongr

private noncomputable def msg2Poly (qB mB : Polynomial ℕ) : Polynomial ℕ :=
  let naU := Polynomial.C 5000 * (qB + Polynomial.C 1) ^ 2
  let nbU := Polynomial.C 5000 * qB ^ 2
  naU * qB + (naU * qB + nbU) * (qB + mB)

private lemma msg2Len_le_eval_of_le {q m : ℕ} {qB mB : Polynomial ℕ} {n : ℕ}
    (hq : q ≤ qB.eval n) (hm : m ≤ mB.eval n) :
    msg2Len q m ≤ (msg2Poly qB mB).eval n := by
  have hq' : Nat.clog 2 q ≤ qB.eval n := (Cslib.CostIsBigO.clog_two_le_self q).trans hq
  dsimp only [msg2Len, msg2Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  dsimp only [paramNA, paramNB]
  gcongr

/-! ### Polynomial-time certificates for `execMsg` and `execDec` -/

section PolyTimeCerts

variable {α : Type} {enc : α ↪ List Bool} (fam : PolyTimeSpecFamily enc)

private lemma paramNpi_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf POf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hP : ComputableInPolyTime POf encIn encUnary) :
    ComputableInPolyTime (fun x => paramNpi (qOf x) (POf x)) encIn encUnary := by
  dsimp only [paramNpi]; fun_prop

private lemma paramKi_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf POf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hP : ComputableInPolyTime POf encIn encUnary) :
    ComputableInPolyTime (fun x => paramKi (qOf x) (POf x)) encIn encUnary := by
  dsimp only [paramKi]; fun_prop

private lemma paramKj_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary) :
    ComputableInPolyTime (fun x => paramKj (qOf x)) encIn encUnary := by
  dsimp only [paramKj, paramR]; fun_prop

private lemma paramMtot_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf mOf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hm : ComputableInPolyTime mOf encIn encUnary) :
    ComputableInPolyTime (fun x => paramMtot (qOf x) (mOf x)) encIn encUnary := by
  dsimp only [paramMtot]; fun_prop

private lemma paramWH_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf mOf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hm : ComputableInPolyTime mOf encIn encUnary) :
    ComputableInPolyTime (fun x => paramWH (qOf x) (mOf x)) encIn encUnary := by
  dsimp only [paramWH, paramMtot]; fun_prop

private lemma paramWu_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf mOf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hm : ComputableInPolyTime mOf encIn encUnary) :
    ComputableInPolyTime (fun x => paramWu (qOf x) (mOf x)) encIn encUnary := by
  dsimp only [paramWu, paramMtot]; fun_prop

private lemma famParams_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    (ha : ComputableInPolyTime aOf encIn enc) :
    ComputableInPolyTime (fun x => fam.q (enc (aOf x)).length) encIn encUnary ∧
    ComputableInPolyTime (fun x => fam.m (enc (aOf x)).length) encIn encUnary ∧
    ComputableInPolyTime (fun x => fam.P (enc (aOf x)).length) encIn encUnary ∧
    ComputableInPolyTime (fun x => paramNpi (fam.q (enc (aOf x)).length)
      (fam.P (enc (aOf x)).length)) encIn encUnary ∧
    ComputableInPolyTime (fun x => paramKi (fam.q (enc (aOf x)).length)
      (fam.P (enc (aOf x)).length)) encIn encUnary ∧
    ComputableInPolyTime (fun x => paramKj (fam.q (enc (aOf x)).length)) encIn encUnary ∧
    ComputableInPolyTime (fun x => paramMtot (fam.q (enc (aOf x)).length)
      (fam.m (enc (aOf x)).length)) encIn encUnary ∧
    ComputableInPolyTime (fun x => paramWH (fam.q (enc (aOf x)).length)
      (fam.m (enc (aOf x)).length)) encIn encUnary ∧
    ComputableInPolyTime (fun x => paramWu (fam.q (enc (aOf x)).length)
      (fam.m (enc (aOf x)).length)) encIn encUnary := by
  have hq := size_comp_poly ha fam.q_poly; have hm := size_comp_poly ha fam.m_poly
  have hP := size_comp_poly ha fam.P_poly
  exact ⟨hq, hm, hP, paramNpi_comp_poly hq hP, paramKi_comp_poly hq hP, paramKj_comp_poly hq,
    paramMtot_comp_poly hq hm, paramWH_comp_poly hq hm, paramWu_comp_poly hq hm⟩

private lemma msgCtx_proj_poly {γ : Type} {encIn : γ ↪ List Bool} {ctxOf : γ → MsgCtx α}
    (hctx : ComputableInPolyTime ctxOf encIn (encMsgCtx α enc)) :
    ComputableInPolyTime (fun x => (ctxOf x).inp) encIn enc ∧
    ComputableInPolyTime (fun x => (ctxOf x).coins) encIn encBits ∧
    ComputableInPolyTime (fun x => (ctxOf x).piTab) encIn (encList encUnary) ∧
    ComputableInPolyTime (fun x => (ctxOf x).band) encIn encUnary :=
  ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

private lemma binPadEncode_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {wOf vOf : γ → ℕ}
    (hw : ComputableInPolyTime wOf encIn encUnary)
    (hv : ComputableInPolyTime vOf encIn encUnary) :
    ComputableInPolyTime (fun x => binPadEncode (wOf x) (vOf x)) encIn encBits := by
  dsimp only [binPadEncode]
  exact ComputableInPolyTime.bitsReverse.comp
    (ComputableInPolyTime.bitsLow hw (ComputableInPolyTime.unary_to_binary.comp hv))

private lemma execModIdx_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {MOf : γ → ℕ}
    {vOf : γ → List Bool} (hM : ComputableInPolyTime MOf encIn encUnary)
    (hv : ComputableInPolyTime vOf encIn encBits) :
    ComputableInPolyTime (fun x => execModIdx (MOf x) (vOf x)) encIn encUnary := by
  dsimp only [execModIdx]
  exact ComputableInPolyTime.binary_min_unary' hM
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsBinaryValue.comp hv)
      (ComputableInPolyTime.unary_to_binary.comp hM))

private lemma toeplitzMulList_comp_poly {γ : Type} {encIn : γ ↪ List Bool}
    {LOf MOf : γ → ℕ} {aOf wOf : γ → List Bool}
    (hL : ComputableInPolyTime LOf encIn encUnary)
    (hM : ComputableInPolyTime MOf encIn encUnary)
    (ha : ComputableInPolyTime aOf encIn encBits)
    (hw : ComputableInPolyTime wOf encIn encBits) :
    ComputableInPolyTime (fun x => toeplitzMulList (LOf x) (MOf x) (aOf x) (wOf x))
      encIn encBits := by
  unfold toeplitzMulList
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.unary_range' hL) ?_
  fun_prop

private lemma unpackARow_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    {wOf : γ → List Bool} {idxOf : γ → ℕ}
    (ha : ComputableInPolyTime aOf encIn enc)
    (hw : ComputableInPolyTime wOf encIn encBits)
    (hidx : ComputableInPolyTime idxOf encIn encUnary) :
    ComputableInPolyTime (fun x => unpackARow (fam.q (enc (aOf x)).length)
      (fam.m (enc (aOf x)).length) (fam.P (enc (aOf x)).length) (wOf x) (idxOf x))
      encIn encBits := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  dsimp only [unpackARow, unpackABase]; fun_prop

private lemma unpackBRow_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    {wOf : γ → List Bool} {bOf : γ → ℕ}
    (ha : ComputableInPolyTime aOf encIn enc)
    (hw : ComputableInPolyTime wOf encIn encBits)
    (hb : ComputableInPolyTime bOf encIn encUnary) :
    ComputableInPolyTime (fun x => unpackBRow (fam.q (enc (aOf x)).length)
      (fam.m (enc (aOf x)).length) (fam.P (enc (aOf x)).length) (wOf x) (bOf x))
      encIn encBits := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  dsimp only [unpackBRow, unpackBBase, paramNA]; fun_prop

private lemma execPiHatTable_comp_poly :
    ComputableInPolyTime (fun p : α × List Bool => execPiHatTable fam.toSpecFamilyData p.1 p.2)
      (encProd enc encBits) (encList encUnary) := by
  have ha := ComputableInPolyTime.fst enc encBits
  have hP := size_comp_poly ha fam.P_poly
  dsimp only [execPiHatTable]
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hP) ?_
  have hp := ComputableInPolyTime.fst (encProd enc encBits) encUnary
  obtain ⟨hq2, _, hP2, hnpi2, _, _, _, _, _⟩ := famParams_comp_poly fam hp.fst'
  dsimp only [execPiHat]
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.unary_range' hnpi2) ?_
  have hbase := ComputableInPolyTime.fst (encProd (encProd enc encBits) encUnary) encUnary
  have ha3 := hbase.fst'.fst'; have hw3 := hbase.fst'.snd'
  obtain ⟨hq3, hm3, _, _, hki3, _, _, _, _⟩ := famParams_comp_poly fam ha3
  have hrow3 := ComputableInPolyTime.bitsRowWithInput
    (ComputableInPolyTime.unary_add' hki3 hm3) (ComputableInPolyTime.snd _ _) hw3
  have hm_eq := execModIdx_comp_poly hq3 (ComputableInPolyTime.bitsTakeWithInput hrow3 hki3)
  have hys3 := fam.Q_poly.comp
    (ha3.prod (hm_eq.prod (ComputableInPolyTime.bitsDropWithInput hrow3 hki3)))
  exact ComputableInPolyTime.bool_and.comp
    ((fam.isNonTrivial_poly.comp (ha3.prod hys3)).prod
      (ComputableInPolyTime.decide_eq' (fam.tagOf_poly.comp (ha3.prod hys3)) hbase.snd'))

private lemma mkMsgCtx_comp_poly :
    ComputableInPolyTime (mkMsgCtx fam.toSpecFamilyData)
      (encProd enc encBits) (encMsgCtx α enc) := by
  have ha := ComputableInPolyTime.fst enc encBits
  have hw := ComputableInPolyTime.snd enc encBits
  obtain ⟨hq, hm, hP, hnpi, hki, hkj, _, _, _⟩ := famParams_comp_poly fam ha
  have hR : ComputableInPolyTime (fun x : α × List Bool => paramR (fam.q (enc x.1).length))
      (encProd enc encBits) encUnary := by dsimp only [paramR]; fun_prop
  have hskip : ComputableInPolyTime (fun x : α × List Bool =>
      paramNpi (fam.q (enc x.1).length) (fam.P (enc x.1).length) *
        (paramKi (fam.q (enc x.1).length) (fam.P (enc x.1).length) + fam.m (enc x.1).length))
      (encProd enc encBits) encUnary := by fun_prop
  have hj := execModIdx_comp_poly hR
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw hskip) hkj)
  have htab := execPiHatTable_comp_poly fam
  have hfn : mkMsgCtx fam.toSpecFamilyData = fun p : α × List Bool =>
      ⟨p.1, p.2, execPiHatTable fam.toSpecFamilyData p.1 p.2,
        execModIdx (paramR (fam.q (enc p.1).length))
          ((p.2.drop (paramNpi (fam.q (enc p.1).length) (fam.P (enc p.1).length) *
            (paramKi (fam.q (enc p.1).length) (fam.P (enc p.1).length) +
              fam.m (enc p.1).length))).take (paramKj (fam.q (enc p.1).length)))⟩ := rfl
  rw [hfn]; fun_prop

private lemma execLogTermFromCount_comp_poly {γ : Type} {encIn : γ ↪ List Bool}
    {qOf mOf POf cntOf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hm : ComputableInPolyTime mOf encIn encUnary)
    (hP : ComputableInPolyTime POf encIn encUnary)
    (hcnt : ComputableInPolyTime cntOf encIn encUnary) :
    ComputableInPolyTime (fun x => execLogTermFromCount (qOf x) (mOf x) (POf x) (cntOf x))
      encIn encUnary := by
  dsimp only [execLogTermFromCount]
  have hnpi := paramNpi_comp_poly hq hP
  have hpiT : ComputableInPolyTime
      (fun x => max (5000 * qOf x * POf x * cntOf x) (paramNpi (qOf x) (POf x)))
      encIn encUnary := by fun_prop
  have hdenU : ComputableInPolyTime
      (fun x => 5000 * POf x * paramNpi (qOf x) (POf x)) encIn encUnary := by fun_prop
  have hnum := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.unary_to_binary.comp hpiT)
    (ComputableInPolyTime.binary_two_pow.comp hm)
  exact ComputableInPolyTime.binary_log_two.comp
    (ComputableInPolyTime.binary_div' hnum (ComputableInPolyTime.unary_to_binary.comp hdenU))

private lemma execTagLogTerm_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    {tabOf : γ → List ℕ} {ysOf : γ → List Bool × ℕ}
    (ha : ComputableInPolyTime aOf encIn enc)
    (htab : ComputableInPolyTime tabOf encIn (encList encUnary))
    (hys : ComputableInPolyTime ysOf encIn (encProd encBits encUnary)) :
    ComputableInPolyTime (fun x => execLogTermFromCount (fam.q (enc (aOf x)).length)
      (fam.m (enc (aOf x)).length) (fam.P (enc (aOf x)).length)
      ((tabOf x).getD (fam.tagOf (aOf x, ysOf x)) 0)) encIn encUnary :=
  execLogTermFromCount_comp_poly (size_comp_poly ha fam.q_poly) (size_comp_poly ha fam.m_poly)
    (size_comp_poly ha fam.P_poly)
    (ComputableInPolyTime.listGetDWithInput htab (fam.tagOf_poly.comp (ha.prod hys)) 0)

private lemma paramB_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {qOf : γ → ℕ}
    (hq : ComputableInPolyTime qOf encIn encUnary) :
    ComputableInPolyTime (fun x => paramB (qOf x)) encIn encUnary := by
  dsimp only [paramB]; fun_prop

private lemma execEllNat_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    {tabOf : γ → List ℕ} {jOf : γ → ℕ} {ysOf : γ → List Bool × ℕ}
    (ha : ComputableInPolyTime aOf encIn enc)
    (htab : ComputableInPolyTime tabOf encIn (encList encUnary))
    (hj : ComputableInPolyTime jOf encIn encUnary)
    (hys : ComputableInPolyTime ysOf encIn (encProd encBits encUnary)) :
    ComputableInPolyTime
      (fun x => execEllNat fam.toSpecFamilyData (aOf x) (tabOf x) (jOf x) (ysOf x))
      encIn encUnary := by
  dsimp only [execEllNat]
  have := execTagLogTerm_comp_poly fam ha htab hys
  have := fam.bWeight_poly.comp (ha.prod (fam.tagOf_poly.comp (ha.prod hys)))
  have := paramB_comp_poly (size_comp_poly ha fam.q_poly)
  fun_prop

private lemma execIsActive_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    {tabOf : γ → List ℕ} {jOf : γ → ℕ} {ysOf : γ → List Bool × ℕ}
    (ha : ComputableInPolyTime aOf encIn enc)
    (htab : ComputableInPolyTime tabOf encIn (encList encUnary))
    (hj : ComputableInPolyTime jOf encIn encUnary)
    (hys : ComputableInPolyTime ysOf encIn (encProd encBits encUnary)) :
    ComputableInPolyTime
      (fun x => execIsActive fam.toSpecFamilyData (aOf x) (tabOf x) (jOf x) (ysOf x))
      encIn encBool := by
  dsimp only [execIsActive]
  have := execTagLogTerm_comp_poly fam ha htab hys
  have := fam.bWeight_poly.comp (ha.prod (fam.tagOf_poly.comp (ha.prod hys)))
  have := paramB_comp_poly (size_comp_poly ha fam.q_poly)
  have := fam.isNonTrivial_poly.comp (ha.prod hys)
  fun_prop

private lemma execActiveEntry_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    {LOf : γ → ℕ} {ysOf : γ → List Bool × ℕ} {HbOf ubOf : γ → List Bool}
    (ha : ComputableInPolyTime aOf encIn enc)
    (hL : ComputableInPolyTime LOf encIn encUnary)
    (hys : ComputableInPolyTime ysOf encIn (encProd encBits encUnary))
    (hHb : ComputableInPolyTime HbOf encIn encBits)
    (hub : ComputableInPolyTime ubOf encIn encBits) :
    ComputableInPolyTime (fun x =>
      execActiveEntry (fam.q (enc (aOf x)).length) (fam.m (enc (aOf x)).length)
        (fam.yMax (enc (aOf x)).length) (fam.sMax (enc (aOf x)).length)
        (LOf x) (paramMtot (fam.q (enc (aOf x)).length) (fam.m (enc (aOf x)).length))
        (ysOf x) (HbOf x) (ubOf x)) encIn encBits := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  have hY := size_comp_poly ha fam.yMax_poly; have hS := size_comp_poly ha fam.sMax_poly
  have hkw := (ComputableInPolyTime.unary_clog_const 2).comp
    (ComputableInPolyTime.unary_add' hY (ComputableInPolyTime.const 1))
  have hks := (ComputableInPolyTime.unary_clog_const 2).comp
    (ComputableInPolyTime.unary_add' hS (ComputableInPolyTime.const 1))
  have hlen := binPadEncode_comp_poly hkw (ComputableInPolyTime.length_bits_comp hys.fst')
  have hsb := binPadEncode_comp_poly hks hys.snd'
  dsimp only [execActiveEntry]; fun_prop

private lemma replicateOptWidth_comp_poly {γ : Type} {encIn : γ ↪ List Bool} {aOf : γ → α}
    (ha : ComputableInPolyTime aOf encIn enc) :
    ComputableInPolyTime (fun x =>
      List.replicate (optWidth (fam.q (enc (aOf x)).length) (fam.m (enc (aOf x)).length)
        (fam.yMax (enc (aOf x)).length) (fam.sMax (enc (aOf x)).length)) false)
      encIn encBits := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  have := size_comp_poly ha fam.yMax_poly; have := size_comp_poly ha fam.sMax_poly
  dsimp only [optWidth]; fun_prop

private lemma execMsgAEntry_comp_poly :
    ComputableInPolyTime
      (fun p : MsgCtx α × ℕ => execMsgAEntry fam.toSpecFamilyData p.1 p.2)
      (encProd (encMsgCtx α enc) encUnary) encBits := by
  obtain ⟨ha, hc, htab, hj⟩ :=
    msgCtx_proj_poly (ComputableInPolyTime.fst (encMsgCtx α enc) encUnary)
  obtain ⟨hq, hm, _, _, _, _, hmt, hwh, hwu⟩ := famParams_comp_poly fam ha
  have hrowA := unpackARow_comp_poly fam ha hc
    (ComputableInPolyTime.unary_div' (ComputableInPolyTime.snd _ _) hq)
  have hmod : ComputableInPolyTime (fun p : MsgCtx α × ℕ => p.2 % fam.q (enc p.1.inp).length)
      (encProd (encMsgCtx α enc) encUnary) encUnary := by fun_prop
  have hys := fam.Q_poly.comp
    (ha.prod (hmod.prod (ComputableInPolyTime.bitsTakeWithInput hrowA hm)))
  have hact := execIsActive_comp_poly fam ha htab hj hys
  have hL := execEllNat_comp_poly fam ha htab hj hys
  dsimp only [execMsgAEntry]
  exact hact.ite (execActiveEntry_comp_poly fam ha hL hys (by fun_prop) (by fun_prop))
    (replicateOptWidth_comp_poly fam ha)

private lemma execWitIdx_comp_poly {γ : Type} {encIn : γ ↪ List Bool}
    {qOf : γ → ℕ} {rowOf : γ → List Bool}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hrow : ComputableInPolyTime rowOf encIn encBits) :
    ComputableInPolyTime (fun x =>
      let iv := min (2 * qOf x) (binaryValue ((rowOf x).take (Nat.clog 2 (qOf x))))
      if iv < qOf x then iv else 0) encIn encUnary := by
  have hkq := ComputableInPolyTime.unary_clog_const 2 |>.comp hq
  have hiv := ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    (by fun_prop : ComputableInPolyTime (fun x => 2 * qOf x) _ encUnary)
    (ComputableInPolyTime.bitsTakeWithInput hrow hkq)
  have hiv' : ComputableInPolyTime (fun x =>
      min (2 * qOf x) (binaryValue ((rowOf x).take (Nat.clog 2 (qOf x))))) encIn encUnary :=
    hiv.of_enc_eq fun x => congrArg encUnary (boundedBinaryValue_eq _ _).symm
  fun_prop

private lemma execEmbedIdxList_comp_poly {γ : Type} {encIn : γ ↪ List Bool}
    {qOf mOf iOf : γ → ℕ} {rOf : γ → List Bool}
    (hq : ComputableInPolyTime qOf encIn encUnary)
    (hm : ComputableInPolyTime mOf encIn encUnary)
    (hi : ComputableInPolyTime iOf encIn encUnary)
    (hr : ComputableInPolyTime rOf encIn encBits) :
    ComputableInPolyTime (fun x => execEmbedIdxList (qOf x) (mOf x) (iOf x) (rOf x))
      encIn encBits := by
  dsimp only [execEmbedIdxList]
  have := binPadEncode_comp_poly ((ComputableInPolyTime.unary_clog_const 2).comp hq) hi
  fun_prop

private lemma unpackBRow_parts_poly {γ : Type} {encIn : γ ↪ List Bool}
    {ctxOf : γ → MsgCtx α} {bOf : γ → ℕ}
    (hctx : ComputableInPolyTime ctxOf encIn (encMsgCtx α enc))
    (hb : ComputableInPolyTime bOf encIn encUnary) :
    let ibOf : γ → ℕ := fun x =>
      let n := (enc (ctxOf x).inp).length
      let row := unpackBRow (fam.q n) (fam.m n) (fam.P n) (ctxOf x).coins (bOf x)
      execModIdx (fam.q n) (row.take (paramKi (fam.q n) (fam.P n)))
    let rbOf : γ → List Bool := fun x =>
      let n := (enc (ctxOf x).inp).length
      let row := unpackBRow (fam.q n) (fam.m n) (fam.P n) (ctxOf x).coins (bOf x)
      (row.drop (paramKi (fam.q n) (fam.P n))).take (fam.m n)
    let ysOf : γ → List Bool × ℕ := fun x => fam.Q ((ctxOf x).inp, ibOf x, rbOf x)
    ComputableInPolyTime ibOf encIn encUnary ∧ ComputableInPolyTime rbOf encIn encBits ∧
      ComputableInPolyTime ysOf encIn (encProd encBits encUnary) := by
  obtain ⟨ha, hc, _, _⟩ := msgCtx_proj_poly hctx
  obtain ⟨hq, hm, _, _, hki, _, _, _, _⟩ := famParams_comp_poly fam ha
  have hrow := unpackBRow_comp_poly fam ha hc hb
  have hib := execModIdx_comp_poly hq (ComputableInPolyTime.bitsTakeWithInput hrow hki)
  have hrb := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hrow hki) hm
  exact ⟨hib, hrb, fam.Q_poly.comp (ha.prod (hib.prod hrb))⟩

private lemma execMsgBEntry_comp_poly :
    ComputableInPolyTime
      (fun p : MsgCtx α × ℕ => execMsgBEntry fam.toSpecFamilyData p.1 p.2)
      (encProd (encMsgCtx α enc) encUnary) encBits := by
  have hctx := ComputableInPolyTime.fst (encMsgCtx α enc) encUnary
  have hb := ComputableInPolyTime.snd (encMsgCtx α enc) encUnary
  obtain ⟨ha, hc, htab, hj⟩ := msgCtx_proj_poly hctx
  obtain ⟨hq, hm, _, _, hki, _, hmt, _, _⟩ := famParams_comp_poly fam ha
  obtain ⟨hib, hrb, hys⟩ := unpackBRow_parts_poly fam hctx hb
  have hrow := unpackBRow_comp_poly fam ha hc hb
  have hact := execIsActive_comp_poly fam ha htab hj hys
  have hL := execEllNat_comp_poly fam ha htab hj hys
  have hskip := ComputableInPolyTime.unary_add' hki hm
  have htakeL := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_add' hL hmt) (ComputableInPolyTime.const 1)
  have hub := toeplitzMulList_comp_poly hL hmt
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hrow hskip) htakeL)
    (execEmbedIdxList_comp_poly hq hm hib hrb)
  have hactE := execActiveEntry_comp_poly fam ha hL hys
    (ComputableInPolyTime.bitsDropWithInput hrow hskip) hub
  dsimp only [execMsgBEntry]
  exact hact.ite hactE (replicateOptWidth_comp_poly fam ha)

private lemma execMsg_comp_poly :
    ComputableInPolyTime (execMsg fam.toSpecFamilyData) (IPGame.encMsgInput enc) encBits := by
  have ha := ComputableInPolyTime.fst enc (encProd encBits (encProd encUnary encBits))
  have hc := (ComputableInPolyTime.snd enc (encProd encBits (encProd encUnary encBits))).fst'
  have hctx := (mkMsgCtx_comp_poly fam).comp (ha.prod hc)
  obtain ⟨hq, _, hP, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  have hsec1 : ComputableInPolyTime (fun (a, c, _, _) =>
      (List.range (fam.P (enc a).length)).flatMap fun t =>
        binPadEncode (Nat.clog 2 (paramNpi (fam.q (enc a).length)
          (fam.P (enc a).length) + 1))
          ((mkMsgCtx fam.toSpecFamilyData (a, c)).piTab.getD t 0))
      (IPGame.encMsgInput enc) encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.unary_range' hP) ?_
    have hctx2 := hctx.comp (ComputableInPolyTime.fst (IPGame.encMsgInput enc) encUnary)
    obtain ⟨ha2, _, htab2, _⟩ := msgCtx_proj_poly hctx2
    obtain ⟨_, _, _, hnpi2, _, _, _, _, _⟩ := famParams_comp_poly fam ha2
    have hnpi2s : ComputableInPolyTime (fun ((a, _, _, _), _) =>
        paramNpi (fam.q (enc a).length) (fam.P (enc a).length) + 1)
        (encProd (IPGame.encMsgInput enc) encUnary) encUnary := by fun_prop
    exact binPadEncode_comp_poly ((ComputableInPolyTime.unary_clog_const 2).comp hnpi2s)
      (ComputableInPolyTime.listGetDWithInput htab2
        (ComputableInPolyTime.snd (IPGame.encMsgInput enc) encUnary) 0)
  have hR : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool =>
      paramR (fam.q (enc x.1).length)) (IPGame.encMsgInput enc) encUnary := by
    dsimp only [paramR]; fun_prop
  have hj2 : ComputableInPolyTime (fun (a, c, _, _) =>
      (mkMsgCtx fam.toSpecFamilyData (a, c)).band)
      (IPGame.encMsgInput enc) encUnary := (msgCtx_proj_poly hctx).2.2.2
  have hsec2 := binPadEncode_comp_poly ((ComputableInPolyTime.unary_clog_const 2).comp hR) hj2
  have hnaM : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool =>
      paramNA (fam.q (enc x.1).length) * fam.q (enc x.1).length)
      (IPGame.encMsgInput enc) encUnary := by dsimp only [paramNA]; fun_prop
  have hnbM : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool =>
      paramNB (fam.q (enc x.1).length)) (IPGame.encMsgInput enc) encUnary := by
    dsimp only [paramNB]; fun_prop
  have hctxPair := (hctx.comp (ComputableInPolyTime.fst (IPGame.encMsgInput enc) encUnary)).prod
    (ComputableInPolyTime.snd (IPGame.encMsgInput enc) encUnary)
  have hsecA := ComputableInPolyTime.flatMapToBitsWithInput
    (f := fun ((a, c, _, _) : α × List Bool × ℕ × List Bool) idx =>
      execMsgAEntry fam.toSpecFamilyData (mkMsgCtx fam.toSpecFamilyData (a, c)) idx)
    (ComputableInPolyTime.unary_range' hnaM) ((execMsgAEntry_comp_poly fam).comp hctxPair)
  have hsecB := ComputableInPolyTime.flatMapToBitsWithInput
    (f := fun ((a, c, _, _) : α × List Bool × ℕ × List Bool) b =>
      execMsgBEntry fam.toSpecFamilyData (mkMsgCtx fam.toSpecFamilyData (a, c)) b)
    (ComputableInPolyTime.unary_range' hnbM) ((execMsgBEntry_comp_poly fam).comp hctxPair)
  have hfn : execMsg fam.toSpecFamilyData = fun (a, c, _, _) =>
      ((List.range (fam.P (enc a).length)).flatMap fun t =>
        binPadEncode (Nat.clog 2 (paramNpi (fam.q (enc a).length)
          (fam.P (enc a).length) + 1))
          ((mkMsgCtx fam.toSpecFamilyData (a, c)).piTab.getD t 0)) ++
      binPadEncode (Nat.clog 2 (paramR (fam.q (enc a).length)))
        (mkMsgCtx fam.toSpecFamilyData (a, c)).band ++
      ((List.range (paramNA (fam.q (enc a).length) * fam.q (enc a).length)).flatMap
        (execMsgAEntry fam.toSpecFamilyData (mkMsgCtx fam.toSpecFamilyData (a, c)))) ++
      ((List.range (paramNB (fam.q (enc a).length))).flatMap
        (execMsgBEntry fam.toSpecFamilyData (mkMsgCtx fam.toSpecFamilyData (a, c)))) :=
    funext fun ⟨_, _, _, _⟩ => rfl
  rw [hfn]
  exact ((hsec1.bitsAppend hsec2).bitsAppend hsecA).bitsAppend hsecB

/-- Decoder context bundling the parsed message-1 context and the sliced message-2 bitstring. -/
private structure DecCtx (α : Type) where
  /-- Parsed message-1 context (`inp`, `coins`, `piTab`, `band`). -/
  msgCtx : MsgCtx α
  /-- Verifier message-2 suffix after dropping the message-1 prefix. -/
  msg2 : List Bool

/-- Bit-for-bit encoding of `DecCtx α` matching `encProd (encMsgCtx α enc) encBits`: framed
`encMsgCtx α enc` `msgCtx` followed by `encBits` `msg2`. -/
private enc_structure encDecCtx (α : Type) (enc : α ↪ List Bool) : DecCtx α where
  msgCtx : (encMsgCtx α enc),
  msg2 : encBits

/-- Decoder context paired with a unary trial index `a'` for `execScoreA` and `execTildeABit`. -/
private structure DecIdx (α : Type) where
  /-- Decoder context (`msgCtx`, `msg2`). -/
  decCtx : DecCtx α
  /-- Outer trial index `a'` (unary `encUnary`). -/
  trial : ℕ

/-- Bit-for-bit encoding of `DecIdx α` matching `encProd (encDecCtx α enc) encUnary`: framed
`encDecCtx α enc` `decCtx` followed by unary `trial`. -/
private enc_structure encDecIdx (α : Type) (enc : α ↪ List Bool) : DecIdx α where
  decCtx : (encDecCtx α enc),
  trial : encUnary

private lemma execTildeABit_comp_poly :
    ComputableInPolyTime
      (fun p : DecIdx α × ℕ =>
        execTildeABit fam.toSpecFamilyData p.1.decCtx.msgCtx p.1.decCtx.msg2 p.1.trial p.2)
      (encProd (encDecIdx α enc) encUnary) encBool := by
  have hp1 := ComputableInPolyTime.fst (encDecIdx α enc) encUnary
  have hdec := encDecIdx_decCtx_polyTime α enc hp1
  have ha' := encDecIdx_trial_polyTime α enc hp1
  have hi := ComputableInPolyTime.snd (encDecIdx α enc) encUnary
  have hm2 := encDecCtx_msg2_polyTime α enc hdec
  obtain ⟨ha, hc, htab, hj⟩ := msgCtx_proj_poly (encDecCtx_msgCtx_polyTime α enc hdec)
  obtain ⟨hq, hm, _, _, _, _, hmt, hwh, hwu⟩ := famParams_comp_poly fam ha
  have hkq := ComputableInPolyTime.unary_clog_const 2 |>.comp hq
  have hrowA := unpackARow_comp_poly fam ha hc ha'
  have hys := fam.Q_poly.comp (ha.prod (hi.prod (ComputableInPolyTime.bitsTakeWithInput hrowA hm)))
  have hact := execIsActive_comp_poly fam ha htab hj hys
  have hL := execEllNat_comp_poly fam ha htab hj hys
  have hwIdx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha' hq) hi
  have hna : ComputableInPolyTime (fun p : DecIdx α × ℕ =>
      paramNA (fam.q (enc p.1.decCtx.msgCtx.inp).length) *
        fam.q (enc p.1.decCtx.msgCtx.inp).length)
      (encProd (encDecIdx α enc) encUnary) encUnary := by
    dsimp only [paramNA]; fun_prop
  have hwitRow := ComputableInPolyTime.bitsRowWithInput (ComputableInPolyTime.unary_add' hkq hm)
    hwIdx (ComputableInPolyTime.bitsDropWithInput hm2 hna)
  have hiWit := execWitIdx_comp_poly hq hwitRow
  have hrWit := ComputableInPolyTime.bitsDropWithInput hwitRow hkq
  have hrowHU := ComputableInPolyTime.bitsRowWithInput (ComputableInPolyTime.unary_add' hwh hwu) hi
    (ComputableInPolyTime.bitsDropWithInput hrowA hm)
  have huWit := toeplitzMulList_comp_poly hL hmt
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsTakeWithInput hrowHU hwh)
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_add' hL hmt)
        (ComputableInPolyTime.const 1)))
    (execEmbedIdxList_comp_poly hq hm hiWit hrWit)
  dsimp only [execTildeABit]
  have haHat := ComputableInPolyTime.bitsGetDWithInput hm2 hwIdx false
  have heqQ := ComputableInPolyTime.decide_eq' (fam.Q_poly.comp (ha.prod (hiWit.prod hrWit))) hys
  have heqU := ComputableInPolyTime.decide_eq' huWit
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hrowHU hwh) hL)
  exact hact.ite (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (haHat.prod heqQ)).prod heqU))
    (fam.smallAns_poly.comp (ha.prod hys))

private lemma execScoreA_comp_poly :
    ComputableInPolyTime
      (fun p : DecIdx α => execScoreA fam.toSpecFamilyData p.decCtx.msgCtx p.decCtx.msg2 p.trial)
      (encDecIdx α enc) encUnary := by
  have hdec := encDecIdx_decCtx_polyTime α enc ComputableInPolyTime.id'
  have ha' := encDecIdx_trial_polyTime α enc ComputableInPolyTime.id'
  obtain ⟨ha, hc, _, _⟩ := msgCtx_proj_poly (encDecCtx_msgCtx_polyTime α enc hdec)
  obtain ⟨hq, hm, _, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  have hrA := ComputableInPolyTime.bitsTakeWithInput (unpackARow_comp_poly fam ha hc ha') hm
  have haVec : ComputableInPolyTime (fun p : DecIdx α =>
      (List.range (fam.q (enc p.decCtx.msgCtx.inp).length)).map
        (execTildeABit fam.toSpecFamilyData p.decCtx.msgCtx p.decCtx.msg2 p.trial))
      (encDecIdx α enc) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.unary_range' hq)
      (execTildeABit_comp_poly fam)
  have hF := fam.F_poly.comp (ha.prod (hrA.prod haVec))
  have hcnt := ComputableInPolyTime.bitsCountWithInput haVec (ComputableInPolyTime.const true)
  dsimp only [execScoreA]
  fun_prop

private lemma execZB_comp_poly :
    ComputableInPolyTime
      (fun p : DecCtx α × ℕ => execZB fam.toSpecFamilyData p.1.msgCtx p.1.msg2 p.2)
      (encProd (encDecCtx α enc) encUnary) encBool := by
  have hdec := ComputableInPolyTime.fst (encDecCtx α enc) encUnary
  have hb := ComputableInPolyTime.snd (encDecCtx α enc) encUnary
  have hm2 := encDecCtx_msg2_polyTime α enc hdec
  have hmsg := encDecCtx_msgCtx_polyTime α enc hdec
  obtain ⟨ha, _, htab, hj⟩ := msgCtx_proj_poly hmsg
  obtain ⟨hq, hm, _, _, _, _, _, _, _⟩ := famParams_comp_poly fam ha
  obtain ⟨hib, hrb, hys⟩ := unpackBRow_parts_poly fam hmsg hb
  have hkq := ComputableInPolyTime.unary_clog_const 2 |>.comp hq
  have hact := execIsActive_comp_poly fam ha htab hj hys
  dsimp only [execZB]
  exact hact.ite (by
    have hna1 : ComputableInPolyTime (fun p : DecCtx α × ℕ =>
        paramNA (fam.q (enc p.1.msgCtx.inp).length) * fam.q (enc p.1.msgCtx.inp).length)
        (encProd (encDecCtx α enc) encUnary) encUnary := by dsimp only [paramNA]; fun_prop
    have hna2 : ComputableInPolyTime (fun p : DecCtx α × ℕ =>
        paramNA (fam.q (enc p.1.msgCtx.inp).length) * fam.q (enc p.1.msgCtx.inp).length *
          (Nat.clog 2 (fam.q (enc p.1.msgCtx.inp).length) + fam.m (enc p.1.msgCtx.inp).length))
        (encProd (encDecCtx α enc) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul' hna1 (ComputableInPolyTime.unary_add' hkq hm)
    have hbRow := ComputableInPolyTime.bitsRowWithInput
      (ComputableInPolyTime.unary_add' hkq hm) hb
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.bitsDropWithInput hm2 hna1)
        hna2)
    have hiG := execWitIdx_comp_poly hq hbRow
    have hrG := ComputableInPolyTime.bitsDropWithInput hbRow hkq
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_eq' hiG hib).prod (ComputableInPolyTime.decide_eq' hrG hrb)))
    (ComputableInPolyTime.bool_not.comp (fam.smallAns_poly.comp (ha.prod hys)))

private lemma execMuA_aux {γ : Type} {encIn : γ ↪ List Bool}
    {par : γ → DecCtx α} {bound : γ → ℕ}
    (hpar : ComputableInPolyTime par encIn (encDecCtx α enc))
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime (fun x =>
      (List.range (bound x)).foldl (fun acc a' =>
        acc + execScoreA fam.toSpecFamilyData (par x).msgCtx (par x).msg2 a') 0)
      encIn encUnary := by
  have h1 := ComputableInPolyTime.fst (encProd (encDecCtx α enc) encUnary) encUnary
  have h2 := ComputableInPolyTime.snd (encProd (encDecCtx α enc) encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun ((d, acc), a') => acc + execScoreA fam.toSpecFamilyData d.msgCtx d.msg2 a')
      (encProd (encProd (encDecCtx α enc) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' h1.snd'
      ((execScoreA_comp_poly fam).comp (encDecIdx_mk_polyTime α enc h1.fst' h2))
  have ha : ComputableInPolyTime (fun x => (par x).msgCtx.inp) encIn enc := by
    have := encDecCtx_msgCtx_polyTime α enc hpar; fun_prop
  have hq := size_comp_poly ha fam.q_poly
  have hgr : PolyBounded (fun x => (encIn x).length)
      (fun x => fam.q (enc (par x).msgCtx.inp).length + 1) :=
    (ComputableInPolyTime.unary_add' hq (ComputableInPolyTime.const 1)).polyBounded
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary)
    (step := fun (p : DecCtx α) acc a' => acc + execScoreA fam.toSpecFamilyData p.msgCtx p.msg2 a')
    hpar (ComputableInPolyTime.unary_range' hbound) (ComputableInPolyTime.const 0) hstep hgr ?_
  intro x state a' _
  simp only [encUnary_apply, List.length_replicate]; dsimp only [execScoreA]
  have hc := List.count_le_length (a := true) (l := (List.range
    (fam.q (enc (par x).msgCtx.inp).length)).map (execTildeABit fam.toSpecFamilyData (par x).msgCtx
      (par x).msg2 a'))
  simp only [List.length_map, List.length_range] at hc
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add (Bool.toNat_le _) hc) state) ?_
  rw [Nat.add_comm 1]

private lemma execDec_comp_poly {msg1Bnd : ℕ → ℕ}
    (hmsg1Bnd : ComputableInPolyTime msg1Bnd encUnary encUnary) :
    ComputableInPolyTime (execDec fam.toSpecFamilyData msg1Bnd)
      (IPGame.encDecInput enc) encBool := by
  have ha := ComputableInPolyTime.fst enc (encProd encBits encBits)
  have hpair := ComputableInPolyTime.snd enc (encProd encBits encBits)
  have hdec : ComputableInPolyTime
      (fun (a, c, m) =>
        (⟨mkMsgCtx fam.toSpecFamilyData (a, c), m.drop (msg1Bnd (enc a).length)⟩ : DecCtx α))
      (IPGame.encDecInput enc) (encDecCtx α enc) :=
    encDecCtx_mk_polyTime α enc ((mkMsgCtx_comp_poly fam).comp (ha.prod hpair.fst'))
      (ComputableInPolyTime.bitsDropWithInput hpair.snd' (size_comp_poly ha hmsg1Bnd))
  have hq := size_comp_poly ha fam.q_poly
  have hna : ComputableInPolyTime (fun x => paramNA (fam.q (enc x.1).length))
      (IPGame.encDecInput enc) encUnary := by dsimp only [paramNA]; fun_prop
  have hnb : ComputableInPolyTime (fun x => paramNB (fam.q (enc x.1).length))
      (IPGame.encDecInput enc) encUnary := by dsimp only [paramNB]; fun_prop
  have hmuA := execMuA_aux fam hdec hna
  have hmuB := ComputableInPolyTime.countPWith (encA := encUnary) (encL := encList encUnary)
    (execZB_comp_poly fam) hdec (ComputableInPolyTime.unary_range' hnb)
  have hLeft : ComputableInPolyTime (fun x : α × List Bool × List Bool =>
      paramNA (fam.q (enc x.1).length) * paramNB (fam.q (enc x.1).length) +
        2 * fam.q (enc x.1).length * paramNA (fam.q (enc x.1).length) *
          paramNB (fam.q (enc x.1).length))
      (IPGame.encDecInput enc) encUnary := by fun_prop
  have hRight := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hnb) hmuA)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hq) hna) hmuB)
  have hfn : execDec fam.toSpecFamilyData msg1Bnd = fun (a, c, m) =>
      decide (paramNA (fam.q (enc a).length) * paramNB (fam.q (enc a).length) +
          2 * fam.q (enc a).length * paramNA (fam.q (enc a).length) *
            paramNB (fam.q (enc a).length) ≤
        2 * paramNB (fam.q (enc a).length) *
          (List.range (paramNA (fam.q (enc a).length))).foldl
            (fun acc a' => acc + execScoreA fam.toSpecFamilyData (mkMsgCtx fam.toSpecFamilyData
              (a, c)) (m.drop (msg1Bnd (enc a).length)) a') 0 +
        2 * fam.q (enc a).length * paramNA (fam.q (enc a).length) *
          (List.range (paramNB (fam.q (enc a).length))).countP
            (execZB fam.toSpecFamilyData (mkMsgCtx fam.toSpecFamilyData (a, c))
              (m.drop (msg1Bnd (enc a).length)))) :=
    funext fun ⟨_, _, _⟩ => rfl
  rw [hfn]
  exact ComputableInPolyTime.unary_le' hLeft hRight

end PolyTimeCerts

/-! ### Main `AM` and `AM ∩ coAM` collapse theorems -/

private lemma exists_poly_upper {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n := by
  obtain ⟨p, hp⟩ := hf.polyBounded_length.exists_polynomial
  exact ⟨p, fun n => by simpa [encUnary_apply] using hp n⟩

private lemma sound_run_eq {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (Pbits : ℕ → List Bool → List Bool)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (w : BitString (ρ.eval (enc a).length)) :
    let spec := fam.spec a
    let Ymax := fam.yMax (enc a).length; let Smax := fam.sMax (enc a).length
    let Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m := fun m1 =>
      deserializeMsg2 spec.q spec.m spec.hq (List.ofFn (BitString.ofList (p2.eval (enc a).length)
        (Pbits 1 (List.ofFn (BitString.ofList (p1.eval (enc a).length)
          (serializeMsg1 spec Ymax Smax m1))))))
    execDec fam.toSpecFamilyData p1.eval (a, List.ofFn w,
      IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
        Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) =
    verifierAccepts spec (unpackCoins spec.q spec.m spec.P (List.ofFn w))
      (Pstar (msg1OfCoins spec (unpackCoins spec.q spec.m spec.P (List.ofFn w)))) := by
  intro spec Ymax Smax Pstar
  set c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
  set m1 := List.ofFn (BitString.ofList (p1.eval (enc a).length)
    (execMsg fam.toSpecFamilyData (a, List.ofFn w, 0, [])))
  set m2 := List.ofFn (BitString.ofList (p2.eval (enc a).length) (Pbits 1 ([] ++ m1)))
  rw [show evalShape [(.verifier, p1), (.prover, p2)] (enc a).length =
      [(.verifier, p1.eval (enc a).length), (.prover, p2.eval (enc a).length)] from rfl,
    show IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p)) Pbits
      [(.verifier, p1.eval (enc a).length), (.prover, p2.eval (enc a).length)] 0 [] =
      m1 ++ m2 ++ [] from by simp [IPGame.run, m1, m2], List.append_nil]
  rw [execDec_eq_verifierAccepts fam.toSpecFamilyData p1.eval a hρ w m1 m2 (by simp [m1])]
  have hmsg1 := execMsg_eq_serializeMsg1 fam.toSpecFamilyData a hρ w 0 []
  have hm1_eq : m1 = List.ofFn (BitString.ofList (p1.eval (enc a).length)
      (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c))) := by
    dsimp only [m1, PolyTimeSpecFamily.spec, spec, Ymax, Smax, c] at hmsg1 ⊢; rw [hmsg1]
  dsimp only [Pstar, m2]; rw [← hm1_eq, List.nil_append]; rfl

private lemma complete_run_eq {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (hp1 : msg1Len (fam.spec a).q (fam.spec a).m (fam.spec a).P
      (fam.yMax (enc a).length) (fam.sMax (enc a).length) ≤ p1.eval (enc a).length)
    (hp2 : msg2Len (fam.spec a).q (fam.spec a).m ≤ p2.eval (enc a).length)
    (w : BitString (ρ.eval (enc a).length)) :
    let spec := fam.spec a
    let Ymax := fam.yMax (enc a).length; let Smax := fam.sMax (enc a).length
    let Pbits : ℕ → List Bool → List Bool := fun _ m1Bits =>
      serializeMsg2 spec.q spec.m spec.hq
        (honestProver spec (deserializeMsg1 spec Ymax Smax m1Bits))
    execDec fam.toSpecFamilyData p1.eval (a, List.ofFn w,
      IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
        Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) =
    verifierAccepts spec (unpackCoins spec.q spec.m spec.P (List.ofFn w))
      (honestProver spec (msg1OfCoins spec (unpackCoins spec.q spec.m spec.P (List.ofFn w)))) := by
  intro spec Ymax Smax Pbits
  have hY : ∀ i r, (spec.Q i r).1.length ≤ Ymax := fam.Q_y_len_le a
  have hS : ∀ i r, (spec.Q i r).2 ≤ Smax := fam.Q_s_le a
  set c := unpackCoins spec.q spec.m spec.P (List.ofFn w)
  rw [sound_run_eq fam p1 p2 ρ a Pbits hρ w]
  obtain ⟨pad1, hpad1⟩ := ofFn_ofList_prefix_pad (msg1Len spec.q spec.m spec.P Ymax Smax)
    (p1.eval (enc a).length) (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c))
    (length_serializeMsg1 spec hY hS c) hp1
  have hdes1 : deserializeMsg1 spec Ymax Smax (List.ofFn (BitString.ofList (p1.eval (enc a).length)
      (serializeMsg1 spec Ymax Smax (msg1OfCoins spec c)))) = msg1OfCoins spec c := by
    rw [hpad1]; exact deserializeMsg1_serializeMsg1 spec hY hS c pad1
  set m2H := honestProver spec (msg1OfCoins spec c)
  obtain ⟨pad2, hpad2⟩ := ofFn_ofList_prefix_pad (msg2Len spec.q spec.m)
    (p2.eval (enc a).length) (serializeMsg2 spec.q spec.m spec.hq m2H)
    (length_serializeMsg2 spec.hq m2H) hp2
  dsimp only [Pbits]
  rw [hdes1, hpad2, deserializeMsg2_serializeMsg2]

private lemma card_filter_execDec_eq {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (Pbits : ℕ → List Bool → List Bool)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length) :
    let spec := fam.spec a
    let Ymax := fam.yMax (enc a).length; let Smax := fam.sMax (enc a).length
    let Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m := fun m1 =>
      deserializeMsg2 spec.q spec.m spec.hq (List.ofFn (BitString.ofList (p2.eval (enc a).length)
        (Pbits 1 (List.ofFn (BitString.ofList (p1.eval (enc a).length)
          (serializeMsg1 spec Ymax Smax m1))))))
    #{w : BitString (ρ.eval (enc a).length) | execDec fam.toSpecFamilyData p1.eval
        (a, List.ofFn w, IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
          Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) = true} =
      2 ^ (ρ.eval (enc a).length - coinLen spec.q spec.m spec.P) *
        #{c : Coins spec.q spec.m spec.P |
          verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true} := by
  intro spec Ymax Smax Pstar
  have hrun := sound_run_eq fam p1 p2 ρ a Pbits hρ
  rw [← card_filter_unpackCoins hρ fun c => verifierAccepts spec c (Pstar (msg1OfCoins spec c))]
  exact Finset.card_bij (fun w _ => w) (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rwa [← hrun w])
    (fun _ _ _ _ h => h) (fun w hw => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; rwa [hrun w]⟩, rfl⟩)

private lemma two_pow_coinLen_split {q m P ρ : ℕ} (hρ : coinLen q m P ≤ ρ) :
    2 ^ ρ = 2 ^ (ρ - coinLen q m P) * 2 ^ coinLen q m P := by
  rw [← pow_add, Nat.sub_add_cancel hρ]

private lemma polyTimeSpecFamily_complete_count {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (hp1 : msg1Len (fam.spec a).q (fam.spec a).m (fam.spec a).P
      (fam.yMax (enc a).length) (fam.sMax (enc a).length) ≤ p1.eval (enc a).length)
    (hp2 : msg2Len (fam.spec a).q (fam.spec a).m ≤ p2.eval (enc a).length)
    (hGood : ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
        PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
      ∀ jCoin : BitString (paramKj (fam.spec a).q),
        let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
        GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
          ∃ O : GoodOracleAt (fam.spec a) piCoins j,
            (2 / 3 : ℝ) ≤ ((∑ r : BitString (fam.spec a).m,
              ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ (fam.spec a).m) :
    ∃ Pbits : ℕ → List Bool → List Bool, 2 * 2 ^ ρ.eval (enc a).length ≤
      3 * #{w : BitString (ρ.eval (enc a).length) | execDec fam.toSpecFamilyData p1.eval
        (a, List.ofFn w, IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
          Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) = true} := by
  set n := (enc a).length; set spec := fam.spec a
  set Ymax := fam.yMax n; set Smax := fam.sMax n
  let Pbits : ℕ → List Bool → List Bool := fun _ m1Bits =>
    serializeMsg2 spec.q spec.m spec.hq (honestProver spec (deserializeMsg1 spec Ymax Smax m1Bits))
  refine ⟨Pbits, ?_⟩
  have hrun := complete_run_eq fam p1 p2 ρ a hρ hp1 hp2
  have hcard : #{w : BitString (ρ.eval n) | execDec fam.toSpecFamilyData p1.eval (a, List.ofFn w,
        IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p)) Pbits
          (evalShape [(.verifier, p1), (.prover, p2)] n) 0 []) = true} =
      2 ^ (ρ.eval n - coinLen spec.q spec.m spec.P) *
        #{c : Coins spec.q spec.m spec.P |
          verifierAccepts spec c (honestProver spec (msg1OfCoins spec c)) = true} := by
    rw [← card_filter_unpackCoins hρ fun c =>
        verifierAccepts spec c (honestProver spec (msg1OfCoins spec c))]
    exact Finset.card_bij (fun w _ => w) (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rwa [← hrun w])
      (fun _ _ _ _ h => h) (fun w hw => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; rwa [hrun w]⟩, rfl⟩)
  have hcomp := completeness_acceptCount_ge spec hGood
  rw [card_coins_eq_two_pow] at hcomp
  rw [hcard, two_pow_coinLen_split hρ]
  simpa only [mul_left_comm] using
    Nat.mul_le_mul_left (2 ^ (ρ.eval n - coinLen spec.q spec.m spec.P)) hcomp

private lemma polyTimeSpecFamily_sound_count {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (p1 p2 ρ : Polynomial ℕ) (a : α)
    (hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval (enc a).length)
    (hBad : ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
        PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
      ∀ jCoin : BitString (paramKj (fam.spec a).q),
        let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
        GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
          ∃ O : GoodOracleAt (fam.spec a) piCoins j,
            ((∑ r : BitString (fam.spec a).m,
              ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
              (2 : ℝ) ^ (fam.spec a).m ≤ 1 / 3) :
    ∀ Pbits : ℕ → List Bool → List Bool, 3 *
      #{w : BitString (ρ.eval (enc a).length) | execDec fam.toSpecFamilyData p1.eval
        (a, List.ofFn w, IPGame.run (fun j p => execMsg fam.toSpecFamilyData (a, List.ofFn w, j, p))
          Pbits (evalShape [(.verifier, p1), (.prover, p2)] (enc a).length) 0 []) = true} ≤
      2 ^ ρ.eval (enc a).length := by
  intro Pbits
  set n := (enc a).length; set spec := fam.spec a
  let Pstar : Msg1 spec.q spec.m spec.P → Msg2 spec.q spec.m := fun m1 =>
    deserializeMsg2 spec.q spec.m spec.hq (List.ofFn (BitString.ofList (p2.eval n)
      (Pbits 1 (List.ofFn (BitString.ofList (p1.eval n)
        (serializeMsg1 spec (fam.yMax n) (fam.sMax n) m1))))))
  have hcard := card_filter_execDec_eq fam p1 p2 ρ a Pbits hρ
  change _ = 2 ^ (ρ.eval n - coinLen spec.q spec.m spec.P) *
    #{c : Coins spec.q spec.m spec.P | verifierAccepts spec c (Pstar (msg1OfCoins spec c)) = true}
    at hcard
  have hsnd := soundness_acceptCount_le spec hBad Pstar
  rw [card_coins_eq_two_pow] at hsnd
  rw [hcard, two_pow_coinLen_split hρ]
  simpa only [mul_left_comm] using
    Nat.mul_le_mul_left (2 ^ (ρ.eval n - coinLen spec.q spec.m spec.P)) hsnd

/-- If a polynomial-time specification family admits valid `GoodOracleAt` witnesses with
`BPP_∥` acceptance probability `≥ 2 / 3` on members `a ∈ L` and `≤ 1 / 3` on non-members `a ∉ L`,
then `L ∈ AM enc`. -/
theorem mem_AM_of_polyTimeSpecFamily {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (fam : PolyTimeSpecFamily enc)
    (hYes : ∀ a ∈ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              (2 / 3 : ℝ) ≤ ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m)
    (hNo : ∀ a ∉ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m ≤ 1 / 3) :
    L ∈ AM enc := by
  obtain ⟨qB, hqB⟩ := exists_poly_upper fam.q_poly
  obtain ⟨mB, hmB⟩ := exists_poly_upper fam.m_poly
  obtain ⟨PB, hPB⟩ := exists_poly_upper fam.P_poly
  obtain ⟨yB, hyB⟩ := exists_poly_upper fam.yMax_poly
  obtain ⟨sB, hsB⟩ := exists_poly_upper fam.sMax_poly
  let p1 := msg1Poly qB mB PB yB sB
  let p2 := msg2Poly qB mB
  let ρ := coinPoly qB mB PB
  have hIP : L ∈ IPk enc 2 := by
    refine ⟨[(.verifier, p1), (.prover, p2)], ρ, execMsg fam.toSpecFamilyData,
      execDec fam.toSpecFamilyData p1.eval, rfl, execMsg_comp_poly fam,
      execDec_comp_poly fam (ComputableInPolyTime.unary_eval p1), ?_⟩
    rw [isIPGameVerifier_iff_provers]
    intro a
    set n := (enc a).length
    have hρ : coinLen (fam.spec a).q (fam.spec a).m (fam.spec a).P ≤ ρ.eval n :=
      coinLen_le_eval_of_le (hqB n) (hmB n) (hPB n)
    have hp1 : msg1Len (fam.spec a).q (fam.spec a).m (fam.spec a).P
        (fam.yMax n) (fam.sMax n) ≤ p1.eval n :=
      msg1Len_le_eval_of_le (hqB n) (hmB n) (hPB n) (hyB n) (hsB n)
    have hp2 : msg2Len (fam.spec a).q (fam.spec a).m ≤ p2.eval n :=
      msg2Len_le_eval_of_le (hqB n) (hmB n)
    exact ⟨fun ha => polyTimeSpecFamily_complete_count fam p1 p2 ρ a hρ hp1 hp2 (hYes a ha),
      fun ha => polyTimeSpecFamily_sound_count fam p1 p2 ρ a hρ (hNo a ha)⟩
  rwa [IPk_eq_AM (by decide : 2 ≤ 2)] at hIP

private lemma compl_prob_eq_one_sub {q m : ℕ} (F : BitString m → (Fin q → Bool) → Bool)
    (ans : BitString m → Fin q → Bool) :
    ((∑ r : BitString m, (!(F r (ans r))).toNat : ℕ) : ℝ) / (2 : ℝ) ^ m =
      1 - ((∑ r : BitString m, (F r (ans r)).toNat : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have hnat : ∑ r : BitString m, (!(F r (ans r))).toNat +
      ∑ r : BitString m, (F r (ans r)).toNat = 2 ^ m := by
    rw [← Finset.sum_add_distrib]
    calc ∑ r : BitString m, ((!(F r (ans r))).toNat + (F r (ans r)).toNat)
        = ∑ _r : BitString m, 1 := Finset.sum_congr rfl fun r _ => by cases F r (ans r) <;> decide
      _ = 2 ^ m := by simp
  have hreal : ((∑ r : BitString m, (!(F r (ans r))).toNat : ℕ) : ℝ) +
      ((∑ r : BitString m, (F r (ans r)).toNat : ℕ) : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  field_simp; linarith

private lemma prob_compl_spec {α : Type} {enc : α ↪ List Bool}
    (fam : PolyTimeSpecFamily enc) (a : α) (oracle : List Bool × ℕ → Bool) :
    ((∑ r : BitString (fam.compl.spec a).m, ((fam.compl.spec a).F r
      (fun i => oracle ((fam.compl.spec a).Q i r))).toNat : ℕ) : ℝ) /
      (2 : ℝ) ^ (fam.compl.spec a).m =
    1 - ((∑ r : BitString (fam.spec a).m, ((fam.spec a).F r
      (fun i => oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
      (2 : ℝ) ^ (fam.spec a).m :=
  compl_prob_eq_one_sub (fam.spec a).F (fun r i => oracle ((fam.spec a).Q i r))

/-- Simultaneous `AM ∩ coAM` collapse: if every `a ∈ L` satisfies the `≥ 2/3` good-oracle witness
condition and every `a ∉ L` satisfies the `≤ 1/3` good-oracle witness condition, then
`L ∈ AM enc ∩ coAM enc`. -/
theorem mem_AM_inter_coAM_of_polyTimeSpecFamily {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (fam : PolyTimeSpecFamily enc)
    (hYes : ∀ a ∈ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              (2 / 3 : ℝ) ≤ ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m)
    (hNo : ∀ a ∉ L,
      ∀ piCoins : Fin (paramNpi (fam.spec a).q (fam.spec a).P) →
          PiTrialCoins (fam.spec a).q (fam.spec a).m (fam.spec a).P,
        ∀ jCoin : BitString (paramKj (fam.spec a).q),
          let j := modIdx (paramR_pos (fam.spec a).hq) jCoin
          GoodPi (fam.spec a) piCoins → GoodMid (fam.spec a) (piHatNum (fam.spec a) piCoins) j →
            ∃ O : GoodOracleAt (fam.spec a) piCoins j,
              ((∑ r : BitString (fam.spec a).m,
                ((fam.spec a).F r (fun i => O.oracle ((fam.spec a).Q i r))).toNat : ℕ) : ℝ) /
                (2 : ℝ) ^ (fam.spec a).m ≤ 1 / 3) :
    L ∈ AM enc ∩ coAM enc := by
  refine ⟨mem_AM_of_polyTimeSpecFamily fam hYes hNo, ?_⟩
  change Lᶜ ∈ AM enc
  refine mem_AM_of_polyTimeSpecFamily fam.compl ?_ ?_
  · intro a ha piCoins jCoin j hpi hmid
    obtain ⟨O, hO⟩ := hNo a ha piCoins jCoin hpi hmid
    let O' : GoodOracleAt (fam.compl.spec a) piCoins j :=
      ⟨O.oracle, O.nonActive_eq, O.heavy_eq_true, O.counting_lt⟩
    refine ⟨O', ?_⟩
    dsimp only [O']
    rw [prob_compl_spec]; linarith
  · intro a ha piCoins jCoin j hpi hmid
    obtain ⟨O, hO⟩ := hYes a (by simpa using ha) piCoins jCoin hpi hmid
    let O' : GoodOracleAt (fam.compl.spec a) piCoins j :=
      ⟨O.oracle, O.nonActive_eq, O.heavy_eq_true, O.counting_lt⟩
    refine ⟨O', ?_⟩
    dsimp only [O']
    rw [prob_compl_spec]; linarith

end Cslib.Complexity.PrivateCoinCollapse
