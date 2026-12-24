/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Internal.DotBinDag
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Params
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Syntactic DAG and Parameter Certificates for Fixed-Point `QIP(3)` MMWU

Internal Turing-machine-level module imported privately by
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Space`. It provides
polynomial-space parameter synthesis and polynomial growth bounds for the fixed-point `QIP(3)` MMWU
parameters, together with the syntactic 25-tag MMWU job DAG, its validity, level-decrease, and
encoded-length bounds, and polynomial-space certificates for every oracle-independent transition.

## Main definitions

* `Cslib.Quantum.FixedPointMMWU.Internal.SolverParams`,
  `Cslib.Quantum.FixedPointMMWU.Internal.mkSolverParams`: precomputed per-instance solver
  parameters.
* `Cslib.Quantum.FixedPointMMWU.Internal.JobTag`, `Cslib.Quantum.FixedPointMMWU.Internal.Job`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobMode`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobLevel`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobValid`: syntactic node descriptors, topological
  levels, and in-bounds predicate for the fixed-point MMWU evaluation DAG.

## Main results

* `Cslib.Quantum.FixedPointMMWU.Internal.polyTime_qip3FpPrecision`,
  `Cslib.Quantum.FixedPointMMWU.Internal.polyBounded_all_params`,
  `Cslib.Quantum.FixedPointMMWU.Internal.polySpace_mkSolverParams`: polynomial-time /
  polynomial-space computability and polynomial growth bounds for the MMWU parameters.
* `Cslib.Quantum.FixedPointMMWU.Internal.jobLevel_le_max`,
  `Cslib.Quantum.FixedPointMMWU.Internal.job_length_le`,
  `Cslib.Quantum.FixedPointMMWU.Internal.mmwu_bin_valid_level`,
  `Cslib.Quantum.FixedPointMMWU.Internal.mmwu_dot_valid_level`: structural invariants of the DAG.
* `Cslib.Quantum.FixedPointMMWU.Internal.jobMode_ps`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobBinQ1_ps`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobBinQ2_ps`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobBinFinish_ps`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobDotLen_ps`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobDotQ_ps`,
  `Cslib.Quantum.FixedPointMMWU.Internal.jobDotDiv_ps`: polynomial-space transition certificates.
-/

public section

namespace Cslib.Quantum.FixedPointMMWU.Internal

open Turing.MultiTapeTM
open Cslib.Matrix.GaussianDyadic

/-! ### Solver Parameters: Polynomial-Space Computability and Value Bounds -/

section Params

open ComputableInPolyTime

/-- Precomputed per-instance parameters for the fixed-point MMWU evaluation DAG. -/
structure SolverParams where
  /-- Private-register dimension. -/
  dV : ℕ
  /-- Message-register dimension. -/
  dM : ℕ
  /-- Initial private-register index. -/
  v0 : ℕ
  /-- MMWU round horizon `T`. -/
  rounds : ℕ
  /-- Taylor truncation order `K`. -/
  expOrder : ℕ
  /-- Newton–Schulz iteration count `m'`. -/
  signIters : ℕ
  /-- Fixed-point scale `2 ^ p`. -/
  twoP : ℕ
  /-- Contraction scale `2 ^ sShr`. -/
  twoShr : ℕ
  /-- Numerator of step size `ε = (c - s)² / 2048`. -/
  epsNum : ℤ
  /-- Denominator of step size `ε = (c - s)² / 2048`. -/
  epsDen : ℕ
  /-- Acceptance threshold `(c + s) / 2 + (c - s)² / 256`. -/
  thrAcc : ℚ
  /-- Trace-distance threshold `(c - s)² / 128`. -/
  thrTr : ℚ

/-- Binary structure encoding of `SolverParams`. -/
enc_structure encSolverParams : SolverParams where
  dV : encNat, dM : encNat, v0 : encNat, rounds : encNat, expOrder : encNat, signIters : encNat,
  twoP : encNat, twoShr : encNat, epsNum : encIntBin, epsDen : encNat,
  thrAcc : encRat, thrTr : encRat

/-- Build `SolverParams` from dimensions `dV, dM`, initial state `v0`, and thresholds `c, s`. -/
@[expose] def mkSolverParams (dV dM v0 : ℕ) (c s : ℚ) : SolverParams :=
  let eps : ℚ := (c - s) ^ 2 / 2048
  { dV := dV
    dM := dM
    v0 := v0
    rounds := qip3FpRounds (Fin dV) (Fin dM) c s
    expOrder := qip3FpExpOrder (Fin dV) (Fin dM) c s
    signIters := qip3FpSignIters (Fin dV) c s
    twoP := 2 ^ qip3FpPrecision (Fin dV) (Fin dM) c s
    twoShr := 2 ^ qip3FpShrinkBits c s
    epsNum := eps.num
    epsDen := eps.den
    thrAcc := (c + s) / 2 + (c - s) ^ 2 / 256
    thrTr := (c - s) ^ 2 / 128 }

private structure ParamInput where
  dV : ℕ
  dM : ℕ
  c : ℚ
  s : ℚ

private enc_structure encParamInput : ParamInput where
  dV : encNat, dM : encNat, c : encRat, s : encRat

private def fpRoundsNat (dV dM : ℕ) (c s : ℚ) : ℕ :=
  let g := qip3FpGapInv c s
  1048576 * Nat.clog 2 (dV * (dM * dM)) * ((g * g) * (g * g)) + 1

private def fpRadiusNat (dV dM : ℕ) (c s : ℚ) : ℕ :=
  let r : ℚ := ((c - s) * (c - s) / 2048) * (fpRoundsNat dV dM c s : ℚ)
  r.num.natAbs / r.den + 1

private def fpExpOrderNat (dV dM : ℕ) (c s : ℚ) : ℕ :=
  let R := fpRadiusNat dV dM c s
  4 * R + 2 * (14 + 2 * Nat.clog 2 (qip3FpGapInv c s) + 2 * R) + 2

private def fpSignItersNat (dV : ℕ) (c s : ℚ) : ℕ :=
  5 * Nat.clog 2 (dV + 1) + 18 * Nat.clog 2 (qip3FpGapInv c s) + 97

private def fpPrecNat (dV dM : ℕ) (c s : ℚ) : ℕ :=
  let lBits := Nat.clog 2 (dV * (dM * dM))
  let lVM := Nat.clog 2 (dV * dM + 1)
  let lG := Nat.clog 2 (qip3FpGapInv c s)
  let R := fpRadiusNat dV dM c s
  let bEta := 14 + 2 * lG + 2 * R
  let K := fpExpOrderNat dV dM c s
  let m' := fpSignItersNat dV c s
  let sShr := qip3FpShrinkBits c s
  max (3 * m' + lBits + sShr + 7)
    (max (bEta + 2 * R + lVM + Nat.clog 2 (K + 4 * R + 1) + 4)
         (2 * lVM + 2 * lG + 13))

private theorem fpRoundsNat_eq (dV dM : ℕ) (c s : ℚ) :
    fpRoundsNat dV dM c s = qip3FpRounds (Fin dV) (Fin dM) c s := by
  simp only [fpRoundsNat, qip3FpRounds, Fintype.card_fin, sq]
  ring

private theorem fpRadiusNat_eq (dV dM : ℕ) (c s : ℚ) :
    fpRadiusNat dV dM c s = qip3FpRadius (Fin dV) (Fin dM) c s := by
  simp only [fpRadiusNat, qip3FpRadius, fpRoundsNat_eq, sq]

private theorem fpExpOrderNat_eq (dV dM : ℕ) (c s : ℚ) :
    fpExpOrderNat dV dM c s = qip3FpExpOrder (Fin dV) (Fin dM) c s := by
  simp only [fpExpOrderNat, qip3FpExpOrder, fpRadiusNat_eq]

private theorem fpSignItersNat_eq (dV : ℕ) (c s : ℚ) :
    fpSignItersNat dV c s = qip3FpSignIters (Fin dV) c s := by
  simp only [fpSignItersNat, qip3FpSignIters, Fintype.card_fin]

private theorem fpPrecNat_eq (dV dM : ℕ) (c s : ℚ) :
    fpPrecNat dV dM c s = qip3FpPrecision (Fin dV) (Fin dM) c s := by
  simp only [fpPrecNat, qip3FpPrecision, Fintype.card_fin, fpRadiusNat_eq, fpExpOrderNat_eq,
    fpSignItersNat_eq, sq]

private theorem param_gapInv_pt :
    ComputableInPolyTime (fun x : ParamInput => qip3FpGapInv x.c x.s) encParamInput encNat := by
  polytime [qip3FpGapInv]

private theorem param_rounds_pt :
    ComputableInPolyTime (fun x : ParamInput => fpRoundsNat x.dV x.dM x.c x.s)
      encParamInput encNat := by
  have hg := param_gapInv_pt
  polytime [fpRoundsNat]

private theorem param_eps_pt :
    ComputableInPolyTime (fun x : ParamInput => (x.c - x.s) * (x.c - x.s) / 2048)
      encParamInput encRat := by
  polytime

private theorem param_radius_pt :
    ComputableInPolyTime (fun x : ParamInput => fpRadiusNat x.dV x.dM x.c x.s)
      encParamInput encNat := by
  have hT := param_rounds_pt
  polytime [fpRadiusNat]

private theorem param_expOrder_pt :
    ComputableInPolyTime (fun x : ParamInput => fpExpOrderNat x.dV x.dM x.c x.s)
      encParamInput encNat := by
  have hR := param_radius_pt
  have hg := param_gapInv_pt
  polytime [fpExpOrderNat]

private theorem param_signIters_pt :
    ComputableInPolyTime (fun x : ParamInput => fpSignItersNat x.dV x.c x.s)
      encParamInput encNat := by
  have hg := param_gapInv_pt
  polytime [fpSignItersNat]

private theorem param_shrinkBits_pt :
    ComputableInPolyTime (fun x : ParamInput => qip3FpShrinkBits x.c x.s)
      encParamInput encNat := by
  have hg := param_gapInv_pt
  polytime [qip3FpShrinkBits]

private theorem param_precision_pt :
    ComputableInPolyTime (fun x : ParamInput => fpPrecNat x.dV x.dM x.c x.s)
      encParamInput encNat := by
  have hg := param_gapInv_pt
  have hR := param_radius_pt
  have hK := param_expOrder_pt
  have hm' := param_signIters_pt
  have hs := param_shrinkBits_pt
  dsimp only [fpPrecNat]
  refine ComputableInPolyTime.binary_max' ?_ (ComputableInPolyTime.binary_max' ?_ ?_)
  · polytime
  · polytime
  · polytime

private theorem paramInput_mk_pt :
    ComputableInPolyTime
      (fun q : ℕ × ℕ × ℚ × ℚ => ParamInput.mk q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encNat (encProd encRat encRat))) encParamInput := by polytime

private theorem psParamInput {α : Type} {enc : α ↪ List Bool}
    {dV dM : α → ℕ} {c s : α → ℚ}
    (hdV : ComputableInPolySpace dV enc encNat) (hdM : ComputableInPolySpace dM enc encNat)
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat) :
    ComputableInPolySpace (fun a => ParamInput.mk (dV a) (dM a) (c a) (s a)) enc encParamInput := by
  have h := psMap paramInput_mk_pt (hdV.prod (hdM.prod (hc.prod hs)))
  exact h.congr fun _ => rfl

/-- Polynomial-time computability of `qip3FpPrecision` on `Fin dV` and `Fin dM` from binary
dimensions and rational thresholds. -/
theorem polyTime_qip3FpPrecision :
    ComputableInPolyTime
      (fun q : ℕ × ℕ × ℚ × ℚ => qip3FpPrecision (Fin q.1) (Fin q.2.1) q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encNat (encProd encRat encRat))) encNat :=
  (param_precision_pt.comp paramInput_mk_pt).of_enc_eq fun q =>
    congrArg encNat (fpPrecNat_eq q.1 q.2.1 q.2.2.1 q.2.2.2).symm

/-- Simultaneous polynomial bounds on all six fixed-point MMWU parameters. -/
theorem polyBounded_all_params {α : Type*} {sz dV dM : α → ℕ} {c s : α → ℚ}
    (hdV : PolyBounded sz fun a => (dV a).size)
    (hdM : PolyBounded sz fun a => (dM a).size)
    (hgap_le : ∀ a, |c a - s a| ≤ 1)
    (hgap : PolyBounded sz fun a => qip3FpGapInv (c a) (s a)) :
    PolyBounded sz (fun a => qip3FpRounds (Fin (dV a)) (Fin (dM a)) (c a) (s a)) ∧
    PolyBounded sz (fun a => qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a)) ∧
    PolyBounded sz (fun a => qip3FpExpOrder (Fin (dV a)) (Fin (dM a)) (c a) (s a)) ∧
    PolyBounded sz (fun a => qip3FpSignIters (Fin (dV a)) (c a) (s a)) ∧
    PolyBounded sz (fun a => qip3FpShrinkBits (c a) (s a)) ∧
    PolyBounded sz (fun a => qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a)) := by
  have hlBits : PolyBounded sz fun a => Nat.clog 2 (dV a * dM a ^ 2) :=
    (hdV.add (hdM.add hdM)).mono fun a => by
      refine (Nat.clog_le_of_le_pow (Nat.lt_size_self _).le).trans ?_
      rw [sq]
      exact (Nat.size_mul_le _ _).trans (Nat.add_le_add_left (Nat.size_mul_le _ _) _)
  have hlVM : PolyBounded sz fun a => Nat.clog 2 (dV a * dM a + 1) :=
    ((hdV.add hdM).add (.const 1)).mono fun _ =>
      (clog_two_succ_le_size_succ _).trans (Nat.add_le_add_right (Nat.size_mul_le _ _) 1)
  have hlV : PolyBounded sz fun a => Nat.clog 2 (dV a + 1) :=
    (hdV.add (.const 1)).mono fun _ => clog_two_succ_le_size_succ _
  have hlG : PolyBounded sz fun a => Nat.clog 2 (qip3FpGapInv (c a) (s a)) :=
    hgap.mono fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hT : PolyBounded sz fun a => qip3FpRounds (Fin (dV a)) (Fin (dM a)) (c a) (s a) := by
    simp only [qip3FpRounds, Fintype.card_fin]; growth_poly
  have hR : PolyBounded sz fun a => qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a) := by
    refine (hT.add (.const 1)).mono fun a => ?_
    have habs : |(c a : ℝ) - (s a : ℝ)| ≤ 1 := by
      rw [← Rat.cast_sub, ← Rat.cast_abs]; exact_mod_cast hgap_le a
    have hsq : ((c a : ℝ) - (s a : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs ((c a : ℝ) - (s a : ℝ)), abs_nonneg ((c a : ℝ) - (s a : ℝ))]
    have hrb := (qip3FpRadius_bounds (Fin (dV a)) (Fin (dM a)) (c a) (s a)).2
    have hTR : (0 : ℝ) ≤ (qip3FpRounds (Fin (dV a)) (Fin (dM a)) (c a) (s a) : ℝ) :=
      Nat.cast_nonneg _
    exact_mod_cast (show (qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a) : ℝ) ≤
      ((qip3FpRounds (Fin (dV a)) (Fin (dM a)) (c a) (s a) + 1 : ℕ) : ℝ) by cast_nlinarith)
  have hK : PolyBounded sz fun a => qip3FpExpOrder (Fin (dV a)) (Fin (dM a)) (c a) (s a) := by
    dsimp only [qip3FpExpOrder]; growth_poly
  have hm' : PolyBounded sz fun a => qip3FpSignIters (Fin (dV a)) (c a) (s a) := by
    simp only [qip3FpSignIters, Fintype.card_fin]; growth_poly
  have hsShr : PolyBounded sz fun a => qip3FpShrinkBits (c a) (s a) := by
    dsimp only [qip3FpShrinkBits]; growth_poly
  have hclK : PolyBounded sz fun a =>
      Nat.clog 2 (qip3FpExpOrder (Fin (dV a)) (Fin (dM a)) (c a) (s a) +
        4 * qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a) + 1) :=
    (show PolyBounded sz fun a => qip3FpExpOrder (Fin (dV a)) (Fin (dM a)) (c a) (s a) +
        4 * qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a) + 1 by growth_poly).mono
      fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hp : PolyBounded sz fun a => qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a) := by
    refine (show PolyBounded sz fun a =>
      3 * qip3FpSignIters (Fin (dV a)) (c a) (s a) + Nat.clog 2 (dV a * dM a ^ 2) +
        qip3FpShrinkBits (c a) (s a) + 4 * qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a) +
        3 * Nat.clog 2 (dV a * dM a + 1) + 4 * Nat.clog 2 (qip3FpGapInv (c a) (s a)) +
        Nat.clog 2 (qip3FpExpOrder (Fin (dV a)) (Fin (dM a)) (c a) (s a) +
          4 * qip3FpRadius (Fin (dV a)) (Fin (dM a)) (c a) (s a) + 1) + 40
      by growth_poly).mono fun _ => ?_
    simp only [qip3FpPrecision, Fintype.card_fin]; omega
  exact ⟨hT, hR, hK, hm', hsShr, hp⟩

/-- Polynomial-space computability of `mkSolverParams`. -/
theorem polySpace_mkSolverParams {α : Type} {enc : α ↪ List Bool}
    {dV dM v0 : α → ℕ} {c s : α → ℚ}
    (hdV : ComputableInPolySpace dV enc encNat) (hdM : ComputableInPolySpace dM enc encNat)
    (hv0 : ComputableInPolySpace v0 enc encNat)
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat)
    (hp_bd : PolyBounded (fun a => (enc a).length)
      fun a => qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a))
    (hs_bd : PolyBounded (fun a => (enc a).length) fun a => qip3FpShrinkBits (c a) (s a)) :
    ComputableInPolySpace (fun a => mkSolverParams (dV a) (dM a) (v0 a) (c a) (s a))
      enc encSolverParams := by
  have hpi := psParamInput hdV hdM hc hs
  have htwoP := polySpace_twoPow
    ((psMap param_precision_pt hpi).congr fun a => fpPrecNat_eq (dV a) (dM a) (c a) (s a)) hp_bd
  have htwoShr := polySpace_twoPow (psMap param_shrinkBits_pt hpi) hs_bd
  have hpack : ComputableInPolyTime
      (fun q : ParamInput × ℕ × ℕ × ℕ =>
        let eps : ℚ := (q.1.c - q.1.s) * (q.1.c - q.1.s) / 2048
        SolverParams.mk q.1.dV q.1.dM q.2.1 (fpRoundsNat q.1.dV q.1.dM q.1.c q.1.s)
          (fpExpOrderNat q.1.dV q.1.dM q.1.c q.1.s) (fpSignItersNat q.1.dV q.1.c q.1.s)
          q.2.2.1 q.2.2.2 eps.num eps.den
          ((q.1.c + q.1.s) / 2 + (q.1.c - q.1.s) * (q.1.c - q.1.s) / 256)
          ((q.1.c - q.1.s) * (q.1.c - q.1.s) / 128))
      (encProd encParamInput (encProd encNat (encProd encNat encNat))) encSolverParams := by
    have hq1 := ComputableInPolyTime.fst encParamInput (encProd encNat (encProd encNat encNat))
    have hT := param_rounds_pt.comp hq1
    have hK := param_expOrder_pt.comp hq1
    have hm' := param_signIters_pt.comp hq1
    have heps : ComputableInPolyTime
        (fun q : ParamInput × ℕ × ℕ × ℕ => (q.1.c - q.1.s) * (q.1.c - q.1.s) / 2048)
        (encProd encParamInput (encProd encNat (encProd encNat encNat))) encRat :=
      param_eps_pt.comp hq1
    refine encSolverParams_mk_polyTime (by polytime) (by polytime) (by polytime)
      hT hK hm' (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime)
  refine (psMap hpack (hpi.prod (hv0.prod (htwoP.prod htwoShr)))).congr fun a => ?_
  simp only [mkSolverParams, fpRoundsNat_eq, fpExpOrderNat_eq, fpSignItersNat_eq, sq]

end Params

/-! ### Syntactic Fixed-Point MMWU Evaluation DAG -/

section MMWUSyntax

/-- Node kind in the fixed-point MMWU evaluation DAG. -/
inductive JobTag where
  /-- Constant `1`. -/ | constOne
  /-- Conjugated `step1` entry masked by `acc`. -/ | step1AccStar
  /-- Raw `step1` entry. -/ | step1Entry
  /-- Product `step0 * star step0` at `v0`. -/ | step0Pair
  /-- Entry of `qip3FpAcceptOp`. -/ | acceptOp
  /-- Entry of accumulated gain `sum₁` or `sum₂`. -/ | sum
  /-- Entry of scaled log-potential `logPot₁` or `logPot₂`. -/ | logPot
  /-- Entry of Taylor-series term `k`. -/ | expTerm
  /-- Entry of unnormalized weight `weight₁` or `weight₂`. -/ | weight
  /-- Trace of `weight₁` or `weight₂`. -/ | weightTrace
  /-- Entry of normalized state `xi` or `sigma`. -/ | state
  /-- Entry of `partialTraceRight xi`. -/ | ptXi
  /-- Diagonal-in-message entry of rounded `step0 (|v0⟩⟨v0| ⊗ σ) step0ᴴ`. -/ | chan1Pre
  /-- Entry of `qip3FpChannel1`. -/ | chan1
  /-- Entry of `partialTraceRight xi - qip3FpChannel1`. -/ | diff
  /-- Entry of Newton–Schulz iterate `k`. -/ | ns
  /-- Entry of squared Newton–Schulz iterate `k`. -/ | nsSq
  /-- Entry of cubed Newton–Schulz iterate `k`. -/ | nsCube
  /-- Entry of contracted sign observable `signObs`. -/ | signObs
  /-- Entry of `qip3FpInitChannelAdjoint`. -/ | initAdj
  /-- Rounded acceptance trace inner product. -/ | acceptInt
  /-- Rounded trace-norm-witness inner product. -/ | traceNormInt
  /-- Entry of round gain matrix `gain₁` or `gain₂`. -/ | gain
  /-- Indicator `0/1` of `qip3FpRoundAccepts`. -/ | roundOk
  /-- Count of accepting rounds across `0 .. T - 1`. -/ | decides
  deriving DecidableEq

private def JobTag.toNat : JobTag → ℕ
  | .constOne => 0 | .step1AccStar => 1 | .step1Entry => 2 | .step0Pair => 3 | .acceptOp => 4
  | .sum => 5 | .logPot => 6 | .expTerm => 7 | .weight => 8 | .weightTrace => 9 | .state => 10
  | .ptXi => 11 | .chan1Pre => 12 | .chan1 => 13 | .diff => 14
  | .ns => 15 | .nsSq => 16 | .nsCube => 17 | .signObs => 18 | .initAdj => 19
  | .acceptInt => 20 | .traceNormInt => 21 | .gain => 22 | .roundOk => 23 | .decides => 24

/-- Exhaustive list of all `JobTag` constructors. -/
def allJobTags : List JobTag :=
  [.constOne, .step1AccStar, .step1Entry, .step0Pair, .acceptOp,
   .sum, .logPot, .expTerm, .weight, .weightTrace, .state,
   .ptXi, .chan1Pre, .chan1, .diff,
   .ns, .nsSq, .nsCube, .signObs, .initAdj,
   .acceptInt, .traceNormInt, .gain, .roundOk, .decides]

/-- Every `JobTag` belongs to `allJobTags`. -/
theorem mem_allJobTags (t : JobTag) : t ∈ allJobTags := by
  cases t <;> simp [allJobTags]

private theorem JobTag.toNat_injective : Function.Injective JobTag.toNat := by
  intro a b h; cases a <;> cases b <;> simp_all [JobTag.toNat]

/-- Binary encoding of `JobTag` via `0 .. 24`. -/
def encJobTag : JobTag ↪ List Bool :=
  ⟨fun t => encNat t.toNat, fun _ _ h => JobTag.toNat_injective (encNat.injective h)⟩

private theorem length_encJobTag_le (t : JobTag) : (encJobTag t).length ≤ 6 := by
  change (encNat t.toNat).length ≤ 6
  rw [length_encNat_eq_size]
  exact size_le_of_le_two_pow (by cases t <;> decide)

/-- A single node in the fixed-point MMWU evaluation DAG. -/
structure Job where
  /-- Operation tag. -/
  tag : JobTag
  /-- Register selector (`false` = primal `V × M`, `true` = dual `M`). -/
  side : Bool
  /-- MMWU round index. -/
  t : ℕ
  /-- Inner step or auxiliary message index. -/
  k : ℕ
  /-- Row coordinate. -/
  i : ℕ
  /-- Column coordinate. -/
  j : ℕ

/-- Binary structure encoding of `Job`. -/
enc_structure encJob : Job where
  tag : encJobTag, side : encBool, t : encNat, k : encNat, i : encNat, j : encNat

/-- Canonical constant-`1` leaf job. -/
@[expose] def oneJob : Job := ⟨.constOne, false, 0, 0, 0, 0⟩

/-- Matrix dimension on the selected side (`dM` for `true`, `dV * dM` for `false`). -/
@[expose] def sideDim (sp : SolverParams) (side : Bool) : ℕ :=
  if side then sp.dM else sp.dV * sp.dM

/-- Evaluation mode of an MMWU `Job`. -/
@[expose] def jobMode (j : Job) : NodeMode :=
  match j.tag with
  | .constOne | .step1AccStar | .step1Entry | .step0Pair => .leaf
  | .sum => if j.t = 0 then .leaf else .bin
  | .expTerm => if j.k = 0 then .leaf else .dot
  | .logPot | .state | .diff | .ns | .signObs | .gain | .roundOk => .bin
  | .acceptOp | .weight | .weightTrace | .ptXi | .chan1Pre | .chan1
  | .nsSq | .nsCube | .initAdj | .acceptInt | .traceNormInt | .decides => .dot

/-- Whether the scaled real part of `z` falls strictly below `sp.thrAcc`. -/
@[expose] def accBelow (sp : SolverParams) (z : GaussianInt) : Bool :=
  decide ((z.re : ℚ) / (sp.twoP : ℚ) < sp.thrAcc)

/-- Whether `(zA, zT)` passes both the acceptance and trace-distance round checks. -/
@[expose] def roundPass (sp : SolverParams) (zA zT : GaussianInt) : Bool :=
  decide (sp.thrAcc ≤ (zA.re : ℚ) / (sp.twoP : ℚ)) &&
    decide ((zT.re : ℚ) / (sp.twoP : ℚ) ≤ sp.thrTr)

/-- First child query of a binary MMWU node. -/
@[expose] def jobBinQ1 (sp : SolverParams) (j : Job) : Job :=
  match j.tag with
  | .sum => ⟨.sum, j.side, j.t - 1, 0, j.i, j.j⟩
  | .logPot => ⟨.sum, j.side, j.t, 0, j.i, j.j⟩
  | .state => ⟨.weightTrace, j.side, j.t, 0, 0, 0⟩
  | .diff => ⟨.ptXi, false, j.t, 0, j.i, j.j⟩
  | .ns => if j.k = 0 then ⟨.diff, false, j.t, 0, j.i, j.j⟩
           else ⟨.ns, false, j.t, j.k - 1, j.i, j.j⟩
  | .signObs => ⟨.ns, false, j.t, sp.signIters, j.i, j.j⟩
  | .gain | .roundOk => ⟨.acceptInt, false, j.t, 0, 0, 0⟩
  | _ => oneJob

/-- Second child query of a binary MMWU node, given the first answer `z₁`. -/
@[expose] def jobBinQ2 (sp : SolverParams) (j : Job) (z₁ : GaussianInt) : Job :=
  match j.tag with
  | .sum => ⟨.gain, j.side, j.t - 1, 0, j.i, j.j⟩
  | .state => ⟨.weight, j.side, j.t, 0, j.i, j.j⟩
  | .diff => ⟨.chan1, false, j.t, 0, j.i, j.j⟩
  | .ns => if j.k = 0 then oneJob else ⟨.nsCube, false, j.t, j.k - 1, j.i, j.j⟩
  | .gain =>
    if accBelow sp z₁ then
      if j.side then oneJob else ⟨.acceptOp, false, 0, 0, j.i, j.j⟩
    else
      if j.side then ⟨.initAdj, false, j.t, 0, j.i, j.j⟩
      else ⟨.signObs, false, j.t, 0, j.i / sp.dM, j.j / sp.dM⟩
  | .roundOk => ⟨.traceNormInt, false, j.t, 0, 0, 0⟩
  | _ => oneJob

/-- Output combiner of a binary MMWU node. -/
@[expose] def jobBinFinish (sp : SolverParams) (j : Job) (z₁ z₂ : GaussianInt) : GaussianInt :=
  match j.tag with
  | .sum => z₁ + z₂
  | .logPot => gTdiv (sp.epsNum • z₁) (sp.epsDen : ℤ)
  | .state => if z₁.re ≤ 0 then 0 else gTdiv ((sp.twoP : ℤ) • z₂) z₁.re
  | .diff => z₁ - z₂
  | .ns =>
    if j.k = 0 then gTdiv z₁ 2
    else
      let two2P : ℤ := ((sp.twoP * sp.twoP : ℕ) : ℤ)
      gTdiv ((3 * two2P) • z₁ - z₂) (2 * two2P)
  | .signObs => gTdiv (((sp.twoShr : ℤ) - 1) • z₁) (sp.twoShr : ℤ)
  | .gain =>
    if accBelow sp z₁ then
      if j.side then 0 else z₂
    else
      if j.side then z₂ else if j.i % sp.dM = j.j % sp.dM then -z₂ else 0
  | .roundOk => if roundPass sp z₁ z₂ then 1 else 0
  | _ => 0

/-- Summand count of a dot-product MMWU node. -/
@[expose] def jobDotLen (sp : SolverParams) (j : Job) : ℕ :=
  match j.tag with
  | .acceptOp => sp.dV * sp.dM
  | .expTerm => 2 * sideDim sp j.side
  | .weight => sp.expOrder
  | .weightTrace => sideDim sp j.side
  | .ptXi | .chan1 => sp.dM
  | .chan1Pre => sp.dM * sp.dM
  | .nsSq | .nsCube => sp.dV
  | .initAdj => sp.dM * (sp.dV * sp.dV)
  | .acceptInt => (sp.dV * sp.dM) * (sp.dV * sp.dM)
  | .traceNormInt => sp.dV * sp.dV
  | .decides => sp.rounds
  | _ => 0

/-- Left factor query of summand `ℓ` for a dot-product MMWU node. -/
@[expose] def jobDotQL (sp : SolverParams) (j : Job) (ℓ : ℕ) : Job :=
  match j.tag with
  | .acceptOp => ⟨.step1AccStar, false, 0, 0, ℓ, j.i⟩
  | .expTerm =>
    let d := sideDim sp j.side
    if ℓ < d then ⟨.logPot, j.side, j.t, 0, j.i, ℓ⟩
    else ⟨.expTerm, j.side, j.t, j.k - 1, j.i, ℓ - d⟩
  | .chan1Pre =>
    ⟨.step0Pair, false, 0, j.k, j.i * sp.dM + ℓ / sp.dM, j.j * sp.dM + ℓ % sp.dM⟩
  | .nsSq => ⟨.ns, false, j.t, j.k, j.i, ℓ⟩
  | .nsCube => ⟨.nsSq, false, j.t, j.k, j.i, ℓ⟩
  | .initAdj =>
    let dV2 := sp.dV * sp.dV
    let rem := ℓ % dV2
    ⟨.step0Pair, false, 0, ℓ / dV2, (rem % sp.dV) * sp.dM + j.j, (rem / sp.dV) * sp.dM + j.i⟩
  | .acceptInt => ⟨.acceptOp, false, 0, 0, ℓ / (sp.dV * sp.dM), ℓ % (sp.dV * sp.dM)⟩
  | .traceNormInt => ⟨.signObs, false, j.t, 0, ℓ / sp.dV, ℓ % sp.dV⟩
  | _ => oneJob

/-- Right factor query of summand `ℓ` for a dot-product MMWU node. -/
@[expose] def jobDotQR (sp : SolverParams) (j : Job) (ℓ : ℕ) : Job :=
  match j.tag with
  | .acceptOp => ⟨.step1Entry, false, 0, 0, ℓ, j.j⟩
  | .expTerm =>
    let d := sideDim sp j.side
    if ℓ < d then ⟨.expTerm, j.side, j.t, j.k - 1, ℓ, j.j⟩
    else ⟨.logPot, j.side, j.t, 0, ℓ - d, j.j⟩
  | .weight => ⟨.expTerm, j.side, j.t, ℓ, j.i, j.j⟩
  | .weightTrace => ⟨.weight, j.side, j.t, 0, ℓ, ℓ⟩
  | .ptXi => ⟨.state, false, j.t, 0, j.i * sp.dM + ℓ, j.j * sp.dM + ℓ⟩
  | .chan1Pre => ⟨.state, true, j.t, 0, ℓ / sp.dM, ℓ % sp.dM⟩
  | .chan1 => ⟨.chan1Pre, false, j.t, ℓ, j.i, j.j⟩
  | .nsSq | .nsCube => ⟨.ns, false, j.t, j.k, ℓ, j.j⟩
  | .initAdj =>
    let rem := ℓ % (sp.dV * sp.dV)
    ⟨.signObs, false, j.t, 0, rem / sp.dV, rem % sp.dV⟩
  | .acceptInt => ⟨.state, false, j.t, 0, ℓ % (sp.dV * sp.dM), ℓ / (sp.dV * sp.dM)⟩
  | .traceNormInt => ⟨.diff, false, j.t, 0, ℓ % sp.dV, ℓ / sp.dV⟩
  | .decides => ⟨.roundOk, false, ℓ, 0, 0, 0⟩
  | _ => oneJob

/-- Truncated-division denominator of a dot-product MMWU node. -/
@[expose] def jobDotDiv (sp : SolverParams) (j : Job) : ℤ :=
  match j.tag with
  | .acceptOp | .acceptInt | .traceNormInt => (sp.twoP : ℤ)
  | .expTerm => 2 * (j.k : ℤ) * (sp.twoP : ℤ)
  | .chan1Pre | .initAdj => ((sp.twoP * sp.twoP : ℕ) : ℤ)
  | _ => 1

/-- Number of DAG levels reserved per MMWU round. -/
@[expose] def roundStride (sp : SolverParams) : ℕ :=
  sp.expOrder + 3 * sp.signIters + 14

/-- Topological level of an MMWU `Job`. -/
@[expose] def jobLevel (sp : SolverParams) (j : Job) : ℕ :=
  let base := 2 + j.t * roundStride sp
  match j.tag with
  | .constOne | .step1AccStar | .step1Entry | .step0Pair => 0
  | .acceptOp => 1
  | .sum => base
  | .logPot => base + 1
  | .expTerm => base + 2 + j.k
  | .weight => base + 3 + sp.expOrder
  | .weightTrace => base + 4 + sp.expOrder
  | .state => base + 5 + sp.expOrder
  | .ptXi | .chan1Pre => base + 6 + sp.expOrder
  | .chan1 => base + 7 + sp.expOrder
  | .diff => base + 8 + sp.expOrder
  | .ns => base + 9 + sp.expOrder + 3 * j.k
  | .nsSq => base + 10 + sp.expOrder + 3 * j.k
  | .nsCube => base + 11 + sp.expOrder + 3 * j.k
  | .signObs => base + 10 + sp.expOrder + 3 * sp.signIters
  | .initAdj | .acceptInt | .traceNormInt => base + 11 + sp.expOrder + 3 * sp.signIters
  | .gain | .roundOk => base + 12 + sp.expOrder + 3 * sp.signIters
  | .decides => 2 + sp.rounds * roundStride sp

/-- In-bounds predicate for an MMWU `Job`. -/
@[expose] def jobValid (sp : SolverParams) (j : Job) : Prop :=
  let dVM := sp.dV * sp.dM
  let d := sideDim sp j.side
  match j.tag with
  | .constOne | .decides => j.t = 0 ∧ j.k = 0 ∧ j.i = 0 ∧ j.j = 0
  | .step1AccStar | .step1Entry | .acceptOp => j.t = 0 ∧ j.k = 0 ∧ j.i < dVM ∧ j.j < dVM
  | .step0Pair => j.t = 0 ∧ j.k < sp.dM ∧ j.i < dVM ∧ j.j < dVM
  | .sum | .logPot | .weight | .state | .gain => j.t < sp.rounds ∧ j.k = 0 ∧ j.i < d ∧ j.j < d
  | .expTerm => j.t < sp.rounds ∧ j.k ≤ sp.expOrder ∧ j.i < d ∧ j.j < d
  | .weightTrace | .acceptInt | .traceNormInt | .roundOk =>
    j.t < sp.rounds ∧ j.k = 0 ∧ j.i = 0 ∧ j.j = 0
  | .ptXi | .chan1 | .diff | .signObs => j.t < sp.rounds ∧ j.k = 0 ∧ j.i < sp.dV ∧ j.j < sp.dV
  | .chan1Pre => j.t < sp.rounds ∧ j.k < sp.dM ∧ j.i < sp.dV ∧ j.j < sp.dV
  | .ns => j.t < sp.rounds ∧ j.k ≤ sp.signIters ∧ j.i < sp.dV ∧ j.j < sp.dV
  | .nsSq | .nsCube => j.t < sp.rounds ∧ j.k < sp.signIters ∧ j.i < sp.dV ∧ j.j < sp.dV
  | .initAdj => j.t < sp.rounds ∧ j.k = 0 ∧ j.i < sp.dM ∧ j.j < sp.dM

/-- Upper bound on the encoded bit-length of every valid `Job`. -/
@[expose] def jobBitsCap (sp : SolverParams) : ℕ :=
  8 * (sp.rounds + sp.expOrder + sp.signIters + sp.dV.size + sp.dM.size) + 24

/-- Every valid job has level at most `2 + sp.rounds * roundStride sp`. -/
theorem jobLevel_le_max (sp : SolverParams) {j : Job} (hv : jobValid sp j) :
    jobLevel sp j ≤ 2 + sp.rounds * roundStride sp := by
  have hstep {t : ℕ} (ht : t < sp.rounds) :
      t * roundStride sp + roundStride sp ≤ sp.rounds * roundStride sp := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  cases ht : j.tag <;> simp only [jobValid, jobLevel, ht] at hv ⊢ <;>
    first
    | omega
    | (have := hstep hv.1; dsimp only [roundStride] at this ⊢; omega)

/-- Every valid job encodes in at most `jobBitsCap sp` bits. -/
theorem job_length_le (sp : SolverParams) {j : Job} (hv : jobValid sp j) :
    (encJob j).length ≤ jobBitsCap sp := by
  set S := sp.rounds + sp.expOrder + sp.signIters + sp.dV.size + sp.dM.size
  have hsz_le {n m : ℕ} (h : n ≤ m) : (encNat n).length ≤ m.size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size h
  have hself {n : ℕ} : (encNat n).length ≤ n := length_encNat_le_self n
  have hvm : (sp.dV * sp.dM).size ≤ sp.dV.size + sp.dM.size := Nat.size_mul_le _ _
  have hdim {n : ℕ} (h : n ≤ sp.dV ∨ n ≤ sp.dM ∨ n ≤ sp.dV * sp.dM) : (encNat n).length ≤ S := by
    rcases h with h | h | h <;> have := hsz_le h <;> dsimp only [S] <;> omega
  have hside {n : ℕ} (h : n < sideDim sp j.side) : (encNat n).length ≤ S := by
    cases hs : j.side <;> simp only [sideDim, hs, ↓reduceIte, Bool.false_eq_true] at h
    · exact hdim (.inr (.inr h.le))
    · exact hdim (.inr (.inl h.le))
  have hbd : (encNat j.t).length ≤ S ∧ (encNat j.k).length ≤ S ∧
      (encNat j.i).length ≤ S ∧ (encNat j.j).length ≤ S := by
    cases htag : j.tag <;> simp only [jobValid, htag] at hv <;>
      obtain ⟨ht, hk, hi, hj⟩ := hv <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | exact hself.trans (by dsimp only [S]; omega)
      | exact hside hi
      | exact hside hj
      | exact hdim (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := hbd
  have htag := length_encJobTag_le j.tag
  enc_len [encJob_apply, encJobFields, jobBitsCap]

/-- Binary MMWU transitions preserve `jobValid` and strictly decrease `jobLevel`. -/
theorem mmwu_bin_valid_level (sp : SolverParams) {j : Job} (hv : jobValid sp j)
    (hm : jobMode j = .bin) (z₁ : GaussianInt) :
    jobValid sp (jobBinQ1 sp j) ∧ jobLevel sp (jobBinQ1 sp j) < jobLevel sp j ∧
      jobValid sp (jobBinQ2 sp j z₁) ∧ jobLevel sp (jobBinQ2 sp j z₁) < jobLevel sp j := by
  have hprev {u : ℕ} (hu : u ≠ 0) :
      (u - 1) * roundStride sp + roundStride sp = u * roundStride sp := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hu)]
  rcases j with ⟨tag, side, t, k, i, jj⟩
  cases tag <;> dsimp only [jobMode, jobValid, jobBinQ1, jobBinQ2, jobLevel, oneJob] at hv hm ⊢ <;>
    try contradiction
  all_goals obtain ⟨ht, hk, hi, hj⟩ := hv
  · have hp := hprev (u := t) fun h => by simp [h] at hm
    dsimp only [roundStride] at hp ⊢
    exact ⟨⟨by omega, rfl, hi, hj⟩, by omega, ⟨by omega, rfl, hi, hj⟩, by omega⟩
  · exact ⟨⟨ht, rfl, hi, hj⟩, by omega, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩
  · split_ifs at hm
  · exact ⟨⟨ht, rfl, rfl, rfl⟩, by omega, ⟨ht, rfl, hi, hj⟩, by omega⟩
  · exact ⟨⟨ht, rfl, hi, hj⟩, by omega, ⟨ht, rfl, hi, hj⟩, by omega⟩
  · split_ifs with hk0 <;> dsimp only
    · exact ⟨⟨ht, rfl, hi, hj⟩, by omega, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩
    · exact ⟨⟨ht, by omega, hi, hj⟩, by omega, ⟨ht, by omega, hi, hj⟩, by omega⟩
  · exact ⟨⟨ht, le_rfl, hi, hj⟩, by omega, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩
  · refine ⟨⟨ht, rfl, rfl, rfl⟩, by omega, ?_⟩
    cases side <;> cases accBelow sp z₁ <;>
      simp only [sideDim, ↓reduceIte, Bool.false_eq_true, true_and] at hi hj ⊢
    · exact ⟨⟨ht, Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
        Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, by omega⟩
    · exact ⟨⟨hi, hj⟩, by omega⟩
    · exact ⟨⟨ht, hi, hj⟩, by omega⟩
    · omega
  · exact ⟨⟨ht, rfl, rfl, rfl⟩, by omega, ⟨ht, rfl, rfl, rfl⟩, by omega⟩

/-- Dot-product MMWU transitions preserve `jobValid` and strictly decrease `jobLevel`. -/
theorem mmwu_dot_valid_level (sp : SolverParams) {j : Job} (hv : jobValid sp j)
    (hm : jobMode j = .dot) {ℓ : ℕ} (hℓ : ℓ < jobDotLen sp j) :
    jobValid sp (jobDotQL sp j ℓ) ∧ jobLevel sp (jobDotQL sp j ℓ) < jobLevel sp j ∧
      jobValid sp (jobDotQR sp j ℓ) ∧ jobLevel sp (jobDotQR sp j ℓ) < jobLevel sp j := by
  rcases j with ⟨tag, side, t, k, i, jj⟩
  cases tag <;> dsimp only [jobMode, jobValid, jobDotLen, jobDotQL, jobDotQR, jobLevel,
    oneJob] at hv hm hℓ ⊢ <;> try contradiction
  all_goals obtain ⟨ht, hk, hi, hj⟩ := hv
  · exact ⟨⟨rfl, rfl, hℓ, hi⟩, by omega, ⟨rfl, rfl, hℓ, hj⟩, by omega⟩
  · have hk0 : k ≠ 0 := fun h => by simp [h] at hm
    split_ifs with hlt <;> dsimp only
    · exact ⟨⟨ht, rfl, hi, hlt⟩, by omega, ⟨ht, by omega, hlt, hj⟩, by omega⟩
    · exact ⟨⟨ht, by omega, hi, by omega⟩, by omega, ⟨ht, rfl, by omega, hj⟩, by omega⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, by omega, ⟨ht, hℓ.le, hi, hj⟩, by omega⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, by omega, ⟨ht, rfl, hℓ, hℓ⟩, by omega⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, by omega,
      ⟨ht, rfl, mul_add_lt_mul hi hℓ, mul_add_lt_mul hj hℓ⟩, by omega⟩
  · have h1 : ℓ / sp.dM < sp.dM := Nat.div_lt_of_lt_mul hℓ
    have h2 : ℓ % sp.dM < sp.dM := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    exact ⟨⟨rfl, hk, mul_add_lt_mul hi h1, mul_add_lt_mul hj h2⟩, by omega,
      ⟨ht, rfl, h1, h2⟩, by omega⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, by omega, ⟨ht, hℓ, hi, hj⟩, by omega⟩
  · exact ⟨⟨ht, hk.le, hi, hℓ⟩, by omega, ⟨ht, hk.le, hℓ, hj⟩, by omega⟩
  · exact ⟨⟨ht, hk, hi, hℓ⟩, by omega, ⟨ht, hk.le, hℓ, hj⟩, by omega⟩
  · have hdV : 0 < sp.dV := Nat.pos_of_ne_zero fun h => by simp [h] at hℓ
    have hmd : ℓ / (sp.dV * sp.dV) < sp.dM := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hrem : ℓ % (sp.dV * sp.dV) < sp.dV * sp.dV := Nat.mod_lt _ (Nat.mul_pos hdV hdV)
    have hv1 : ℓ % (sp.dV * sp.dV) / sp.dV < sp.dV := Nat.div_lt_of_lt_mul hrem
    have hv2 : ℓ % (sp.dV * sp.dV) % sp.dV < sp.dV := Nat.mod_lt _ hdV
    exact ⟨⟨rfl, hmd, mul_add_lt_mul hv2 hj, mul_add_lt_mul hv1 hi⟩, by omega,
      ⟨ht, rfl, hv1, hv2⟩, by omega⟩
  · have hdVM : 0 < sp.dV * sp.dM := Nat.pos_of_ne_zero fun h => by simp [h] at hℓ
    have h1 : ℓ / (sp.dV * sp.dM) < sp.dV * sp.dM := Nat.div_lt_of_lt_mul hℓ
    have h2 : ℓ % (sp.dV * sp.dM) < sp.dV * sp.dM := Nat.mod_lt _ hdVM
    exact ⟨⟨rfl, rfl, h1, h2⟩, by omega, ⟨ht, rfl, h2, h1⟩, by omega⟩
  · have hdV : 0 < sp.dV := Nat.pos_of_ne_zero fun h => by simp [h] at hℓ
    have h1 : ℓ / sp.dV < sp.dV := Nat.div_lt_of_lt_mul hℓ
    have h2 : ℓ % sp.dV < sp.dV := Nat.mod_lt _ hdV
    exact ⟨⟨ht, rfl, h1, h2⟩, by omega, ⟨ht, rfl, h2, h1⟩, by omega⟩
  · have hmul : (ℓ + 1) * roundStride sp ≤ sp.rounds * roundStride sp :=
      Nat.mul_le_mul_right _ hℓ
    rw [Nat.add_mul, one_mul] at hmul
    dsimp only [roundStride] at hmul ⊢
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, by omega, ⟨hℓ, rfl, rfl, rfl⟩, by omega⟩

/-! ### Polynomial-Space Certificates for Oracle-Independent Transitions -/

private structure JobCert {γ : Type} (e : γ ↪ List Bool) (jb : γ → Job) : Prop where
  tag : ComputableInPolySpace (fun x => (jb x).tag) e encJobTag
  side : ComputableInPolySpace (fun x => (jb x).side) e encBool
  t : ComputableInPolySpace (fun x => (jb x).t) e encNat
  k : ComputableInPolySpace (fun x => (jb x).k) e encNat
  i : ComputableInPolySpace (fun x => (jb x).i) e encNat
  j : ComputableInPolySpace (fun x => (jb x).j) e encNat

private theorem JobCert.of_ps {γ : Type} {e : γ ↪ List Bool} {jb : γ → Job}
    (h : ComputableInPolySpace jb e encJob) : JobCert e jb :=
  ⟨psMap (encJob_tag_polyTime .id') h, psMap (encJob_side_polyTime .id') h,
   psMap (encJob_t_polyTime .id') h, psMap (encJob_k_polyTime .id') h,
   psMap (encJob_i_polyTime .id') h, psMap (encJob_j_polyTime .id') h⟩

private theorem psJobMk {γ : Type} {e : γ ↪ List Bool}
    (tag : JobTag) {side : γ → Bool} {t k i j : γ → ℕ}
    (hs : ComputableInPolySpace side e encBool)
    (ht : ComputableInPolySpace t e encNat) (hk : ComputableInPolySpace k e encNat)
    (hi : ComputableInPolySpace i e encNat) (hj : ComputableInPolySpace j e encNat) :
    ComputableInPolySpace (fun x => Job.mk tag (side x) (t x) (k x) (i x) (j x)) e encJob := by
  have hmk : ComputableInPolyTime
      (fun q : Bool × ℕ × ℕ × ℕ × ℕ => Job.mk tag q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encProd encBool (encProd encNat (encProd encNat (encProd encNat encNat)))) encJob := by
    polytime
  have h := psMap hmk (hs.prod (ht.prod (hk.prod (hi.prod hj))))
  exact h.congr fun _ => rfl

private theorem psAccBelow {γ : Type} {e : γ ↪ List Bool} {encG : GaussianInt ↪ List Bool}
    (hG : ∀ z, encG z = encProd encIntBin encIntBin (z.re, z.im))
    {sp : γ → SolverParams} {z : γ → GaussianInt}
    (hsp : ComputableInPolySpace sp e encSolverParams) (hz : ComputableInPolySpace z e encG) :
    ComputableInPolySpace (fun x => accBelow (sp x) (z x)) e encBool := by
  have hre := gInt_re_pt hG
  have hpt : ComputableInPolyTime (fun q : SolverParams × GaussianInt => accBelow q.1 q.2)
      (encProd encSolverParams encG) encBool := by polytime [accBelow]
  exact psMap2 hpt hsp hz

private theorem psRoundPass {γ : Type} {e : γ ↪ List Bool} {encG : GaussianInt ↪ List Bool}
    (hG : ∀ z, encG z = encProd encIntBin encIntBin (z.re, z.im))
    {sp : γ → SolverParams} {zA zT : γ → GaussianInt}
    (hsp : ComputableInPolySpace sp e encSolverParams)
    (hA : ComputableInPolySpace zA e encG) (hT : ComputableInPolySpace zT e encG) :
    ComputableInPolySpace (fun x => roundPass (sp x) (zA x) (zT x)) e encBool := by
  have hre := gInt_re_pt hG
  have hpt : ComputableInPolyTime
      (fun q : SolverParams × GaussianInt × GaussianInt => roundPass q.1 q.2.1 q.2.2)
      (encProd encSolverParams (encProd encG encG)) encBool := by polytime [roundPass]
  have h := psMap hpt (hsp.prod (hA.prod hT))
  exact h.congr fun _ => rfl

/-- `jobMode` is computable in polynomial space. -/
theorem jobMode_ps : ComputableInPolySpace jobMode encJob encNodeMode := by
  have c := JobCert.of_ps (ComputableInPolySpace.id' (encIn := encJob))
  refine (psCasesAll allJobTags mem_allJobTags .constOne c.tag
    (f := fun tg j => jobMode { j with tag := tg }) fun tg => ?_).congr fun _ => rfl
  cases tg <;> dsimp only [jobMode]
  case sum => exact psIte (psEq c.t (psConst 0)) (psConst NodeMode.leaf) (psConst NodeMode.bin)
  case expTerm => exact psIte (psEq c.k (psConst 0)) (psConst NodeMode.leaf) (psConst NodeMode.dot)
  all_goals exact psConst _

/-- `jobBinQ1` is computable in polynomial space. -/
theorem jobBinQ1_ps :
    ComputableInPolySpace (fun q : SolverParams × Job => jobBinQ1 q.1 q.2)
      (encProd encSolverParams encJob) encJob := by
  have hsp := psFst encSolverParams encJob
  have c := JobCert.of_ps (psSnd encSolverParams encJob)
  have hm' := psMap (encSolverParams_signIters_polyTime .id') hsp
  have h0 := psConst (encA := encProd encSolverParams encJob) (encB := encNat) 0
  have hf := psConst (encA := encProd encSolverParams encJob) (encB := encBool) false
  refine (psCasesAll allJobTags mem_allJobTags .constOne c.tag
    (f := fun tg q => jobBinQ1 q.1 { q.2 with tag := tg }) fun tg => ?_).congr fun _ => rfl
  cases tg <;> dsimp only [jobBinQ1]
  case sum => exact psJobMk .sum c.side (psSub c.t (psConst 1)) h0 c.i c.j
  case logPot => exact psJobMk .sum c.side c.t h0 c.i c.j
  case state => exact psJobMk .weightTrace c.side c.t h0 h0 h0
  case diff => exact psJobMk .ptXi hf c.t h0 c.i c.j
  case ns =>
    exact psIte (psEq c.k h0) (psJobMk .diff hf c.t h0 c.i c.j)
      (psJobMk .ns hf c.t (psSub c.k (psConst 1)) c.i c.j)
  case signObs => exact psJobMk .ns hf c.t hm' c.i c.j
  case gain => exact psJobMk .acceptInt hf c.t h0 h0 h0
  case roundOk => exact psJobMk .acceptInt hf c.t h0 h0 h0
  all_goals exact psConst oneJob

/-- `jobBinQ2` is computable in polynomial space. -/
theorem jobBinQ2_ps {encG : GaussianInt ↪ List Bool}
    (hG : ∀ z, encG z = encProd encIntBin encIntBin (z.re, z.im)) :
    ComputableInPolySpace (fun ((sp, j), z) => jobBinQ2 sp j z)
      (encProd (encProd encSolverParams encJob) encG) encJob := by
  let e := encProd (encProd encSolverParams encJob) encG
  have hp := psFst (encProd encSolverParams encJob) encG
  have hsp := (psFst encSolverParams encJob).comp hp
  have c := JobCert.of_ps ((psSnd encSolverParams encJob).comp hp)
  have hz := psSnd (encProd encSolverParams encJob) encG
  have hdM := psMap (encSolverParams_dM_polyTime .id') hsp
  have h0 := psConst (encA := e) (encB := encNat) 0
  have hf := psConst (encA := e) (encB := encBool) false
  refine (psCasesAll allJobTags mem_allJobTags .constOne c.tag
    (f := fun tg ((sp, j), z) => jobBinQ2 sp { j with tag := tg } z) fun tg => ?_).congr
    fun _ => rfl
  cases tg <;> dsimp only [jobBinQ2]
  case sum => exact psJobMk .gain c.side (psSub c.t (psConst 1)) h0 c.i c.j
  case state => exact psJobMk .weight c.side c.t h0 c.i c.j
  case diff => exact psJobMk .chan1 hf c.t h0 c.i c.j
  case ns =>
    exact psIte (psEq c.k h0) (psConst oneJob)
      (psJobMk .nsCube hf c.t (psSub c.k (psConst 1)) c.i c.j)
  case gain =>
    exact (psAccBelow hG hsp hz).ite
      (c.side.ite (psConst oneJob) (psJobMk .acceptOp hf h0 h0 c.i c.j))
      (c.side.ite (psJobMk .initAdj hf c.t h0 c.i c.j)
        (psJobMk .signObs hf c.t h0 (psDiv c.i hdM) (psDiv c.j hdM)))
  case roundOk => exact psJobMk .traceNormInt hf c.t h0 h0 h0
  all_goals exact psConst oneJob

/-- `jobBinFinish` is computable in polynomial space. -/
theorem jobBinFinish_ps {encG : GaussianInt ↪ List Bool}
    (hG : ∀ z, encG z = encProd encIntBin encIntBin (z.re, z.im)) :
    ComputableInPolySpace (fun ((sp, j), (z₁, z₂)) => jobBinFinish sp j z₁ z₂)
      (encProd (encProd encSolverParams encJob) (encProd encG encG)) encG := by
  have hp := psFst (encProd encSolverParams encJob) (encProd encG encG)
  have hzs := psSnd (encProd encSolverParams encJob) (encProd encG encG)
  have hsp := (psFst encSolverParams encJob).comp hp
  have c := JobCert.of_ps ((psSnd encSolverParams encJob).comp hp)
  have hz1 := (psFst encG encG).comp hzs
  have hz2 := (psSnd encG encG).comp hzs
  have hdM := psMap (encSolverParams_dM_polyTime .id') hsp
  have h2p := psMap (encSolverParams_twoP_polyTime .id') hsp
  have h2pZ := psMap ComputableInPolyTime.intBin_natCast h2p
  have h22pZ := psMap ComputableInPolyTime.intBin_natCast (psMul h2p h2p)
  have h2sZ := psMap ComputableInPolyTime.intBin_natCast
    (psMap (encSolverParams_twoShr_polyTime .id') hsp)
  have heN := psMap (encSolverParams_epsNum_polyTime .id') hsp
  have heD := psMap ComputableInPolyTime.intBin_natCast
    (psMap (encSolverParams_epsDen_polyTime .id') hsp)
  have hz1re := psMap (gInt_re_pt hG) hz1
  refine (psCasesAll allJobTags mem_allJobTags .constOne c.tag
    (f := fun tg ((sp, j), (z₁, z₂)) => jobBinFinish sp { j with tag := tg } z₁ z₂)
    fun tg => ?_).congr fun _ => rfl
  cases tg <;> dsimp only [jobBinFinish]
  case sum => exact psMap2 (gInt_add_pt hG) hz1 hz2
  case logPot => exact psMap2 (gInt_tdiv_pt hG) (psMap2 (gInt_zsmul_pt hG) heN hz1) heD
  case state =>
    exact psIte (psMap2 ComputableInPolyTime.intBin_le hz1re (psConst 0)) (psConst 0)
      (psMap2 (gInt_tdiv_pt hG) (psMap2 (gInt_zsmul_pt hG) h2pZ hz2) hz1re)
  case diff => exact psMap2 (gInt_sub_pt hG) hz1 hz2
  case ns =>
    exact psIte (psEq c.k (psConst 0)) (psMap2 (gInt_tdiv_pt hG) hz1 (psConst 2))
      (psMap2 (gInt_tdiv_pt hG)
        (psMap2 (gInt_sub_pt hG)
          (psMap2 (gInt_zsmul_pt hG)
            (psMap2 ComputableInPolyTime.intBin_mul (psConst 3) h22pZ) hz1) hz2)
        (psMap2 ComputableInPolyTime.intBin_mul (psConst 2) h22pZ))
  case signObs =>
    exact psMap2 (gInt_tdiv_pt hG)
      (psMap2 (gInt_zsmul_pt hG)
        (psMap2 ComputableInPolyTime.intBin_sub h2sZ (psConst 1)) hz1) h2sZ
  case gain =>
    exact (psAccBelow hG hsp hz1).ite
      (c.side.ite (psConst 0) hz2)
      (c.side.ite hz2 (psIte (psEq (psMod c.i hdM) (psMod c.j hdM))
        (psMap (gInt_neg_pt hG) hz2) (psConst 0)))
  case roundOk =>
    exact (psRoundPass hG hsp hz1 hz2).ite (psConst 1) (psConst 0)
  all_goals exact psConst 0

/-- `jobDotLen` is computable in polynomial space. -/
theorem jobDotLen_ps :
    ComputableInPolySpace (fun q : SolverParams × Job => jobDotLen q.1 q.2)
      (encProd encSolverParams encJob) encNat := by
  have hsp := psFst encSolverParams encJob
  have c := JobCert.of_ps (psSnd encSolverParams encJob)
  have hdV := psMap (encSolverParams_dV_polyTime .id') hsp
  have hdM := psMap (encSolverParams_dM_polyTime .id') hsp
  have hdVM := psMul hdV hdM
  have hd := c.side.ite hdM hdVM
  refine (psCasesAll allJobTags mem_allJobTags .constOne c.tag
    (f := fun tg q => jobDotLen q.1 { q.2 with tag := tg }) fun tg => ?_).congr fun _ => rfl
  cases tg <;> dsimp only [jobDotLen, sideDim]
  case acceptOp => exact hdVM
  case expTerm => exact psMul (psConst 2) hd
  case weight => exact psMap (encSolverParams_expOrder_polyTime .id') hsp
  case weightTrace => exact hd
  case ptXi => exact hdM
  case chan1 => exact hdM
  case chan1Pre => exact psMul hdM hdM
  case nsSq => exact hdV
  case nsCube => exact hdV
  case initAdj => exact psMul hdM (psMul hdV hdV)
  case acceptInt => exact psMul hdVM hdVM
  case traceNormInt => exact psMul hdV hdV
  case decides => exact psMap (encSolverParams_rounds_polyTime .id') hsp
  all_goals exact psConst 0

/-- `jobDotQL` and `jobDotQR` are computable in polynomial space. -/
theorem jobDotQ_ps :
    ComputableInPolySpace (fun ((sp, j), ℓ) => jobDotQL sp j ℓ)
      (encProd (encProd encSolverParams encJob) encNat) encJob ∧
    ComputableInPolySpace (fun ((sp, j), ℓ) => jobDotQR sp j ℓ)
      (encProd (encProd encSolverParams encJob) encNat) encJob := by
  let e := encProd (encProd encSolverParams encJob) encNat
  have hp := psFst (encProd encSolverParams encJob) encNat
  have hsp := (psFst encSolverParams encJob).comp hp
  have c := JobCert.of_ps ((psSnd encSolverParams encJob).comp hp)
  have hℓ := psSnd (encProd encSolverParams encJob) encNat
  have hdV := psMap (encSolverParams_dV_polyTime .id') hsp
  have hdM := psMap (encSolverParams_dM_polyTime .id') hsp
  have h0 := psConst (encA := e) (encB := encNat) 0
  have hf := psConst (encA := e) (encB := encBool) false
  have hdVM := psMul hdV hdM
  have hdV2 := psMul hdV hdV
  have hrem := psMod hℓ hdV2
  have hd := c.side.ite hdM hdVM
  have hkp := psSub c.k (psConst 1)
  refine ⟨(psCasesAll allJobTags mem_allJobTags .constOne c.tag
      (f := fun tg ((sp, j), ℓ) => jobDotQL sp { j with tag := tg } ℓ) fun tg => ?_).congr
      fun _ => rfl,
    (psCasesAll allJobTags mem_allJobTags .constOne c.tag
      (f := fun tg ((sp, j), ℓ) => jobDotQR sp { j with tag := tg } ℓ) fun tg => ?_).congr
      fun _ => rfl⟩
  · cases tg <;> dsimp only [jobDotQL, sideDim]
    case acceptOp => exact psJobMk .step1AccStar hf h0 h0 hℓ c.i
    case expTerm =>
      exact psIte (psLt hℓ hd) (psJobMk .logPot c.side c.t h0 c.i hℓ)
        (psJobMk .expTerm c.side c.t hkp c.i (psSub hℓ hd))
    case chan1Pre =>
      exact psJobMk .step0Pair hf h0 c.k
        (psAdd (psMul c.i hdM) (psDiv hℓ hdM)) (psAdd (psMul c.j hdM) (psMod hℓ hdM))
    case nsSq => exact psJobMk .ns hf c.t c.k c.i hℓ
    case nsCube => exact psJobMk .nsSq hf c.t c.k c.i hℓ
    case initAdj =>
      exact psJobMk .step0Pair hf h0 (psDiv hℓ hdV2)
        (psAdd (psMul (psMod hrem hdV) hdM) c.j) (psAdd (psMul (psDiv hrem hdV) hdM) c.i)
    case acceptInt => exact psJobMk .acceptOp hf h0 h0 (psDiv hℓ hdVM) (psMod hℓ hdVM)
    case traceNormInt => exact psJobMk .signObs hf c.t h0 (psDiv hℓ hdV) (psMod hℓ hdV)
    all_goals exact psConst oneJob
  · cases tg <;> dsimp only [jobDotQR, sideDim]
    case acceptOp => exact psJobMk .step1Entry hf h0 h0 hℓ c.j
    case expTerm =>
      exact psIte (psLt hℓ hd) (psJobMk .expTerm c.side c.t hkp hℓ c.j)
        (psJobMk .logPot c.side c.t h0 (psSub hℓ hd) c.j)
    case weight => exact psJobMk .expTerm c.side c.t hℓ c.i c.j
    case weightTrace => exact psJobMk .weight c.side c.t h0 hℓ hℓ
    case ptXi =>
      exact psJobMk .state hf c.t h0 (psAdd (psMul c.i hdM) hℓ) (psAdd (psMul c.j hdM) hℓ)
    case chan1Pre => exact psJobMk .state (psConst true) c.t h0 (psDiv hℓ hdM) (psMod hℓ hdM)
    case chan1 => exact psJobMk .chan1Pre hf c.t hℓ c.i c.j
    case nsSq => exact psJobMk .ns hf c.t c.k hℓ c.j
    case nsCube => exact psJobMk .ns hf c.t c.k hℓ c.j
    case initAdj => exact psJobMk .signObs hf c.t h0 (psDiv hrem hdV) (psMod hrem hdV)
    case acceptInt => exact psJobMk .state hf c.t h0 (psMod hℓ hdVM) (psDiv hℓ hdVM)
    case traceNormInt => exact psJobMk .diff hf c.t h0 (psMod hℓ hdV) (psDiv hℓ hdV)
    case decides => exact psJobMk .roundOk hf hℓ h0 h0 h0
    all_goals exact psConst oneJob

/-- `jobDotDiv` is computable in polynomial space. -/
theorem jobDotDiv_ps :
    ComputableInPolySpace (fun q : SolverParams × Job => jobDotDiv q.1 q.2)
      (encProd encSolverParams encJob) encIntBin := by
  have hsp := psFst encSolverParams encJob
  have c := JobCert.of_ps (psSnd encSolverParams encJob)
  have h2p := psMap (encSolverParams_twoP_polyTime .id') hsp
  have h2pZ := psMap ComputableInPolyTime.intBin_natCast h2p
  have h22pZ := psMap ComputableInPolyTime.intBin_natCast (psMul h2p h2p)
  have hkZ := psMap ComputableInPolyTime.intBin_natCast c.k
  refine (psCasesAll allJobTags mem_allJobTags .constOne c.tag
    (f := fun tg q => jobDotDiv q.1 { q.2 with tag := tg }) fun tg => ?_).congr fun _ => rfl
  cases tg <;> dsimp only [jobDotDiv]
  case acceptOp => exact h2pZ
  case acceptInt => exact h2pZ
  case traceNormInt => exact h2pZ
  case expTerm =>
    exact psMap2 ComputableInPolyTime.intBin_mul
      (psMap2 ComputableInPolyTime.intBin_mul (psConst 2) hkZ) h2pZ
  case chan1Pre => exact h22pZ
  case initAdj => exact h22pZ
  all_goals exact psConst 1

end MMWUSyntax

end Cslib.Quantum.FixedPointMMWU.Internal
