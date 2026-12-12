/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.FAEST.Conversion
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck
public import CslibFrontier.Crypto.Protocols.VOLE.MaskedMulCheck
public import CslibFrontier.Crypto.Protocols.VOLE.ROExtractor
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SumRing

/-!
# Arbitrary-degree FAEST QuickSilver soundness and concrete field VOLE bounds

This module combines two tightly coupled layers:

1. **Arbitrary-degree batched QuickSilver soundness over FAEST bit-matrix VOLE:** lifts
   `Cslib.Crypto.FAEST.convertExpandedRows` and `Cslib.Crypto.FAEST.verifierRows` into any
   characteristic-`2` finite field `F` via bit projections over a leaf-challenge basis
   `beta : Fin d → F` and block basis `betaW : Fin wBits → F`, proving honest completeness and
   unconditional `VOLEITHSoundnessError` (`t / |F| + d_zk / |C_qs|`) for single-round scalar-power
   batched degree-`≤ d_zk` polynomial circuit checks (`qsScalarBatchCheckRel`).
2. **Concrete-security game bounds and tightness:** lifts the exact `PMF` soundness and full-view
   simulation theorems of `CslibFrontier.Crypto.Protocols.VOLE.MulCheck`,
   `CslibFrontier.Crypto.Protocols.VOLE.MaskedMulCheck`, and `qsScalarBatchCheckRel` into canonical
   `Game.SuccWithin` and `Game.IndistinguishableWithin` statements over arbitrary adversary classes
   and resource predicates `Within`, with an explicit `voleTwoRootAdv` non-vacuity lower bound.

## Scope and model boundaries

* **Single repetition over a flat `2^d`-leaf commitment (`VOLE.ROExtractor` model)**:
  `qsScalarBatchCheckRel_voleithSoundnessError` and `qsScalarBatchCheckGame` inherit
  `ROExtractor`'s single-repetition flat `2^d`-leaf tree model (`VOLEITHSoundnessError`) rather
  than `τ`-fold parallel repetitions. Injectivity of `fun c => faestChallengeF beta (idxOfC c)`
  bounds `|C_qs| ≤ 2^d`, so `d_zk / |C_qs| ≥ d_zk / 2^d` for a single repetition.
* **Single Fiat–Shamir round without zero-knowledge masking**: the prover commits its unbatched
  coefficient matrix `preMsg : Fin t → Fin d_zk → F` up front and `(c, χ) : C_qs × F` is drawn
  together, rather than two-round masked QuickSilver/FAEST batching. Soundness is parameterized by
  an arbitrary caller-supplied degree-`≤ d_zk` constraint map detecting witness mismatches; it does
  not construct a circuit arithmetization, PPT certificate, or QROM reduction.
* **Ideal hidden-key algebraic checks (`voleMulCheckGame`, `voleBatchMulCheckGame`)** and
  **single-session adaptive view simulation (`maskedMulCheck_indistinguishableWithin`)**: ideal
  correlation bounds without end-to-end VOLE-ZK, shared-`Δ` sequential security, or runtime bounds.

## Main definitions

* `liftBitBlocks`, `faestMaskVec`, `faestAdjustedTags`, `faestChallengeF`: `FAEST.Conversion`
  bit-block embedding into `[CommSemiring F]` and `F`-linear tag adjustment.
* `honestQSPreMsg`, `qsScalarBatchCheckRel`: honest pre-challenge coefficient matrix and
  scalar-power batched QuickSilver verifier check.
* `Cslib.Crypto.Protocols.VOLE.VOLEMulAdv`, `Cslib.Crypto.Protocols.VOLE.voleMulCheckGame`,
  `Cslib.Crypto.Protocols.VOLE.voleTwoRootAdv`: unbatched multiplication game and tight adversary.
* `Cslib.Crypto.Protocols.VOLE.VOLEBatchMulAdv`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheckGame`: batched multiplication soundness game.
* `Cslib.Crypto.Protocols.VOLE.QSScalarBatchAdv`,
  `Cslib.Crypto.Protocols.VOLE.qsScalarBatchCheckGame`: scalar-power batched QuickSilver game.

## Main results

* `faestChallengeF_injective_of_linearIndependent`, `qsScalarBatchCheckRel_complete`,
  `qsScalarBatchCheckRel_voleithSoundnessError`: FAEST challenge injectivity, completeness, and
  `t / |F| + d_zk / |C_qs|` `VOLEITHSoundnessError`.
* `Cslib.Crypto.Protocols.VOLE.succProbability_voleMulCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleMulCheck_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_voleBatchMulCheckGame_le_mixture`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_voleBatchMulCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheck_succWithin_mixture`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheck_succWithin`: concrete multiplication bounds.
* `Cslib.Crypto.Protocols.VOLE.maskedMulCheck_indistinguishableWithin`: concrete `0`-error
  adaptive receiver simulation in `voleWorld`.
* `Cslib.Crypto.Protocols.VOLE.qsScalarBatchCheck_succWithin`: concrete `t / |F| + d_zk / |C_qs|`
  QuickSilver soundness bound.
* `Cslib.Crypto.Protocols.VOLE.succProbability_voleMulCheckGame_twoRoot_eq`,
  `Cslib.Crypto.Protocols.VOLE.not_voleMulCheck_succWithin_lt`: non-vacuity tightness witness.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4 (Lemma 4,
  pp. 19–20) and Appendix B.1 (p. 46).
* [C. Baum et al., *FAEST: Algorithm Specifications*, version 1.0][BaumEtAl2023FAEST],
  Section 2.3.2.
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], Section 5.4,
  Figure 5.6 and Proposition 5.2 (`convertExpandedRows_correlation`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

section HigherDegreeSoundness

open Cslib Cslib.Probability Cslib.Crypto.FAEST
open scoped BigOperators ENNReal NNReal

/-- Lift a binary bit-string `bs : BitString rowLen` via `wBits`-bit blocks and field basis
`betaW : Fin wBits → F` into `Fin n → F`. -/
@[expose] def liftBitBlocks {F : Type} [CommSemiring F] {rowLen n wBits : ℕ}
    (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (bs : BitString rowLen) : Fin n → F :=
  fun i => ∑ b : Fin wBits, BitString.bitVal F (bs (wirePos i b)) * betaW b

/-- Reconstruct a prover's mask vector `v : Fin n → F` from expanded FAEST rows via bit-basis
`beta : Fin d → F` and block-basis `betaW : Fin wBits → F`. -/
@[expose] def faestMaskVec {F : Type} [CommSemiring F] {d rowLen n wBits : ℕ}
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (rows : Fin (2 ^ d) → BitString rowLen) : Fin n → F :=
  fun i => ∑ b : Fin wBits,
    (∑ j : Fin d,
      BitString.bitVal F ((convertExpandedRows d rows).columns j (wirePos i b)) * beta j) *
      betaW b

/-- Receiver-adjusted field tags computed strictly from verifier columns `cols`, correction
bits `dCorr`, basis `beta`, and challenge field element `deltaF`. -/
@[expose] def faestAdjustedTags {F : Type} [CommSemiring F] {d rowLen n wBits : ℕ}
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (cols : Fin d → BitString rowLen) (dCorr : BitString rowLen) (deltaF : F) : Fin n → F :=
  fun i => ∑ b : Fin wBits,
    ((∑ j : Fin d, BitString.bitVal F (cols j (wirePos i b)) * beta j) +
      BitString.bitVal F (dCorr (wirePos i b)) * deltaF) * betaW b

/-- Challenge field element encoded from `idx : Fin (2 ^ d)` and basis `beta : Fin d → F`. -/
@[expose] def faestChallengeF {F : Type} [CommSemiring F] {d : ℕ}
    (beta : Fin d → F) (idx : Fin (2 ^ d)) : F :=
  ∑ j : Fin d, BitString.bitVal F ((BitString.equivFin d).symm idx j) * beta j

/-- When `beta : Fin d → F` is `ZMod 2`-linearly independent in a `ZMod 2`-module semiring `F`,
the challenge map `faestChallengeF beta : Fin (2 ^ d) → F` is injective. -/
theorem faestChallengeF_injective_of_linearIndependent {F : Type}
    [CommSemiring F] [Module (ZMod 2) F] {d : ℕ} {beta : Fin d → F}
    (hlin : LinearIndependent (ZMod 2) beta) :
    Function.Injective (faestChallengeF beta) := by
  intro idx₁ idx₂ heq
  let c₁ : Fin d → ZMod 2 :=
    fun j => BitString.bitVal (ZMod 2) ((BitString.equivFin d).symm idx₁ j)
  let c₂ : Fin d → ZMod 2 :=
    fun j => BitString.bitVal (ZMod 2) ((BitString.equivFin d).symm idx₂ j)
  have hsum : ∑ j : Fin d, c₁ j • beta j = ∑ j : Fin d, c₂ j • beta j := by
    have hcoeff (x : Fin (2 ^ d)) :
        faestChallengeF beta x =
          ∑ j : Fin d,
            BitString.bitVal (ZMod 2) ((BitString.equivFin d).symm x j) • beta j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases (BitString.equivFin d).symm x j <;> simp
    simpa only [hcoeff] using heq
  have hcomb :
      Finsupp.linearCombination (ZMod 2) beta (Finsupp.equivFunOnFinite.symm c₁) =
        Finsupp.linearCombination (ZMod 2) beta (Finsupp.equivFunOnFinite.symm c₂) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hsum
  have hfg : Finsupp.equivFunOnFinite.symm c₁ = Finsupp.equivFunOnFinite.symm c₂ := hlin hcomb
  have hc : c₁ = c₂ := Finsupp.equivFunOnFinite.symm.injective hfg
  apply (BitString.equivFin d).symm.injective
  funext j
  exact BitString.bitVal_zmod_two_injective (congrFun hc j)

private theorem faestAdjustedTags_eq_wire_mul_add_mask {F : Type} [CommRing F] [CharP F 2]
    {d rowLen n wBits : ℕ} (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen) (idx : Fin (2 ^ d)) :
    faestAdjustedTags beta betaW wirePos
        (convertExpandedRows d (verifierRows rows idx)).columns dCorr
        (faestChallengeF beta idx) =
      fun i => liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u) i *
          faestChallengeF beta idx +
        faestMaskVec beta betaW wirePos rows i := by
  funext i
  simp only [faestAdjustedTags, liftBitBlocks, faestMaskVec, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hbit_u :
      BitString.bitVal F ((dCorr + (convertExpandedRows d rows).u) (wirePos i b)) =
        BitString.bitVal F (dCorr (wirePos i b)) +
          BitString.bitVal F ((convertExpandedRows d rows).u (wirePos i b)) := by
    rw [Pi.add_apply, Bool.add_eq_xor]
    exact BitString.bitVal_xor_of_char_two _ _
  have hmul (a b : Bool) : BitString.bitVal F (a * b) =
      BitString.bitVal F a * BitString.bitVal F b := by
    cases a <;> cases b <;> simp [Bool.mul_eq_and]
  have hcol_sum :
      (∑ j : Fin d, BitString.bitVal F
          ((convertExpandedRows d (verifierRows rows idx)).columns j (wirePos i b)) * beta j) =
        BitString.bitVal F ((convertExpandedRows d rows).u (wirePos i b)) *
            faestChallengeF beta idx +
          ∑ j : Fin d,
            BitString.bitVal F ((convertExpandedRows d rows).columns j (wirePos i b)) *
              beta j := by
    simp only [faestChallengeF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcorr := congrFun (convertExpandedRows_correlation rows idx j) (wirePos i b)
    change BitString.bitVal F
        ((convertExpandedRows d (verifierRows rows idx)).columns j (wirePos i b)) *
        beta j = _
    rw [hcorr, Pi.add_apply, Bool.add_eq_xor, BitString.bitVal_xor_of_char_two, hmul]
    ring
  rw [hcol_sum, hbit_u]
  sum_ring [add_mul]

/-- Honest QuickSilver lower-degree coefficient matrix `PreMsg : Fin t → Fin d_zk → F` computed
from expanded prover rows and correction vector `dCorr`. -/
@[expose] noncomputable def honestQSPreMsg {F Stmt : Type} [CommRing F]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen) :
    Fin t → Fin d_zk → F :=
  fun j k =>
    (qsHomogPoly d_zk (constraints stmt j)
      (liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u))
      (faestMaskVec beta betaW wirePos rows)).coeff k

/-- Single-round scalar-power batched QuickSilver VOLEitH verifier predicate over `[CharP F 2]`
and challenge space `C_qs × F`.

This models a simplified single-round batch check in which the unbatched per-constraint
coefficient matrix `preMsg : Fin t → Fin d_zk → F` is committed prior to sampling the combined
challenge `delta = (c, χ) : C_qs × F` (with `Δ = faestChallengeF beta (idxOfC c)` and no
zero-knowledge mask), rather than a two-round batching flow in which `χ` is drawn before the
batched polynomial response and before revealing `Δ`. -/
@[expose] noncomputable def qsScalarBatchCheckRel {F C_qs Stmt : Type} [Field F] [DecidableEq F]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (idxOfC : C_qs → Fin (2 ^ d)) (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (stmt : Stmt) (cols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : Fin t → Fin d_zk → F) (delta : C_qs × F) : Bool :=
  let deltaF := faestChallengeF beta (idxOfC delta.1)
  let q' := faestAdjustedTags beta betaW wirePos cols dCorr deltaF
  let lhs : F := ∑ j : Fin t,
    quickSilverWeight delta.2 j * qsHomogVerifierValue d_zk (constraints stmt j) deltaF q'
  let aBatch : Fin d_zk → F := fun k => ∑ j : Fin t, quickSilverWeight delta.2 j * preMsg j k
  decide (lhs = qsPolySum d_zk aBatch deltaF)

private theorem qsWeightedCheck_eq_qsHomogPoly_eval {F : Type} [Field F] [CharP F 2]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (beta : Fin d → F) (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Fin t → MvPolynomial (Fin n) F)
    (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (idx : Fin (2 ^ d)) (weights : Fin t → F) :
    (∑ j : Fin t, weights j * qsHomogVerifierValue d_zk (constraints j)
        (faestChallengeF beta idx)
        (faestAdjustedTags beta betaW wirePos
          (convertExpandedRows d (verifierRows rows idx)).columns dCorr
          (faestChallengeF beta idx))) =
      (∑ j : Fin t, Polynomial.C (weights j) * qsHomogPoly d_zk (constraints j)
        (liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u))
        (faestMaskVec beta betaW wirePos rows)).eval (faestChallengeF beta idx) := by
  rw [faestAdjustedTags_eq_wire_mul_add_mask]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, eval_qsHomogPoly]

private theorem qsPolySum_linearComb {F : Type} [CommRing F] {t d_zk : ℕ}
    (weights : Fin t → F) (preMsg : Fin t → Fin d_zk → F) (deltaF : F) :
    qsPolySum d_zk (fun k => ∑ j : Fin t, weights j * preMsg j k) deltaF =
      ∑ j : Fin t, weights j * qsPolySum d_zk (preMsg j) deltaF := by
  sum_ring [qsPolySum]

/-- Honest QuickSilver completeness for `qsScalarBatchCheckRel`: when every constraint in
`constraints stmt` vanishes on the lifted witness vector, `honestQSPreMsg` passes on every
challenge `delta : C_qs × F`. -/
theorem qsScalarBatchCheckRel_complete {F C_qs Stmt : Type} [Field F] [DecidableEq F] [CharP F 2]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (idxOfC : C_qs → Fin (2 ^ d)) (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (hdeg : ∀ stmt j, (constraints stmt j).totalDegree ≤ d_zk)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen) (dCorr : BitString rowLen)
    (hvanish : ∀ j : Fin t,
      MvPolynomial.eval (liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u))
        (constraints stmt j) = 0)
    (delta : C_qs × F) :
    qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints stmt
        (convertExpandedRows d (verifierRows rows (idxOfC delta.1))).columns dCorr
        (honestQSPreMsg d_zk beta betaW wirePos constraints stmt rows dCorr) delta = true := by
  dsimp only [qsScalarBatchCheckRel]
  refine decide_eq_true ?_
  let w := liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u)
  let v := faestMaskVec beta betaW wirePos rows
  let deltaF := faestChallengeF beta (idxOfC delta.1)
  let c : VOLECorrelation F n := { u := 0, v := v, delta := deltaF, w := v }
  have hc : c.Valid := fun i => by simp [c]
  have hadj :
      faestAdjustedTags beta betaW wirePos
          (convertExpandedRows d (verifierRows rows (idxOfC delta.1))).columns dCorr deltaF =
        voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta := by
    rw [faestAdjustedTags_eq_wire_mul_add_mask]
    funext i
    simp [c, voleAdjustReceiver, voleCommitWitness, w, v, deltaF, add_comm]
  rw [hadj, qsPolySum_linearComb]
  refine Finset.sum_congr rfl fun j _ => congrArg (quickSilverWeight delta.2 j * ·) ?_
  exact show
      qsHomogVerifierValue d_zk (constraints stmt j) deltaF
          (voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta) =
        qsPolySum d_zk
          (fun k => (qsHomogPoly d_zk (constraints stmt j) w v).coeff k)
          deltaF by
    simpa [c] using qsHomogVerifierValue_complete (hdeg stmt j) w c hc (hvanish j)

/-- Proves `VOLEITHSoundnessError` for `qsScalarBatchCheckRel` from
`HigherDegreeCheck.toOuterMeasure_qsHomogScalarBatch_le` over any finite `[CharP F 2]` field `F`,
injective leaf-challenge embedding `faestChallengeF beta ∘ idxOfC` (which requires `|C_qs| ≤ 2^d`),
and arbitrary caller-supplied degree-`≤ d_zk` constraint system encoding `Rel` (`hEncode`). -/
theorem qsScalarBatchCheckRel_voleithSoundnessError {F C_qs Stmt Wit : Type}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Fintype C_qs] [Nonempty C_qs]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool)
    (idxOfC : C_qs → Fin (2 ^ d))
    (beta : Fin d → F)
    (hinj : Function.Injective (fun c : C_qs => faestChallengeF beta (idxOfC c)))
    (betaW : Fin wBits → F) (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (hdeg : ∀ stmt j, (constraints stmt j).totalDegree ≤ d_zk)
    (hEncode : ∀ stmt raw, Rel stmt (decWit raw) = false →
      ∃ j : Fin t, MvPolynomial.eval (liftBitBlocks betaW wirePos raw) (constraints stmt j) ≠ 0) :
    VOLEITHSoundnessError decWit (fun delta : C_qs × F => idxOfC delta.1) Rel
      (qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints)
      ((t : ℝ≥0) / (Fintype.card F : ℝ≥0) + (d_zk : ℝ≥0) / (Fintype.card C_qs : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hRelFalse
  let ι : C_qs ↪ F := ⟨fun c => faestChallengeF beta (idxOfC c), hinj⟩
  let w := liftBitBlocks betaW wirePos (dCorr + (convertExpandedRows d rows).u)
  let v := faestMaskVec beta betaW wirePos rows
  have hfalse : ∃ j : Fin t, MvPolynomial.eval w (constraints stmt j) ≠ 0 :=
    hEncode stmt _ hRelFalse
  have hqs := toOuterMeasure_qsHomogScalarBatch_le ι (constraints stmt) (hdeg stmt) w v hfalse
    fun chi => PMF.pure fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k
  have hpred (c : C_qs) (chi : F) :
      qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints stmt
          (convertExpandedRows d (verifierRows rows (idxOfC c))).columns dCorr preMsg (c, chi) =
        decide ((∑ j : Fin t, Polynomial.C (quickSilverWeight chi j) *
            qsHomogPoly d_zk (constraints stmt j) w v).eval (ι c) =
          qsPolySum d_zk (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k) (ι c)) := by
    simp only [qsScalarBatchCheckRel, ι, Function.Embedding.coeFn_mk]
    rw [qsWeightedCheck_eq_qsHomogPoly_eval]
  have hmeas_eq :
      (PMF.uniformOfFintype (C_qs × F)).toOuterMeasure
          {delta : C_qs × F | qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints stmt
            (convertExpandedRows d (verifierRows rows (idxOfC delta.1))).columns dCorr preMsg
            delta = true} =
        (do
          let chi ← PMF.uniformOfFintype F
          let reply ← PMF.pure (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k)
          let c ← PMF.uniformOfFintype C_qs
          let P_batch := ∑ j : Fin t,
            Polynomial.C (quickSilverWeight chi j) * qsHomogPoly d_zk (constraints stmt j) w v
          return decide (P_batch.eval (ι c) = qsPolySum d_zk reply (ι c))).toOuterMeasure
          {true} := by
    let pred : F → C_qs → Bool := fun chi c =>
      decide ((∑ j : Fin t, Polynomial.C (quickSilverWeight chi j) *
          qsHomogPoly d_zk (constraints stmt j) w v).eval (ι c) =
        qsPolySum d_zk (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k) (ι c))
    have hrhs :
        (do
          let chi ← PMF.uniformOfFintype F
          let reply ← PMF.pure (fun k => ∑ j : Fin t, quickSilverWeight chi j * preMsg j k)
          let c ← PMF.uniformOfFintype C_qs
          let P_batch := ∑ j : Fin t,
            Polynomial.C (quickSilverWeight chi j) * qsHomogPoly d_zk (constraints stmt j) w v
          return decide (P_batch.eval (ι c) = qsPolySum d_zk reply (ι c))) =
          (PMF.uniformOfFintype (F × C_qs)).map (fun p => pred p.1 p.2) := by
      simpa only [pred, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        ← PMF.bind_pure_comp, Function.comp_def] using PMF.uniformOfFintype_bind_map pred
    rw [hrhs, ← PMF.uniformOfFintype_map_equiv (Equiv.prodComm C_qs F), PMF.map_comp,
      PMF.toOuterMeasure_map_apply]
    congr 1
    ext ⟨c, chi⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Function.comp_def,
      Equiv.prodComm_apply, Prod.swap_prod_mk, pred]
    rw [hpred c chi]
  have hcast :
      ((t : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (d_zk : ℝ≥0∞) / (Fintype.card C_qs : ℝ≥0∞)) =
        (((t : ℝ≥0) / (Fintype.card F : ℝ≥0) +
          (d_zk : ℝ≥0) / (Fintype.card C_qs : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast]
  exact hcast ▸ (hmeas_eq.trans_le hqs)

end HigherDegreeSoundness

section ConcreteBounds

open Cslib.Crypto Cslib.Crypto.FAEST Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open scoped ENNReal NNReal

/-! ### Single multiplication check (`2 / |F|`) -/

/-- Randomized sender strategy fixing values, masks, and affine reply coefficients before seeing
the receiver's secret VOLE key `Δ`. -/
structure VOLEMulAdv (F S : Type) where
  /-- Sender internal state distribution. -/
  sender : PMF S
  /-- Left input wire value chosen by state `s`. -/
  x : S → F
  /-- Right input wire value chosen by state `s`. -/
  y : S → F
  /-- Claimed product wire value chosen by state `s`. -/
  z : S → F
  /-- Mask on the left wire chosen by state `s`. -/
  vX : S → F
  /-- Mask on the right wire chosen by state `s`. -/
  vY : S → F
  /-- Mask on the product wire chosen by state `s`. -/
  vZ : S → F
  /-- Linear coefficient `a` in the multiplication check reply. -/
  a : S → F
  /-- Constant coefficient `b` in the multiplication check reply. -/
  b : S → F

/-- Soundness experiment for a single `VOLEMulAdv` claim: returns `true` iff a false product
`x * y ≠ z` passes the receiver's affine check under an independent uniform key `Δ`. -/
@[expose] noncomputable def voleMulCheckGame {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    (c : VOLEMulAdv F S) : Game := do
  let s ← c.sender
  let delta ← PMF.uniformOfFintype F
  return decide (c.x s * c.y s ≠ c.z s ∧
    (c.x s * delta + c.vX s) * (c.y s * delta + c.vY s) -
      (c.z s * delta + c.vZ s) * delta = c.a s * delta + c.b s)

/-- Concrete `2 / |F|` soundness bound on `voleMulCheckGame`. -/
theorem succProbability_voleMulCheckGame_le {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    (c : VOLEMulAdv F S) :
    Game.succProbability (voleMulCheckGame c) ≤ 2 / (Fintype.card F : ℝ≥0) := by
  have hmap : voleMulCheckGame c =
      (do let s ← c.sender; let delta ← PMF.uniformOfFintype F; return (s, delta)).map
        fun r : S × F => decide (c.x r.1 * c.y r.1 ≠ c.z r.1 ∧
          (c.x r.1 * r.2 + c.vX r.1) * (c.y r.1 * r.2 + c.vY r.1) -
            (c.z r.1 * r.2 + c.vZ r.1) * r.2 = c.a r.1 * r.2 + c.b r.1) := by
    simp only [voleMulCheckGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have hle : (voleMulCheckGame c) true ≤ 2 / (Fintype.card F : ℝ≥0∞) := by
    rw [hmap, Probability.PMF.map_decide_apply_true]
    exact toOuterMeasure_voleMulCheck_bind_le c.sender c.x c.y c.z c.vX c.vY c.vZ c.a c.b
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Concrete `2 / |F|` `Game.SuccWithin` soundness of `voleMulCheckGame`:** for arbitrary field
family `F : ℕ → Type`, state type family `S : ℕ → Type`, adversary strategy schedule, and
admissibility predicate `Within`. -/
theorem voleMulCheck_succWithin {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {S : ℕ → Type} (strategy : Adversary → ∀ κ, VOLEMulAdv (F κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleMulCheckGame (strategy A κ))
      Within (fun κ _ => 2 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ _ A _ => succProbability_voleMulCheckGame_le (strategy A κ)

/-! ### Independent-weight batch multiplication check (`1/|F| + (1 - 1/|F|)*(2/|F|) ≤ 3/|F|`) -/

/-- Adaptive randomized sender strategy fixing wire values and masks before the receiver's public
weight vector `r : ι → F`, then producing a randomized affine reply `(a, b)` depending on `(s, r)`
before seeing `Δ`. -/
structure VOLEBatchMulAdv (F ι S : Type) where
  /-- Sender internal state distribution. -/
  sender : PMF S
  /-- Left input wire vector chosen by state `s`. -/
  x : S → ι → F
  /-- Right input wire vector chosen by state `s`. -/
  y : S → ι → F
  /-- Claimed product vector chosen by state `s`. -/
  z : S → ι → F
  /-- Left wire masks chosen by state `s`. -/
  vX : S → ι → F
  /-- Right wire masks chosen by state `s`. -/
  vY : S → ι → F
  /-- Product wire masks chosen by state `s`. -/
  vZ : S → ι → F
  /-- Adaptive randomized affine reply given sender state and public weights. -/
  reply : S → (ι → F) → PMF (F × F)

/-- Soundness experiment for an adaptive batched VOLE multiplication check. -/
@[expose] noncomputable def voleBatchMulCheckGame {F ι S : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c : VOLEBatchMulAdv F ι S) : Game := do
  let s ← c.sender
  let r ← PMF.uniformOfFintype (ι → F)
  let ab ← c.reply s r
  let delta ← PMF.uniformOfFintype F
  return decide ((∃ i, c.x s i * c.y s i ≠ c.z s i) ∧
    ∑ i, r i * ((c.x s i * delta + c.vX s i) * (c.y s i * delta + c.vY s i) -
      (c.z s i * delta + c.vZ s i) * delta) = ab.1 * delta + ab.2)

/-- Concrete mixture soundness bound `(Fintype.card F : ℝ≥0)⁻¹ + (1 - (Fintype.card F : ℝ≥0)⁻¹) *
(2 / card F)` for `voleBatchMulCheckGame`. -/
theorem succProbability_voleBatchMulCheckGame_le_mixture {F ι S : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c : VOLEBatchMulAdv F ι S) :
    Game.succProbability (voleBatchMulCheckGame c) ≤
      (Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0)) := by
  have h := toOuterMeasure_voleMulCheck_batch_bind_le
    c.sender c.x c.y c.z c.vX c.vY c.vZ c.reply
  ennreal_to_nnreal [Game.succProbability, ← PMF.toOuterMeasure_apply_singleton,
    voleBatchMulCheckGame, ENNReal.toNNReal_sub] using h

/-- Simpler `3 / |F|` soundness bound for `voleBatchMulCheckGame`. -/
theorem succProbability_voleBatchMulCheckGame_le {F ι S : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c : VOLEBatchMulAdv F ι S) :
    Game.succProbability (voleBatchMulCheckGame c) ≤ 3 / (Fintype.card F : ℝ≥0) := by
  have h := toOuterMeasure_voleMulCheck_batch_bind_le_three_div
    c.sender c.x c.y c.z c.vX c.vY c.vZ c.reply
  ennreal_to_nnreal [Game.succProbability, ← PMF.toOuterMeasure_apply_singleton,
    voleBatchMulCheckGame] using h

/-- **Concrete mixture `Game.SuccWithin` bound for batched multiplication checks.** -/
theorem voleBatchMulCheck_succWithin_mixture {Adversary Resource : Type*}
    {F ι S : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    (strategy : Adversary → ∀ κ, VOLEBatchMulAdv (F κ) (ι κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleBatchMulCheckGame (strategy A κ)) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹ +
        (1 - (Fintype.card (F κ) : ℝ≥0)⁻¹) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  fun κ _ A _ => succProbability_voleBatchMulCheckGame_le_mixture (strategy A κ)

/-- **Concrete `3 / |F|` `Game.SuccWithin` bound for batched multiplication checks.** -/
theorem voleBatchMulCheck_succWithin {Adversary Resource : Type*}
    {F ι S : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    (strategy : Adversary → ∀ κ, VOLEBatchMulAdv (F κ) (ι κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleBatchMulCheckGame (strategy A κ)) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ _ A _ => succProbability_voleBatchMulCheckGame_le (strategy A κ)

/-! ### Adaptive masked multiplication view privacy & QuickSilver scalar-power batch soundness -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` adaptive receiver simulation** for
`maskedMulCheckReceiverView` in `voleWorld` against arbitrary distinguishers `Within`. -/
theorem maskedMulCheck_indistinguishableWithin {Resource : Type*} {Aux View : Type}
    {F ι : ℕ → Type} [∀ κ, CommRing (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    {n : ℕ → ℕ}
    (left right output : ∀ κ, ι κ → Fin (n κ))
    (V : ∀ κ, Aux → ProbOracleComp (voleReceiverSpec (F κ) (n κ + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec (F κ) (n κ + 1)))
        (maskedMulCheckSpec (F κ) (ι κ) (n κ)) View))
    (w : ∀ κ, Fin (n κ) → F κ) (z : Aux)
    (hw : ∀ κ i, w κ (left κ i) * w κ (right κ i) = w κ (output κ i))
    (Within : ℕ → Resource →
      (∀ κ, (F κ × (Fin (n κ + 1) → F κ)) ×
        Transcript (maskedMulCheckSpec (F κ) (ι κ) (n κ)) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (maskedMulCheckReceiverView (left κ) (right κ) (output κ) (V κ) (w κ) z).bind
        fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (maskedMulCheckReceiverSimulate (left κ) (right κ) (output κ)
        (V κ) z >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [maskedMulCheckReceiverView_eq_simulate (left κ) (right κ) (output κ) (V κ) (w κ) z (hw κ),
      ← ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- Bundled prover commitment `(stmt, rows, dCorr, preMsg)` for `qsScalarBatchCheckRel`. -/
structure QSScalarBatchAdv (F Stmt : Type) (d rowLen d_zk t : ℕ) where
  /-- Public statement claimed by the prover. -/
  stmt : Stmt
  /-- Prover's expanded commitment matrix rows before challenge selection. -/
  rows : Fin (2 ^ d) → BitString rowLen
  /-- Prover's witness correction vector. -/
  dCorr : BitString rowLen
  /-- Prover's pre-challenge lower-degree coefficient matrix. -/
  preMsg : Fin t → Fin d_zk → F

/-- Soundness experiment for `qsScalarBatchCheckRel` against a `QSScalarBatchAdv` commitment
over a uniform challenge pair `(c, χ) : C_qs × F`. -/
@[expose] noncomputable def qsScalarBatchCheckGame {F C_qs Stmt : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype C_qs] [Nonempty C_qs]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (idxOfC : C_qs → Fin (2 ^ d)) (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (adv : QSScalarBatchAdv F Stmt d rowLen d_zk t) : Game :=
  (PMF.uniformOfFintype (C_qs × F)).map fun delta =>
    qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints adv.stmt
      (convertExpandedRows d (verifierRows adv.rows (idxOfC delta.1))).columns
      adv.dCorr adv.preMsg delta

/-- **Concrete `t / |F| + d_zk / |C_qs|` `Game.SuccWithin` bound** for single-round scalar-power
batched QuickSilver checks (`qsScalarBatchCheckRel`). -/
theorem qsScalarBatchCheck_succWithin {Adversary Resource : Type*} {Stmt Wit : Type}
    {F C_qs : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, CharP (F κ) 2] [∀ κ, Fintype (C_qs κ)] [∀ κ, Nonempty (C_qs κ)]
    {d rowLen n wBits t : ℕ → ℕ} (d_zk : ℕ → ℕ)
    (decWit : ∀ κ, BitString (rowLen κ) → Wit) (Rel : Stmt → Wit → Bool)
    (idxOfC : ∀ κ, C_qs κ → Fin (2 ^ d κ)) (beta : ∀ κ, Fin (d κ) → F κ)
    (hinj : ∀ κ, Function.Injective (fun c : C_qs κ => faestChallengeF (beta κ) (idxOfC κ c)))
    (betaW : ∀ κ, Fin (wBits κ) → F κ)
    (wirePos : ∀ κ, Fin (n κ) → Fin (wBits κ) → Fin (rowLen κ))
    (constraints : ∀ κ, Stmt → Fin (t κ) → MvPolynomial (Fin (n κ)) (F κ))
    (hdeg : ∀ κ stmt j, (constraints κ stmt j).totalDegree ≤ d_zk κ)
    (hEncode : ∀ κ stmt raw, Rel stmt (decWit κ raw) = false →
      ∃ j : Fin (t κ),
        MvPolynomial.eval (liftBitBlocks (betaW κ) (wirePos κ) raw) (constraints κ stmt j) ≠ 0)
    (strategy : Adversary → ∀ κ, QSScalarBatchAdv (F κ) Stmt (d κ) (rowLen κ) (d_zk κ) (t κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A →
      Rel (strategy A κ).stmt
        (decWit κ ((strategy A κ).dCorr + (convertExpandedRows (d κ) (strategy A κ).rows).u)) =
        false) :
    Game.SuccWithin
      (fun A κ => qsScalarBatchCheckGame (d_zk κ) (idxOfC κ) (beta κ) (betaW κ)
        (wirePos κ) (constraints κ) (strategy A κ))
      Within
      (fun κ _ => (t κ : ℝ≥0) / (Fintype.card (F κ) : ℝ≥0) +
        (d_zk κ : ℝ≥0) / (Fintype.card (C_qs κ) : ℝ≥0)) := by
  intro κ r A hw
  have hsound := qsScalarBatchCheckRel_voleithSoundnessError (d_zk κ) (decWit κ) Rel
    (idxOfC κ) (beta κ) (hinj κ) (betaW κ) (wirePos κ) (constraints κ) (hdeg κ) (hEncode κ)
    (strategy A κ).stmt (strategy A κ).rows (strategy A κ).dCorr (strategy A κ).preMsg
    (hfalse κ r A hw)
  ennreal_to_nnreal [Game.succProbability, qsScalarBatchCheckGame,
    Probability.PMF.map_apply_eq_toOuterMeasure] using hsound

/-! ### Non-vacuity: `2 / |F|` tightness and strict lower-bound refutation -/

/-- Explicit cheating strategy claiming `1 * 1 = 0` with zero masks and reply `(1, 0)`: accepts
iff `Δ ^ 2 = Δ`, i.e. at `Δ ∈ {0, 1}`, achieving exact probability `2 / |F|` over any finite
field `F`. -/
@[expose] noncomputable def voleTwoRootAdv (F : Type) [Field F] : VOLEMulAdv F Unit where
  sender := PMF.pure ()
  x _ := 1
  y _ := 1
  z _ := 0
  vX _ := 0
  vY _ := 0
  vZ _ := 0
  a _ := 1
  b _ := 0

/-- Exact acceptance probability of `voleTwoRootAdv F`: `Game.succProbability` equals
`2 / |F|` over any finite field `F` (establishing tightness of `succProbability_voleMulCheckGame_le`
and non-vacuity of `voleMulCheck_succWithin`). -/
theorem succProbability_voleMulCheckGame_twoRoot_eq (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    Game.succProbability (voleMulCheckGame (voleTwoRootAdv F)) =
      2 / (Fintype.card F : ℝ≥0) := by
  have hev : (voleMulCheckGame (voleTwoRootAdv F)) =
      (PMF.uniformOfFintype F).map (fun delta : F => decide (delta = 0 ∨ delta = 1)) := by
    simp only [voleMulCheckGame, voleTwoRootAdv, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, one_ne_zero, ne_eq, not_false_eq_true, one_mul, add_zero, zero_mul, sub_zero,
      true_and, PMF.map]
    congr 1 with delta
    congr 2
    rw [decide_eq_decide]
    constructor
    · intro h
      have hfac : delta * (delta - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · rintro (rfl | rfl) <;> simp
  have houter : (voleMulCheckGame (voleTwoRootAdv F)) true =
      (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    classical
    rw [hev, Probability.PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype]
    have hset : (Finset.univ.filter fun delta : F => delta = 0 ∨ delta = 1) = {0, 1} := by
      ext delta; simp
    rw [show (Finset.univ.filter (· ∈ {delta : F | delta = 0 ∨ delta = 1})) = {0, 1} from hset,
      Finset.card_pair zero_ne_one, Nat.cast_ofNat, div_eq_mul_inv]
  ennreal_to_nnreal [Game.succProbability] using houter

/-- **Non-vacuity refutation:** over any field family `F`, arbitrary `{Adversary Resource}`, and
any predicate `Within` admitting `A₀` at `(κ₀, r₀)` with `strategy A₀ κ₀ = voleTwoRootAdv (F κ₀)`,
no `Game.SuccWithin` bound strictly below `2 / |F κ₀|` at `(κ₀, r₀)` can hold for
`voleMulCheckGame`. -/
theorem not_voleMulCheck_succWithin_lt {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (strategy : Adversary → ∀ κ, VOLEMulAdv (F κ) Unit)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hstrat : strategy A₀ κ₀ = voleTwoRootAdv (F κ₀))
    (hε : ε κ₀ r₀ < 2 / (Fintype.card (F κ₀) : ℝ≥0)) :
    ¬ Game.SuccWithin (fun A κ => voleMulCheckGame (strategy A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hstrat, succProbability_voleMulCheckGame_twoRoot_eq (F κ₀)] at hle
  exact not_lt_of_ge hle hε

end ConcreteBounds

end Cslib.Crypto.Protocols.VOLE
