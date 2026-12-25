/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.RoundByRound
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Smooth FRI Multi-Round Interactive Soundness, BCS ROM Composition, and `ZMod` Symbol Codec

This module composes the per-round escape bounds of
`CslibFrontier.Crypto.Protocols.FRI.Soundness.RoundByRound` into whole-protocol commit-phase
union bounds, summed interactive IOP soundness (`CslibFrontier.Crypto.Protocols.BCS.Interactive`),
uniform round-by-round escape bounds, and adaptive two-channel BCS random-oracle soundness
([BenSassonChiesaSpooner2016]; [BenSassonCarmonIshaiKoppartySaraf2020]; [ChiesaYogev2024]),
together with the unsigned little-endian binary symbol codec `encZMod` / `decZMod` for `ZMod p`.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.encZMod`, `Cslib.Crypto.Protocols.FRI.decZMod`: unsigned
  little-endian binary symbol codec for `ZMod p`.

## Main results

* `Cslib.Crypto.Protocols.FRI.friSmoothPerRoundEscape_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothRBREscape_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothRBREscape_of_weightedCurveGap`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitGame_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitGame_le_of_weightedCurveGapPerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothIOP_interactiveGame_le_of_weightedCurveGapPerRound`:
  conditional multi-round interactive FRI commit-phase and full IOP soundness steps.
* `Cslib.Crypto.Protocols.FRI.friSmoothBCS_romSoundness_bound_of_weightedCurveEscapePerRound`,
  `FRI.friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBCS_romSoundness_bound_of_weightedCurveGap`,
  `FRI.friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveGap`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBCS_romSoundness_bound_of_uniqueCurveGap`: conditional
  two-channel BCS-FRI random-oracle composition steps.
* `Cslib.Crypto.Protocols.FRI.leftInverse_decZMod_encZMod`: round-trip inversion for `encZMod`.

## Implementation notes

* Shared parameters (`FRISmoothParams`, proximity threshold `e`, per-round curve hypotheses, symbol
  codec, and BCS prover) are factored via `section` and `variable` blocks to keep the interactive
  and BCS-ROM statements concise while preserving identical argument order for downstream callers.
* `encZMod` uses the minimal `Nat.bits x.val` layout so BCS Merkle leaf digests match
  `Turing.MultiTapeTM.ofBits` without sign-magnitude overhead.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators ENNReal
open Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

/-! ### Multi-Round Interactive Soundness and Commit-Phase Union Bounds -/

section SmoothInteractiveSoundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F)

private theorem friSmoothCommitRound_escape_le_of_length_eq {B : ℕ}
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params B ε_commit)
    (stmt : OracleTable params.d F) (i : Fin params.m)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (π : OracleTable params.d F) (hlen : pref.length = i.val)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤ ε_commit i := by
  have hpm : pref.length < params.m := hlen ▸ i.isLt
  have hi : (⟨pref.length, hpm⟩ : Fin params.m) = i := Fin.ext hlen
  exact hi ▸ friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound params hesc
    stmt pref hpm π hdoomed

/-- **Conditional step (indexed smooth per-round escape bound assuming
`WeightedCurveEscapePerRound`)**: discharging `WeightedCurveEscapePerRound` is left to the caller.
-/
theorem friSmoothPerRoundEscape_of_weightedCurveEscapePerRound {e : ℕ}
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit) :
    ∀ stmt ∉ params.proximityLang e, ∀ (j : Fin (params.m + 1)) pref π,
      pref.length = j.val →
      friSmoothDoomed params (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothRoundEscape params e ε_commit j := by
  intro stmt _ j pref π hlen hdoomed
  by_cases hj : j.val < params.m
  · simpa only [friSmoothRoundEscape, hj, ↓reduceDIte] using
      friSmoothCommitRound_escape_le_of_length_eq params hesc stmt ⟨j.val, hj⟩ pref π hlen hdoomed
  · have hlen_m : pref.length = params.m := hlen.trans (by omega)
    simpa only [friSmoothRoundEscape, hj, ↓reduceDIte] using
      friSmoothQueryRound_escape_le params (2 ^ params.d - e - 1) stmt pref hlen_m π hdoomed

/-- **Conditional step (all-prefix smooth `sup` RBR escape bound assuming
`WeightedCurveEscapePerRound`)**: discharging `WeightedCurveEscapePerRound` is left to the caller.
-/
theorem friSmoothRBREscape_of_weightedCurveEscapePerRound {e : ℕ}
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit) :
    ∀ stmt ∉ params.proximityLang e, ∀ pref π,
      friSmoothDoomed params (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothSupRBRError params e ε_commit :=
  iopEscape_le_sup_of_perRound (friSmoothRoundEscape params e ε_commit)
    (friSmoothPerRoundEscape_of_weightedCurveEscapePerRound params hesc)
    (fun _ _ pref _ _ hge => by
      have hgt : ¬ pref.length ≤ params.m := by omega
      simp only [friSmoothGoodStep, hgt, ↓reduceIte])

/-- **Conditional step (uniform smooth round-by-round escape bound assuming
`WeightedCurveGapBound`)**: discharging `WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothRBREscape_of_weightedCurveGap {e B_commit : ℕ}
    (hgap : WeightedCurveGapBound params (2 ^ params.d - e - 1) B_commit) :
    ∀ stmt ∉ params.proximityLang e, ∀ pref π,
      friSmoothDoomed params (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothRBRError params e B_commit :=
  fun stmt hfar pref π hdoomed =>
    (friSmoothRBREscape_of_weightedCurveEscapePerRound params
      (weightedCurveEscapePerRound_of_gapPerRound params hgap) stmt hfar pref π hdoomed).trans
      (friSmoothSupRBRError_const_le_friSmoothRBRError params e B_commit)

/-- **Conditional step (single-word smooth FRI commit-phase union bound assuming
`WeightedCurveEscapePerRound`)**: for `stmt ∉ params.proximityLang e`, `friSmoothCommitGame` exceeds
agreement `B = 2 ^ d - e - 1` with probability at most `∑ i : Fin params.m, ε_commit i`. -/
theorem friSmoothCommitGame_le_of_weightedCurveEscapePerRound {e : ℕ}
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    friSmoothCommitGame params (2 ^ params.d - e - 1) stmt P true ≤
      ∑ i : Fin params.m, ε_commit i := by
  have hrbr := friSmoothIOP_rbrSound params e
  refine iopCommitPhase_map_true_le_sum (hrbr.init_doomed stmt hfar) (hrbr.step_doomed stmt)
    params.m ε_commit
    (fun i pref π hlen hdoomed =>
      friSmoothCommitRound_escape_le_of_length_eq params hesc stmt i pref π hlen hdoomed)
    P _ (fun pref πFinal hlen hdoomed => ?_)
  have hcard := card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed params hlen πFinal hdoomed
  exact decide_eq_false (not_lt_of_ge (by convert hcard))

/-- **Conditional step (single-word smooth FRI commit-phase union bound assuming
`WeightedCurveGapPerRound`)**: specializes `friSmoothCommitGame_le_of_weightedCurveEscapePerRound`
to integer bad-scalar budgets `B_commit : Fin params.m → ℕ`. -/
theorem friSmoothCommitGame_le_of_weightedCurveGapPerRound {e : ℕ}
    {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params (2 ^ params.d - e - 1) B_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    friSmoothCommitGame params (2 ^ params.d - e - 1) stmt P true ≤
      ∑ i : Fin params.m, (B_commit i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  friSmoothCommitGame_le_of_weightedCurveEscapePerRound params
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) hfar P

/-- **Conditional step (summed interactive soundness for single-word `friSmoothIOP` assuming
`WeightedCurveEscapePerRound`)**: for `stmt ∉ params.proximityLang e` and any adaptive prover `P`,
`iopInteractiveGame (friSmoothIOP params) stmt P true ≤ friSmoothSumError params e ε_commit`. -/
theorem friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound {e : ℕ}
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    iopInteractiveGame (friSmoothIOP params) stmt P true ≤
      friSmoothSumError params e ε_commit :=
  (iopInteractiveGame_le_sum (friSmoothIOP_rbrSound params e)
    (friSmoothRoundEscape params e ε_commit)
    (friSmoothPerRoundEscape_of_weightedCurveEscapePerRound params hesc) hfar P).trans_eq
    (sum_friSmoothRoundEscape_eq_friSmoothSumError params e ε_commit)

/-- **Conditional step (summed interactive soundness for single-word `friSmoothIOP` assuming
`WeightedCurveGapPerRound`)**: specializes
`friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound` to integer bad-scalar budgets
`B_commit : Fin params.m → ℕ`. -/
theorem friSmoothIOP_interactiveGame_le_of_weightedCurveGapPerRound {e : ℕ}
    {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params (2 ^ params.d - e - 1) B_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    iopInteractiveGame (friSmoothIOP params) stmt P true ≤
      friSmoothSumError params e (fun i => (B_commit i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) :=
  friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound params
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) hfar P

end SmoothInteractiveSoundness

/-! ### Adaptive Two-Channel BCS Random-Oracle Composition -/

section SmoothBCSROMComposition

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F) {e : ℕ}

omit [Fintype F] in
private theorem bcsMTCost_friSmoothSoundnessProg {encSym : F → List Bool}
    {lang : Set (OracleTable params.d F)}
    {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
      (OracleTable params.d F × BCSProof (params.m + 1) F)}
    {t_MT L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost (bcsSoundnessProg (friSmoothIOP params) encSym lang P)
      (t_MT + params.proofOracleQueries * (L_path + 1)) :=
  isCostBounded_bcsMTCost_bcsSoundnessProg _ _ _ hMT fun x prf hmem =>
    isCostBounded_bcsMTCost_friSmoothVerifyROM params encSym x prf (hops x prf hmem)

section EscapePerRound

variable {ε_commit : Fin params.m → ℝ≥0∞}
  (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
    (OracleTable params.d F × BCSProof (params.m + 1) F)}
include hesc hdec

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness assuming
`WeightedCurveEscapePerRound`)** ([BenSassonChiesaSpooner2016],
[BenSassonCarmonIshaiKoppartySaraf2020]); discharging `WeightedCurveEscapePerRound` is left to the
caller. -/
theorem friSmoothBCS_romSoundness_bound_of_weightedCurveEscapePerRound {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothIOP params) encSym (params.proximityLang e) P) Q_MT) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothSupRBRError params e ε_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound (friSmoothIOP_rbrSound params e)
    (friSmoothRBREscape_of_weightedCurveEscapePerRound params hesc) hdec 0 σ hFS hMT

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness with separate
prover/verifier Merkle budgets assuming `WeightedCurveEscapePerRound`)**; discharging
`WeightedCurveEscapePerRound` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveEscapePerRound
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothSupRBRError params e ε_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBCS_romSoundness_bound_of_weightedCurveEscapePerRound params hesc hdec σ hFS
    (bcsMTCost_friSmoothSoundnessProg params hMT hops)

end EscapePerRound

section CurveGap

variable {B_commit : ℕ} (hgap : WeightedCurveGapBound params (2 ^ params.d - e - 1) B_commit)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
    (OracleTable params.d F × BCSProof (params.m + 1) F)}
include hgap hdec

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness assuming
`WeightedCurveGapBound`)**; discharging `WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_weightedCurveGap {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothIOP params) encSym (params.proximityLang e) P) Q_MT) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothRBRError params e B_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound (friSmoothIOP_rbrSound params e)
    (friSmoothRBREscape_of_weightedCurveGap params hgap) hdec 0 σ hFS hMT

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness with separate
prover/verifier Merkle budgets assuming `WeightedCurveGapBound`)**; discharging
`WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveGap
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothRBRError params e B_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBCS_romSoundness_bound_of_weightedCurveGap params hgap hdec σ hFS
    (bcsMTCost_friSmoothSoundnessProg params hMT hops)

end CurveGap

/-- **Conditional step (unique-decoding smooth BCS-FRI ROM soundness assuming
`UniqueCurveGapHypothesis`)**; discharging `UniqueCurveGapHypothesis` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_uniqueCurveGap
    (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d) (hgap : UniqueCurveGapHypothesis params e)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
      (OracleTable params.d F × BCSProof (params.m + 1) F)}
    {t_FS Q_MT : ℕ} (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothIOP params) encSym (params.proximityLang e) P) Q_MT) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothRBRError params e (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBCS_romSoundness_bound_of_weightedCurveGap params
    (weightedCurveGapBound_of_uniqueCurveGap params huniq hgap) hdec σ hFS hMT

end SmoothBCSROMComposition

/-! ### Unsigned Little-Endian `ZMod` Symbol Codec -/

section SymbolEncoding

/-- Computable unsigned little-endian binary symbol encoding for `ZMod p` via `Nat.bits`,
preserving the minimal bit-list word layout `Nat.bits x.val` (distinct from the sign-magnitude
`ZMod` encoding in `Turing.MultiTapeTM.encZMod`). -/
@[expose] def encZMod {p : ℕ} (x : ZMod p) : List Bool :=
  Nat.bits x.val

/-- Computable unsigned little-endian binary symbol decoding for `ZMod p` via
`Turing.MultiTapeTM.ofBits`. -/
@[expose] def decZMod (p : ℕ) (bs : List Bool) : ZMod p :=
  (Turing.MultiTapeTM.ofBits bs : ZMod p)

/-- Round-trip inversion: `decZMod p` is a left inverse to `encZMod`. -/
theorem leftInverse_decZMod_encZMod (p : ℕ) [NeZero p] :
    Function.LeftInverse (decZMod p) (encZMod (p := p)) := by
  intro x
  simp [decZMod, encZMod, Turing.MultiTapeTM.ofBits_bits]

end SymbolEncoding

end Cslib.Crypto.Protocols.FRI
