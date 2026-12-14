/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.VOLE.PCG.SubfieldVOLE.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for regular dual LPN, subfield-VOLE PCG, and silent random OT

1. Non-vacuity of `Cslib.Crypto.RegularCode.DualLPN`: the all-zero code is distinguishable from
   uniform bit strings with advantage `1 / 2`.
2. Concrete efficiency check `zeroCode_isEfficient` and joint side-condition check
   `subfieldVOLE_secureAt_false_instantiation` for `subfieldVOLEPCG_secureAt_false`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEPCG

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

section Nonvacuity

/-- A degenerate code with `1` block of depth `1`, syndrome length `1`, and zero column `[false]`.
-/
def zeroCode : RegularCode where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 1
  column _ _ _ := [false]

theorem zeroCode_isEfficient : zeroCode.IsEfficient :=
  ⟨by unfold RegularCode.blocks zeroCode; realize_ppt,
   by unfold RegularCode.blockDepth zeroCode; realize_ppt,
   by unfold RegularCode.length zeroCode; realize_ppt,
   by unfold RegularCode.column zeroCode; realize_ppt⟩

/-- Accept when the first bit of the received word is `false`. -/
noncomputable def firstBitZero : Distinguisher :=
  fun _ w => pure !(w.headD true)

theorem firstBitZero_isPPT : IsPPT encBool firstBitZero := by
  realize_ppt [firstBitZero]

theorem eval_zeroCode_syndromeSample (n : ℕ) :
    ProbComp.eval (zeroCode.syndromeSample n) = PMF.pure [false] := by
  have hsyn (x : List Bool) : zeroCode.syndrome n [x] = [false] := by
    simp [RegularCode.syndrome, zeroCode, BitString.listXor]
  simp only [RegularCode.syndromeSample, show zeroCode.blocks n = 1 from rfl,
    show zeroCode.blockDepth n = 1 from rfl, OracleComp.replicate_succ,
    OracleComp.replicate_zero, map_pure, bind_pure_comp, Functor.map_map,
    ProbComp.eval_map, hsyn]
  exact PMF.map_const _ _

theorem distinguishingGame_zeroCode (n : ℕ) :
    distinguishingGame (ProbComp.eval (zeroCode.syndromeSample n)) (firstBitZero n) =
      PMF.pure true := by
  simp [distinguishingGame_eq_bind, eval_zeroCode_syndromeSample, firstBitZero]

theorem distinguishingGame_uniform_firstBitZero (n : ℕ) :
    distinguishingGame (BitString.uniformList (zeroCode.length n)) (firstBitZero n) =
      PMF.uniformOfFintype Bool := by
  have hbit : (PMF.uniformOfFintype (BitString 1)).map (fun u => u 0) =
      PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
    ext b
    cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  change distinguishingGame (BitString.uniformList 1) (firstBitZero n) = _
  simp only [distinguishingGame_eq_bind, BitString.uniformList, firstBitZero,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  change ((PMF.uniformOfFintype (BitString 1)).bind (PMF.pure ∘ (Bool.not ∘ fun u => u 0))) = _
  rw [PMF.bind_pure_comp, ← PMF.map_comp, hbit, hnot]

/-- **Non-vacuity of `RegularCode.DualLPN`**: `zeroCode` has distinguishing advantage `1 / 2` at
every security parameter. -/
theorem not_dualLPN_zeroCode : ¬ zeroCode.DualLPN := by
  intro h
  have hneg := h firstBitZero firstBitZero_isPPT
  simp only [distinguishingGame_zeroCode, distinguishingGame_uniform_firstBitZero] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

end Nonvacuity

section SideConditions

private theorem zeroCode_blockLen : PolynomiallyBounded fun n => 2 ^ zeroCode.blockDepth n :=
  PolynomiallyBounded.const 2

/-- Concrete side conditions of `subfieldVOLEPCG_secureAt_false` (`hC` and `hblockLen`) are
jointly satisfiable on `zeroCode` given a PRG. -/
theorem subfieldVOLE_secureAt_false_instantiation {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) :
    (subfieldVOLEPCG hprg.polyTime zeroCode_isEfficient zeroCode_blockLen).SecureAt false :=
  subfieldVOLEPCG_secureAt_false hprg zeroCode_isEfficient zeroCode_blockLen

end SideConditions

section ConcreteControlChecks

-- Positive finite-control `ReverseSampleableCorrelation.ofExact`, `PCG.trivial` /
-- `subfieldVOLECorrelation`, `PCG.isSecure_of_controlWithin`, and postprocessing transfer checks.
example {Resource : Type*} (C₀ : CorrelationGenerator)
    (rsample : Bool → ℕ → List Bool → ProbComp (List Bool))
    (hPPT : ∀ known, IsPPTOn (encProd encUnary encBits) encBits fun p => rsample known p.1 p.2)
    (hexact : ∀ (known : Bool) (n : ℕ),
      ProbComp.eval (do
        let (r0, r1) ← C₀.sample n
        if known then
          let r0' ← rsample true n r1
          return (r0', r1)
        else
          let r1' ← rsample false n r0
          return (r0, r1')) = ProbComp.eval (C₀.sample n))
    (Within : ℕ → Resource → Distinguisher → Prop) (known : Bool)
    {M : ℕ → ℕ} (hM : ComputableInPolyTime M encUnary encUnary)
    {C : ReverseSampleableCorrelation} (G : PCG C)
    {εC : ℕ → ControlProfile → ℝ≥0} {εS : Bool → ℕ → ControlProfile → ℝ≥0}
    (hC : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realCorrelation n) (D n))
      (fun D n => distinguishingGame (C.dist n) (D n)) WithinDistinguisherControl εC)
    (hnegC : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εC n B)
    (hS : ∀ corrupt, Game.IndistinguishableWithin
      (fun D n => distinguishingGame (G.realView corrupt n) (D n))
      (fun D n => distinguishingGame (G.idealView corrupt n) (D n))
      WithinDistinguisherControl (εS corrupt))
    (hnegS : ∀ corrupt (B : ControlProfile),
      PolynomiallyBounded B.profile → Negligible fun n => εS corrupt n B)
    {proc : ℕ → List Bool → ProbComp (List Bool)}
    (hproc : IsPPTOn (encProd encUnary encBits) encBits fun p => proc p.1 p.2) :
    Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((ReverseSampleableCorrelation.ofExact C₀ rsample hPPT hexact).rsampleDist known n)
          (D n))
        (fun D n => distinguishingGame (C₀.dist n) (D n)) Within (fun _ _ => 0) ∧
      (PCG.trivial (subfieldVOLECorrelation M hM)).IsSecure ∧ G.IsSecure ∧
        ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
          Game.IndistinguishableWithin
            (fun D n => distinguishingGame
              ((G.realView false n).bind (ProbComp.eval ∘ proc n)) (D n))
            (fun D n => distinguishingGame
              ((G.idealView false n).bind (ProbComp.eval ∘ proc n)) (D n))
            WithinDistinguisherControl
            fun n B => εS false n (samplePrepareControlProfile kGlue sGlue c d B) := by
  refine ⟨ReverseSampleableCorrelation.ofExact_indistinguishableWithin C₀ rsample hPPT hexact
      Within known, ?_, PCG.isSecure_of_controlWithin G hC hnegC hS hnegS,
    PCG.postprocess_realView_indistinguishableWithin G (hS false) hproc⟩
  exact PCG.trivial_isSecure_of_controlWithin (subfieldVOLECorrelation M hM)
    (subfieldVOLECorrelation_indistinguishableWithin M hM WithinDistinguisherControl false)
    (fun _ _ => negligible_zero)
    (subfieldVOLECorrelation_indistinguishableWithin M hM WithinDistinguisherControl true)
    (fun _ _ => negligible_zero)

-- Exact `= 1` advantage, concrete `< 1` `WithinDistinguisherControl` refutation, and asymptotic
-- refutation for `PCG.emptyPCG` on `subfieldVOLECorrelation`.
example :
    let hM : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
    let C := subfieldVOLECorrelation (fun _ => 1) hM
    let G := PCG.emptyPCG C
    Game.advantage (distinguishingGame (G.realCorrelation 1) (emptyPairDist false 1))
        (distinguishingGame (C.dist 1) (emptyPairDist false 1)) = 1 ∧
      Game.advantage (distinguishingGame (G.realView false 1) (emptyPairDist true 1))
        (distinguishingGame (G.idealView false 1) (emptyPairDist true 1)) = 1 ∧
      Game.advantage (distinguishingGame (G.realView true 1) (emptyPairDist true 1))
        (distinguishingGame (G.idealView true 1) (emptyPairDist true 1)) = 1 ∧
      (¬ Game.IndistinguishableWithin
          (fun D n => distinguishingGame (G.realCorrelation n) (D n))
          (fun D n => distinguishingGame (C.dist n) (D n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (∀ corrupt, ¬ Game.IndistinguishableWithin
          (fun D n => distinguishingGame (G.realView corrupt n) (D n))
          (fun D n => distinguishingGame (G.idealView corrupt n) (D n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (¬ G.Correct ∧ ¬ G.SecureAt false ∧ ¬ G.SecureAt true) := by
  have hM : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨B₀, _, hB₀⟩ := exists_withinDistinguisherControl_emptyPairDist false
  obtain ⟨B₁, _, hB₁⟩ := exists_withinDistinguisherControl_emptyPairDist true
  refine ⟨advantage_emptyPCG_realCorrelation_eq_one hM (by decide),
    advantage_emptyPCG_realView_false_eq_one hM (by decide),
    advantage_emptyPCG_realView_true_eq_one hM (by decide),
    not_indistinguishableWithin_emptyPCG_correct_of_lt_one hM WithinDistinguisherControl
      (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hB₀ 1) (by norm_num),
    fun corrupt => ?_,
    not_isSecure_emptyPCG hM (Filter.Eventually.of_forall fun _ => le_rfl)⟩
  cases corrupt
  · exact not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one hM false
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hB₁ 1) (by norm_num)
  · exact not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one hM true
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hB₁ 1) (by norm_num)

-- Non-trivial `< 1` concrete parameter-regime bound on
-- `subfieldVOLEPCG_secureAt_false_controlWithin` instantiated on `zeroCode` with general `εPRG`
-- bounded only at `(n₀, lifted B)`, plus concrete `subfieldVOLEPCG_secureAt_true_controlWithin`
-- and `subfieldVOLEPCG_secure_of_controlWithin`.
example {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG) :
    ∃ kR sR cR dR kI sI cI dI : ℕ, 1 ≤ cR ∧ 1 ≤ dR ∧ 1 ≤ cI ∧ 1 ≤ dI ∧
      ∀ n₀ B D, WithinDistinguisherControl n₀ B D →
        εPRG n₀ (guardedSampleControlProfile kR sR cR dR B) ≤ 1 / 16 →
        εPRG n₀ (guardedSampleControlProfile kI sI cI dI B) ≤ 1 / 16 →
        Game.advantage
            (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient
              zeroCode_blockLen).realView false n₀) (D n₀))
            (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient
              zeroCode_blockLen).idealView false n₀) (D n₀)) < 1 := by
  obtain ⟨kR, sR, cR, dR, kI, sI, cI, dI, hcR, hdR, hcI, hdI, hsec⟩ :=
    subfieldVOLEPCG_secureAt_false_controlWithin hgen hlen zeroCode_isEfficient zeroCode_blockLen
      hPRG
  refine ⟨kR, sR, cR, dR, kI, sI, cI, dI, hcR, hdR, hcI, hdI, fun n₀ B D hD hR hI => ?_⟩
  have hb : dyadicSize (zeroCode.blocks n₀) = 2 := by simp [zeroCode, dyadicSize]
  have hd : dyadicSize (zeroCode.blockDepth n₀) = 2 := by simp [zeroCode, dyadicSize]
  calc
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).realView
          false n₀) (D n₀))
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).idealView
          false n₀) (D n₀))
    _ ≤ (dyadicSize (zeroCode.blocks n₀) : ℝ≥0) * (dyadicSize (zeroCode.blockDepth n₀) : ℝ≥0) *
          (εPRG n₀ (guardedSampleControlProfile kR sR cR dR B) +
           εPRG n₀ (guardedSampleControlProfile kI sI cI dI B)) := hsec n₀ B D hD
    _ ≤ (2 : ℝ≥0) * 2 * ((1 / 16 : ℝ≥0) + 1 / 16) := by
      rw [hb, hd, Nat.cast_ofNat]
      gcongr
    _ < 1 := by norm_num

example {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    {C : RegularCode} (hC : C.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {εPRG εLPN : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG)
    (hnegPRG : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B)
    (hLPN : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (C.length n)) (D n))
      WithinDistinguisherControl εLPN)
    (hnegLPN : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εLPN n B) :
    (subfieldVOLEPCG hgen hC hblockLen).Secure ∧
      ∃ kR sR cR dR kI sI cI dI kL sL cL dL : ℕ,
        1 ≤ cR ∧ 1 ≤ dR ∧ 1 ≤ cI ∧ 1 ≤ dI ∧ 1 ≤ cL ∧ 1 ≤ dL ∧
          Game.IndistinguishableWithin
            (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
              (D n))
            (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
              (D n))
            WithinDistinguisherControl
            fun n B =>
              (dyadicSize (C.blocks n) : ℝ≥0) * (dyadicSize (C.blockDepth n) : ℝ≥0) *
                (εPRG n (guardedSampleControlProfile kR sR cR dR B) +
                 εPRG n (guardedSampleControlProfile kI sI cI dI B)) +
              εLPN n (samplePrepareControlProfile kL sL cL dL B) :=
  ⟨subfieldVOLEPCG_secure_of_controlWithin hgen hlen hC hblockLen hPRG hnegPRG hLPN hnegLPN,
   subfieldVOLEPCG_secureAt_true_controlWithin hgen hlen hC hblockLen hPRG hLPN⟩

-- Concrete `< 1` numerical parameter regime check for corrupted receiver (`σ = true`) bounds
-- with general `εPRG`, `εLPN` bounded only at `(n₀, lifted B)`.
example {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    {C : RegularCode} (hC : C.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {εPRG εLPN : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG)
    (hLPN : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (C.length n)) (D n))
      WithinDistinguisherControl εLPN) :
    ∃ kR sR cR dR kI sI cI dI kL sL cL dL : ℕ,
      1 ≤ cR ∧ 1 ≤ dR ∧ 1 ≤ cI ∧ 1 ≤ dI ∧ 1 ≤ cL ∧ 1 ≤ dL ∧
      ∀ n₀, C.blocks n₀ ≤ 1 → C.blockDepth n₀ ≤ 1 → ∀ B D,
        WithinDistinguisherControl n₀ B D →
        εPRG n₀ (guardedSampleControlProfile kR sR cR dR B) ≤ 1 / 64 →
        εPRG n₀ (guardedSampleControlProfile kI sI cI dI B) ≤ 1 / 64 →
        εLPN n₀ (samplePrepareControlProfile kL sL cL dL B) ≤ 1 / 4 →
        Game.advantage
            (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n₀) (D n₀))
            (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n₀)
              (D n₀)) < 1 := by
  obtain ⟨kR, sR, cR, dR, kI, sI, cI, dI, kL, sL, cL, dL, hcR, hdR, hcI, hdI, hcL, hdL, hsec⟩ :=
    subfieldVOLEPCG_secureAt_true_controlWithin hgen hlen hC hblockLen hPRG hLPN
  refine ⟨kR, sR, cR, dR, kI, sI, cI, dI, kL, sL, cL, dL, hcR, hdR, hcI, hdI, hcL, hdL,
    fun n₀ hb hd B D hD hR hI hL => ?_⟩
  have hdyb : (dyadicSize (C.blocks n₀) : ℝ≥0) ≤ 4 := by
    exact_mod_cast (dyadicSize_le (C.blocks n₀)).trans (by omega)
  have hdyd : (dyadicSize (C.blockDepth n₀) : ℝ≥0) ≤ 4 := by
    exact_mod_cast (dyadicSize_le (C.blockDepth n₀)).trans (by omega)
  calc
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n₀) (D n₀))
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n₀) (D n₀))
    _ ≤ (dyadicSize (C.blocks n₀) : ℝ≥0) * (dyadicSize (C.blockDepth n₀) : ℝ≥0) *
          (εPRG n₀ (guardedSampleControlProfile kR sR cR dR B) +
           εPRG n₀ (guardedSampleControlProfile kI sI cI dI B)) +
          εLPN n₀ (samplePrepareControlProfile kL sL cL dL B) := hsec n₀ B D hD
    _ ≤ 4 * 4 * ((1 / 64 : ℝ≥0) + 1 / 64) + 1 / 4 := by
      gcongr
    _ < 1 := by norm_num

-- Exact `= 1 / 2` advantage, concrete `< 1 / 2` `WithinDistinguisherControl` refutation, and
-- asymptotic refutation for `subfieldVOLEPCG.SecureAt true` on `zeroCode`.
example {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).realView
          true 0) (svoleFirstSyndromeBitDist 0))
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).idealView
          true 0) (svoleFirstSyndromeBitDist 0)) = 1 / 2 ∧
      (¬ Game.IndistinguishableWithin
          (fun D n => distinguishingGame
            ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).realView true n) (D n))
          (fun D n => distinguishingGame
            ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).idealView true n) (D n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      ¬ (subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).SecureAt true := by
  obtain ⟨B, _, hB⟩ := exists_withinDistinguisherControl_svoleFirstSyndromeBitDist
  have hlen0 : 0 < zeroCode.length 0 := by decide
  have hcol0 : ∀ j x, (zeroCode.column 0 j x).getD 0 false = false := fun _ _ => rfl
  refine ⟨advantage_subfieldVOLEPCG_true_zeroCol_eq_half hgen zeroCode_isEfficient zeroCode_blockLen
      hlen0 hcol0,
    not_indistinguishableWithin_subfieldVOLEPCG_true_zeroCol_of_lt_half hgen zeroCode_isEfficient
      zeroCode_blockLen WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) hlen0 hcol0
      (hB 0) (by norm_num),
    not_subfieldVOLEPCG_secureAt_true_of_zeroCol hgen zeroCode_isEfficient zeroCode_blockLen
      (Filter.Eventually.of_forall fun _ => ⟨Nat.zero_lt_one, fun _ _ => rfl⟩).frequently⟩

end ConcreteControlChecks

end CslibFrontierTests.Crypto.VOLEPCG
