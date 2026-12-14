/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PCG.Concrete
public import CslibFrontier.Crypto.Protocols.VOLE.PCG.SubfieldVOLE
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control Subfield-VOLE PCG security and zero-column separations

Provides concrete finite-control (`Probability.ControlTime.ControlProfile`,
`Cslib.Crypto.WithinDistinguisherControl`) reductions for `subfieldVOLEPCG` against the underlying
PRG (`2 * dyadicSize (C.blocks n) * dyadicSize (C.blockDepth n)` multiplicative loss) and regular
`DualLPN`, asymptotic recovery of `subfieldVOLEPCG_secure`, and exact `1 / 2`-advantage
separations against zero-column codes (`#4088`, `#5285`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.svoleFirstSyndromeBitDist`: deterministic polynomial-time
  distinguisher testing bit `0` of the sender correlation word `r₀` in `(k₁, r₀)`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secureAt_false_controlWithin`,
  `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secureAt_true_controlWithin`: concrete
  finite-control PCG security reductions for both corrupted parties.
* `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secure_of_controlWithin`: asymptotic recovery of
  `(subfieldVOLEPCG hgen hC hblockLen).Secure` from `WithinDistinguisherControl` PRG and
  `DualLPN` assumptions.
* `Cslib.Crypto.Protocols.VOLE.advantage_subfieldVOLEPCG_true_zeroCol_eq_half`,
  `Cslib.Crypto.Protocols.VOLE.not_indistinguishableWithin_subfieldVOLEPCG_true_zeroCol_of_lt_half`,
  `Cslib.Crypto.Protocols.VOLE.not_subfieldVOLEPCG_secureAt_true_of_zeroCol`: exact `1 / 2`
  advantage, concrete `< 1 / 2` refutations over arbitrary resource predicates, and asymptotic
  failure of `subfieldVOLEPCG.SecureAt true` on any zero-column regular code.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §5.1 (Fig. 3, Theorem 24, pp. 24–25, full version HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability Probability.ControlTime
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control PRG and DualLPN reductions for `subfieldVOLEPCG` -/

private theorem exists_svolePRGReduction_controlWithin
    {generator : List Bool → List Bool} (hgen : ComputableInPolyTime generator encBits encBits)
    {C : RegularCode} (hC : C.IsEfficient) (b : Bool)
    {process : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)}
    (hproc : IsPPTOn encSVOLEProcInput encBits fun p => process p.1 p.2.1 p.2.2) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (guardedSampleControlProfile kGlue sGlue c d B)
          (svolePRGReduction generator C b process D) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinDistinguisherControl_guardedSample
      (isPPTOn_svolePRGChallenge hgen hC b hproc)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => ?_⟩
  exact (hwrap n B D hD).congr fun x =>
    (eval_svolePRGReduction_eq generator C b process D x.1 x.2).symm

/-- Concrete finite-control security reduction for corrupted sender (`σ = false`) on
`subfieldVOLEPCG`: reduces `WithinDistinguisherControl` distinguishing between `realView false` and
`idealView false` to the underlying length-doubling PRG with adversary-independent
`guardedSampleControlProfile` overheads and `dyadicSize (C.blocks n) * dyadicSize (C.blockDepth n)`
hybrid loss per hop. -/
theorem subfieldVOLEPCG_secureAt_false_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG) :
    ∃ kReal sReal cReal dReal kIdeal sIdeal cIdeal dIdeal : ℕ,
      1 ≤ cReal ∧ 1 ≤ dReal ∧ 1 ≤ cIdeal ∧ 1 ≤ dIdeal ∧
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView false n)
            (D n))
          (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView false n)
            (D n))
          WithinDistinguisherControl
          fun n B => (dyadicSize (C.blocks n) : ℝ≥0) * (dyadicSize (C.blockDepth n) : ℝ≥0) *
            (εPRG n (guardedSampleControlProfile kReal sReal cReal dReal B) +
             εPRG n (guardedSampleControlProfile kIdeal sIdeal cIdeal dIdeal B)) := by
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hwrapR⟩ := exists_svolePRGReduction_controlWithin
    hgen hC false (isPPTOn_svoleFalseRealProc hgen hC hblockLen)
  obtain ⟨kI, sI, cI, dI, hcI, hdI, hwrapI⟩ := exists_svolePRGReduction_controlWithin
    hgen hC false (isPPTOn_svoleFalseIdealProc hgen hC hblockLen)
  refine ⟨kR, sR, cR, dR, kI, sI, cI, dI, hcR, hdR, hcI, hdI, fun n B D hD => ?_⟩
  have h1 := hPRG n (guardedSampleControlProfile kR sR cR dR B)
    (svolePRGReduction generator C false (svoleFalseRealProc generator C) D) (hwrapR n B D hD)
  have h2 := hPRG n (guardedSampleControlProfile kI sI cI dI B)
    (svolePRGReduction generator C false (svoleFalseIdealProc generator C) D) (hwrapI n B D hD)
  exact (subfieldVOLEPCG_realView_false_advantage_le hgen hlen hC hblockLen D n).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))

/-- Concrete finite-control security reduction for corrupted receiver (`σ = true`) on
`subfieldVOLEPCG`: reduces `WithinDistinguisherControl` distinguishing between `realView true` and
`idealView true` to the length-doubling PRG (`guardedSampleControlProfile` overheads) and regular
`DualLPN` (`samplePrepareControlProfile` postprocessing overhead). -/
theorem subfieldVOLEPCG_secureAt_true_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {εPRG εLPN : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG)
    (hLPN : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (C.length n)) (D n))
      WithinDistinguisherControl εLPN) :
    ∃ kReal sReal cReal dReal kIdeal sIdeal cIdeal dIdeal kLPN sLPN cLPN dLPN : ℕ,
      1 ≤ cReal ∧ 1 ≤ dReal ∧ 1 ≤ cIdeal ∧ 1 ≤ dIdeal ∧ 1 ≤ cLPN ∧ 1 ≤ dLPN ∧
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
            (D n))
          (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
            (D n))
          WithinDistinguisherControl
          fun n B =>
            (dyadicSize (C.blocks n) : ℝ≥0) * (dyadicSize (C.blockDepth n) : ℝ≥0) *
              (εPRG n (guardedSampleControlProfile kReal sReal cReal dReal B) +
               εPRG n (guardedSampleControlProfile kIdeal sIdeal cIdeal dIdeal B)) +
            εLPN n (samplePrepareControlProfile kLPN sLPN cLPN dLPN B) := by
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hwrapR⟩ := exists_svolePRGReduction_controlWithin
    hgen hC true (isPPTOn_svoleTrueRealProc hgen hC hblockLen)
  obtain ⟨kI, sI, cI, dI, hcI, hdI, hwrapI⟩ := exists_svolePRGReduction_controlWithin
    hgen hC true (isPPTOn_svoleTrueIdealProc hgen hC hblockLen)
  obtain ⟨kL, sL, cL, dL, hcL, hdL, hwrapL⟩ := exists_withinDistinguisherControl_postprocess
    (isPPTOn_svoleTrueLPNPost hgen hC hblockLen)
  refine ⟨kR, sR, cR, dR, kI, sI, cI, dI, kL, sL, cL, dL,
    hcR, hdR, hcI, hdI, hcL, hdL, fun n B D hD => ?_⟩
  have h1 := hPRG n (guardedSampleControlProfile kR sR cR dR B)
    (svolePRGReduction generator C true (svoleTrueRealProc generator C) D) (hwrapR n B D hD)
  have h2 := hPRG n (guardedSampleControlProfile kI sI cI dI B)
    (svolePRGReduction generator C true (svoleTrueIdealProc generator C) D) (hwrapI n B D hD)
  have h3 := hLPN n (samplePrepareControlProfile kL sL cL dL B)
    (fun k w => svoleTrueLPNPost generator C k w >>= D k) (hwrapL n B D hD)
  exact (subfieldVOLEPCG_realView_true_advantage_le hgen hlen hC hblockLen D n).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) h3)

/-- Recover asymptotic `(subfieldVOLEPCG hgen hC hblockLen).Secure` from concrete finite-control
PRG and regular `DualLPN` bounds negligible along every polynomially bounded step profile. -/
theorem subfieldVOLEPCG_secure_of_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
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
    (subfieldVOLEPCG hgen hC hblockLen).Secure := by
  intro corrupt
  have _ : ComputableInPolyTime (fun n => dyadicSize (C.blocks n)) encUnary encUnary := by
    have _ := hC.blocks; polytime
  have _ : ComputableInPolyTime (fun n => dyadicSize (C.blockDepth n)) encUnary encUnary := by
    have _ := hC.blockDepth; polytime
  cases corrupt
  · obtain ⟨kR, sR, cR, dR, kI, sI, cI, dI, _, _, _, _, hsec⟩ :=
      subfieldVOLEPCG_secureAt_false_controlWithin hgen hlen hC hblockLen hPRG
    refine indistinguishable_of_controlWithin hsec fun B hB => ?_
    have _ := hnegPRG (guardedSampleControlProfile kR sR cR dR B)
      (polynomiallyBounded_guardedSampleSteps hB)
    have _ := hnegPRG (guardedSampleControlProfile kI sI cI dI B)
      (polynomiallyBounded_guardedSampleSteps hB)
    negligible
  · obtain ⟨kR, sR, cR, dR, kI, sI, cI, dI, kL, sL, cL, dL, _, _, _, _, _, _, hsec⟩ :=
      subfieldVOLEPCG_secureAt_true_controlWithin hgen hlen hC hblockLen hPRG hLPN
    refine indistinguishable_of_controlWithin hsec fun B hB => ?_
    have _ := hnegPRG (guardedSampleControlProfile kR sR cR dR B)
      (polynomiallyBounded_guardedSampleSteps hB)
    have _ := hnegPRG (guardedSampleControlProfile kI sI cI dI B)
      (polynomiallyBounded_guardedSampleSteps hB)
    have _ := hnegLPN (samplePrepareControlProfile kL sL cL dL B)
      (polynomiallyBounded_samplePrepareSteps hB)
    negligible

/-! ### 2. Exact `1 / 2` separations and concrete refutations on zero-column codes -/

/-- Deterministic polynomial-time distinguisher testing whether bit `0` of the sender correlation
word `r₀` in a framed `(k₁, r₀)` view is `false`. -/
@[expose] noncomputable def svoleFirstSyndromeBitDist : Distinguisher :=
  let dec := Decoder.pair Decoder.bits Decoder.bits
  fun _ w => pure (!(dec.decode w).2.getD 0 false)

/-- Uniform strict-PPT certificate for `svoleFirstSyndromeBitDist`. -/
theorem isPPT_svoleFirstSyndromeBitDist : IsPPT encBool svoleFirstSyndromeBitDist := by
  let dec := Decoder.pair Decoder.bits Decoder.bits
  have _ := dec.computableInPolyTime
  realize_ppt [svoleFirstSyndromeBitDist]

/-- Finite-control profile witness for `svoleFirstSyndromeBitDist`. -/
theorem exists_withinDistinguisherControl_svoleFirstSyndromeBitDist :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B svoleFirstSyndromeBitDist :=
  exists_withinControlProfile_of_isPPTOn isPPT_svoleFirstSyndromeBitDist.on

private theorem syndrome_getD_zero_false (C : RegularCode) (n : ℕ) (hlen : 0 < C.length n)
    (hcol : ∀ j x, (C.column n j x).getD 0 false = false) (pts : List (List Bool)) :
    (C.syndrome n pts).getD 0 false = false := by
  have hfold : ∀ l : List Bool, (∀ b ∈ l, b = false) → l.foldl Bool.xor false = false := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl; simp [List.foldl_cons, hl a (by simp), ih fun b hb => hl b (by simp [hb])]
  have hhead : (BitString.listXor (C.length n)
      (pts.zipIdx.map fun p => C.column n p.2 p.1))[0]? =
      some (((pts.zipIdx.map fun p => C.column n p.2 p.1).map
        (fun word => word[0]?.getD false)).foldl Bool.xor false) := by
    simp [BitString.listXor, hlen]
  simp only [RegularCode.syndrome, List.getD_eq_getElem?_getD, hhead, Option.getD_some]
  refine hfold _ fun b hb => ?_
  rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
  rcases List.mem_map.mp hw with ⟨p, _, rfl⟩
  simpa [List.getD_eq_getElem?_getD] using hcol p.2 p.1

/-- Whenever `0 < C.length n` and every column of `C` has bit `0` equal to `false`,
`svoleFirstSyndromeBitDist` separates `(subfieldVOLEPCG hgen hC hblockLen).realView true n` from
`idealView true n` with exact advantage `1 / 2`, independently of `generator`. -/
theorem advantage_subfieldVOLEPCG_true_zeroCol_eq_half {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {n : ℕ} (hlen : 0 < C.length n) (hcol : ∀ j x, (C.column n j x).getD 0 false = false) :
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
          (svoleFirstSyndromeBitDist n))
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
          (svoleFirstSyndromeBitDist n)) = 1 / 2 := by
  have hL : distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
      (svoleFirstSyndromeBitDist n) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, PCG.realView, subfieldVOLEPCG, ↓reduceIte,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def,
      svoleFirstSyndromeBitDist, Decoder.decode_enc]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ks _ => ?_
    obtain ⟨pts, htake⟩ := svoleExpandWord_false_take_length generator C n ks.1
    have hget : (svoleExpandWord generator C false n ks.1).getD 0 false =
        ((svoleExpandWord generator C false n ks.1).take (C.length n)).getD 0 false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlen]
    rw [hget, htake, syndrome_getD_zero_false C n hlen hcol pts]
    rfl
  have hR : distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
      (svoleFirstSyndromeBitDist n) = PMF.uniformOfFintype Bool := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
    have hbit : (PMF.uniformOfFintype (BitString (m + 1))).map (fun u => u 0) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
      ext b; cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    simp only [distinguishingGame_eq_bind, PCG.idealView, subfieldVOLEPCG,
      subfieldVOLECorrelation_rsample, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
      svoleFirstSyndromeBitDist, Decoder.decode_enc, hm]
    trans (ProbComp.eval (svoleGenWord generator C n)).bind fun _ => PMF.uniformOfFintype Bool
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun ks _ => ?_
      rw [BitString.uniformList, PMF.bind_map]
      simp_rw [Function.comp_def, fun (u : BitString (m + 1)) (rest : List Bool) =>
        show (List.ofFn u ++ rest).getD 0 false = u 0 by simp [List.getD_eq_getElem?_getD]]
      change (PMF.uniformOfFintype (BitString (m + 1))).bind
        (PMF.pure ∘ (Bool.not ∘ fun u => u 0)) = _
      rw [PMF.bind_pure_comp, ← PMF.map_comp, hbit, hnot]
    · exact PMF.bind_const _ _
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    apply NNReal.eq; rw [Game.coe_succProbability]; simp [PMF.uniformOfFintype_apply]
  rw [hL, hR, Game.advantage, hs1, hs2]
  exact NNReal.eq <| by
    change dist (1 : ℝ) ((1 / 2 : ℝ≥0) : ℝ) = ((1 / 2 : ℝ≥0) : ℝ)
    rw [Real.dist_eq]; norm_num

/-- Concrete refutation of `subfieldVOLEPCG.SecureAt true` at every error bound `< 1 / 2` over
arbitrary adversary classes and resource predicates whenever every column of `C` has bit `0` equal
to `false` at `n₀`. -/
theorem not_indistinguishableWithin_subfieldVOLEPCG_true_zeroCol_of_lt_half
    {Resource : Type*} {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hlen : 0 < C.length n₀)
    (hcol : ∀ j x, (C.column n₀ j x).getD 0 false = false)
    (hWithin : Within n₀ r₀ svoleFirstSyndromeBitDist) (hlt : ε n₀ r₀ < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n) (D n))
        (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n) (D n))
        Within ε := fun h =>
  not_lt_of_ge
    (advantage_subfieldVOLEPCG_true_zeroCol_eq_half hgen hC hblockLen hlen hcol ▸
      h n₀ r₀ _ hWithin) hlt

/-- Asymptotic non-vacuity refutation: `subfieldVOLEPCG` fails `PCG.SecureAt true` on any
efficient regular code whose columns frequently vanish at coordinate `0`. -/
theorem not_subfieldVOLEPCG_secureAt_true_of_zeroCol {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (hfreq : ∃ᶠ n in Filter.atTop,
      0 < C.length n ∧ ∀ j x, (C.column n j x).getD 0 false = false) :
    ¬ (subfieldVOLEPCG hgen hC hblockLen).SecureAt true := by
  intro hsec
  have hneg := hsec svoleFirstSyndromeBitDist isPPT_svoleFirstSyndromeBitDist
  have hge : ∃ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
          (svoleFirstSyndromeBitDist n))
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
          (svoleFirstSyndromeBitDist n)) :=
    hfreq.mono fun _ hn =>
      (advantage_subfieldVOLEPCG_true_zeroCol_eq_half hgen hC hblockLen hn.1 hn.2).ge
  exact not_negligible_of_frequently_ge (by norm_num) hge hneg

end Cslib.Crypto.Protocols.VOLE
