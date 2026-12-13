/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelHybrids
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainRandomSim
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Hop
import CslibFrontier.Foundations.Data.List.AllSome
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security for Programmable PRFs

Complements `CslibFrontier/Crypto/Computational/ProgrammablePRF/` with resource-indexed concrete
security predicates, asymptotic recovery bridges, explicit error-regime bounds, and concrete
necessity/sharpness refutations (`[GhoshalZhouShiPeng2025]`, `[BonehShoup2023]`):

1. **Finite-control concrete predicates and asymptotic recovery (`WithinTwoStageControl`,
   `TwoStage.IsPPT.exists_withinControl`, `FunctionFamily.randomToRandom_of_controlWithin`,
   `ProgrammablePRF.functionalProgPrivateWith_of_controlWithin`,
   `ProgrammablePRF.functionalProgPrivate_of_controlWithin`,
   `ProgrammablePRF.xorFunctionalProgPrivate_of_controlWithin`,
   `ProgrammablePRF.pseudorandom_of_indistinguishableWithin`,
   `ProgrammablePRF.pseudorandom_of_timeAndQueryBounded`):**
   Bridges finite-control two-stage resource profiles (`Encryption.StageControlProfile`) and
   concrete oracle resource bounds to `FunctionFamily.RandomToRandom`, `FunctionalProgPrivateWith`,
   `FunctionalProgPrivate`, `XorFunctionalProgPrivate`, and `ProgrammablePRF.Pseudorandom`.
2. **Concrete bounds for `ProgrammablePRF.parallel`
   (`failProbability_parallel_correctnessGame_zero`, `parallelCorrectError_lt_one`,
   `parallelPrivacyError_lt_one`, `parallel_functionalProgPrivateWith_of_reductionWithin`):**
   Gives the zero-output correctness boundary (complementing
   `failProbability_parallel_correctnessGame_le`), explicit `< 1` error regimes, and a conditional
   concrete `Game.IndistinguishableWithin` privacy transfer for the parallel output-expansion
   construction.
3. **Concrete `< 1` regimes, `< 1` sharpness, and boundary refutations
   (`binBallError_le_inv_two_pow`, `binBallError_one_le_iff`, `smallDomainCorrectError_lt_one`,
   `progFailAdversary`, `halfLeakProgFailAdversary`, `constHeadRtrAdv`, `firstBitConstQueryAdv`,
   `smallDomainEmptyBinAdv`, `not_smallDomainPRF_xorProgPrivate_of_tooFewBalls`):**
   Establishes explicit `< 1` inverse-power error regimes for `GGM.binBallError`, certified
   `WithinTwoStageControl` and `Game.WithinQueries` refutations (`= 1` and `< 1` sharpness at
   `2⁻¹`) for `⊥`-failure, non-random-to-random function families, and constant-eval PRFs, and a
   strict-PPT empty-bin attack refuting `smallDomainPRF` XOR privacy whenever `ballBits n + 2 ≤
   binBits n` and `2 ≤ binBits n`.

## Main definitions

* `Cslib.Crypto.WithinTwoStageControl`: finite-control `Encryption.StageControlProfile` predicate
  for `TwoStage` adversaries.
* `Cslib.Crypto.ProgrammablePRF.PseudorandomWithin`,
  `Cslib.Crypto.ProgrammablePRF.FunctionalProgPrivateWithWithin`,
  `Cslib.Crypto.FunctionFamily.RandomToRandomWithin`: resource-indexed concrete security
  predicates.
* `Cslib.Crypto.ProgrammablePRF.progFailAdversary`,
  `Cslib.Crypto.ProgrammablePRF.halfLeakProgFailAdversary`: certified two-stage adversaries
  witnessing `= 1` and `< 1` (`2⁻¹`) privacy failure when `prog` returns `none`.
* `Cslib.Crypto.GGM.smallDomainEmptyBinAdv`: strict-PPT empty-bin adversary witnessing privacy
  breakdown of `smallDomainPRF` when `ballBits n + 2 ≤ binBits n` and `2 ≤ binBits n`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Finite-control concrete predicates and asymptotic recovery -/

/-- A two-stage adversary satisfies finite-control profile `B : Encryption.StageControlProfile` at
security parameter `n` when its `choose` and `guess` stages run within `B.choose` and `B.guess`
respectively. -/
@[expose] def WithinTwoStageControl {I₁ O₁ I₂ O σ : Type}
    (encI₁ : I₁ ↪ List Bool) (encO₁ : O₁ ↪ List Bool)
    (encI₂ : I₂ ↪ List Bool) (encO : O ↪ List Bool) (encσ : σ ↪ List Bool)
    (n : ℕ) (B : Encryption.StageControlProfile) (A : ℕ → TwoStage I₁ O₁ I₂ O σ) : Prop :=
  WithinControlProfile (encProd encUnary encI₁) (encProd encO₁ encσ) n B.choose
      (fun ⟨m, x⟩ => (A m).choose x) ∧
    WithinControlProfile (encProd encUnary (encProd encσ encI₂)) encO n B.guess
      (fun ⟨m, s, x⟩ => (A m).guess s x)

/-- Every uniform strict-PPT `TwoStage` adversary runs within a fixed polynomially bounded
`Encryption.StageControlProfile` across all security parameters `n`. -/
theorem TwoStage.IsPPT.exists_withinControl {I₁ O₁ I₂ O σ : Type}
    {encI₁ : I₁ ↪ List Bool} {encO₁ : O₁ ↪ List Bool}
    {encI₂ : I₂ ↪ List Bool} {encO : O ↪ List Bool} {encσ : σ ↪ List Bool}
    {A : ℕ → TwoStage I₁ O₁ I₂ O σ} (hA : TwoStage.IsPPT encI₁ encO₁ encI₂ encO encσ A) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinTwoStageControl encI₁ encO₁ encI₂ encO encσ n B A := by
  obtain ⟨Bc, hBc, hwC⟩ := exists_withinControlProfile_of_isPPTOn hA.choose
  obtain ⟨Bg, hBg, hwG⟩ := exists_withinControlProfile_of_isPPTOn hA.guess
  exact ⟨⟨Bc, Bg⟩, hBc, hBg, fun n => ⟨hwC n, hwG n⟩⟩

namespace FunctionFamily

/-- Concrete resource-indexed random-to-random bound against `TwoStage` adversaries with saved
state `σ` encoded by `encσ`. -/
@[expose] def RandomToRandomWithin {Index σ Resource : Type}
    (F : FunctionFamily Index) (outLen : ℕ → ℕ)
    (Within : ℕ → Resource → (ℕ → TwoStage Unit Index (List Bool) Bool σ) → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin
    (fun adversary n => ProbComp.eval (F.randomToRandomRealGame outLen adversary n))
    (fun adversary n => ProbComp.eval (randomToRandomIdealGame outLen adversary n))
    Within ε

/-- Recover asymptotic `FunctionFamily.RandomToRandom` from finite-control
`WithinTwoStageControl` random-to-random bounds with error `δ n + ε n B` where `ε n B` is
negligible along polynomially bounded stage profiles. -/
theorem randomToRandom_of_controlWithin {Index : Type} (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (outLen : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (ε : ℕ → Encryption.StageControlProfile → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      F.RandomToRandomWithin outLen (WithinTwoStageControl encUnit encIndex encBits encBool encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    F.RandomToRandom encIndex outLen δ := by
  intro σ encσ adversary hA
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinControl
  exact ⟨fun n => ε n B, hneg B hBc hBg, fun n => hconc encσ n B adversary (hwB n)⟩

end FunctionFamily

namespace ProgrammablePRF

/-- Concrete resource-indexed pseudorandomness for a programmable PRF `P`. -/
@[expose] def PseudorandomWithin {MasterKey ProgKey Resource : Type}
    (P : ProgrammablePRF MasterKey ProgKey)
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin
    (fun adversary n => ProbComp.eval (P.prfRealGame adversary n))
    (fun adversary n => ProbComp.eval (prfIdealGameOn P.valid P.outLen adversary n))
    Within ε

/-- Generic concrete-to-asymptotic recovery of `ProgrammablePRF.Pseudorandom` along any
polynomial resource schedule class `PolyResource` covering `IsOraclePPT encBool`. -/
theorem pseudorandom_of_indistinguishableWithin {MasterKey ProgKey Resource : Type}
    (P : ProgrammablePRF MasterKey ProgKey)
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hconc : P.PseudorandomWithin Within ε)
    (hsched : ∀ adversary : OracleDistinguisher, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    P.Pseudorandom :=
  Game.IndistinguishableWithin.indistinguishable PolyResource hconc hsched hneg

/-- Recover `ProgrammablePRF.Pseudorandom` from concrete `(t, q, ε)` `WithinTimeAndQueries`
security when the error bound is negligible for all polynomially bounded time and query
schedules. -/
theorem pseudorandom_of_timeAndQueryBounded {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hconc : P.PseudorandomWithin (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    P.Pseudorandom :=
  Game.Indistinguishable.of_timeAndQueryBounded ε hconc hneg

/-- Concrete resource-indexed functional programming privacy for a fixed simulator `sim` and fixed
state type `σ`. -/
@[expose] def FunctionalProgPrivateWithWithin {MasterKey ProgKey Index σ Resource : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (F : FunctionFamily Index)
    (sim : ℕ → ProbComp ProgKey)
    (Within : ℕ → Resource → (ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) →
      Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin
    (fun adversary n => ProbComp.eval (P.progPrivRealGame F adversary n))
    (fun adversary n => ProbComp.eval (P.progPrivIdealGame sim adversary n))
    Within ε

/-- Recover `FunctionalProgPrivateWith` from finite-control `WithinTwoStageControl` privacy
bounds `δ n + ε n B` whose `ε` term is negligible along polynomially bounded stage profiles. -/
theorem functionalProgPrivateWith_of_controlWithin {MasterKey ProgKey Index : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) (sim : ℕ → ProbComp ProgKey)
    (δ : ℕ → ℝ≥0) (ε : ℕ → Encryption.StageControlProfile → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      P.FunctionalProgPrivateWithWithin F sim
        (WithinTwoStageControl encUnit (encProd encBits encIndex) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    P.FunctionalProgPrivateWith encProgKey encIndex F sim δ := by
  intro σ encσ adversary hA
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinControl
  exact ⟨fun n => ε n B, hneg B hBc hBg, fun n => hconc encσ n B adversary (hwB n)⟩

/-- Recover full `FunctionalProgPrivate` from finite-control `WithinTwoStageControl` privacy
bounds together with strict-PPT simulatability `IsPPTOn encUnary encProgKey sim`. -/
theorem functionalProgPrivate_of_controlWithin {MasterKey ProgKey Index : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) (sim : ℕ → ProbComp ProgKey)
    (hsim : IsPPTOn encUnary encProgKey sim) (δ : ℕ → ℝ≥0)
    (ε : ℕ → Encryption.StageControlProfile → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      P.FunctionalProgPrivateWithWithin F sim
        (WithinTwoStageControl encUnit (encProd encBits encIndex) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    P.FunctionalProgPrivate encProgKey encIndex F δ :=
  ⟨sim, hsim, functionalProgPrivateWith_of_controlWithin encProgKey P encIndex F sim δ ε hconc hneg⟩

/-- Recover `XorFunctionalProgPrivate` from finite-control `WithinTwoStageControl` privacy bounds
for the XOR family `xorFamily P.outLen` together with strict-PPT `sim`. -/
theorem xorFunctionalProgPrivate_of_controlWithin {MasterKey ProgKey : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (sim : ℕ → ProbComp ProgKey) (hsim : IsPPTOn encUnary encProgKey sim)
    (δ : ℕ → ℝ≥0) (ε : ℕ → Encryption.StageControlProfile → ℝ≥0)
    (hconc : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      P.FunctionalProgPrivateWithWithin (xorFamily P.outLen) sim
        (WithinTwoStageControl encUnit (encProd encBits encBits) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε n B)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    P.XorFunctionalProgPrivate encProgKey δ :=
  functionalProgPrivate_of_controlWithin encProgKey P encBits (xorFamily P.outLen) sim hsim δ ε
    hconc hneg

/-! ### 2. Concrete bounds and parameter regimes for `ProgrammablePRF.parallel` -/

/-- **Zero-output boundary for `parallel`:** when `outLen n = 0`, programming-correctness failure
is exact `0` regardless of `P`. -/
theorem failProbability_parallel_correctnessGame_zero {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    {n : ℕ} (h0 : outLen n = 0) {x : List Bool} :
    Game.failProbability (ProbComp.eval ((P.parallel outLen).correctnessGame n x [])) = 0 := by
  rw [← nonpos_iff_eq_zero, Game.failProbability_le_iff_apply_false_le]
  have hall : ([] : List (Option ProgKey)).allSome = some [] := List.allSome_map_some []
  simp [correctnessGame, parallel, h0, hall, BitString.listXor, pmf_norm, PMF.pure_apply]

/-- Explicit `< 1` parameter regime for `parallel` programming correctness:
`L * (2 * ν) < 1` whenever `2 * L * ν < 1`. -/
theorem parallelCorrectError_lt_one {L : ℕ} {ν : ℝ≥0} (h : (2 * L : ℝ≥0) * ν < 1) :
    (L : ℝ≥0) * (2 * ν) < 1 := by
  have heq : (L : ℝ≥0) * (2 * ν) = (2 * L : ℝ≥0) * ν := by ring
  simpa only [heq] using h

/-- Explicit `< 1` parameter regime for `parallel` functional programming privacy:
`L * δ + δ' < 1` whenever `(L : ℝ≥0) * δ < 1 - δ'`. -/
theorem parallelPrivacyError_lt_one {L : ℕ} {δ δ' : ℝ≥0}
    (h : (L : ℝ≥0) * δ < 1 - δ') : (L : ℝ≥0) * δ + δ' < 1 :=
  lt_tsub_iff_right.mp h

/-- Conditional concrete resource-indexed privacy transfer for `ProgrammablePRF.parallel`:
lifts concrete bounds `εXor` (against `xorFamily P.outLen` with `sim` under `HopWithin`) and
`εRtr` (against `F` under `RtrWithin`), together with pointwise single-bit correctness failure
`νc`, to concrete privacy of `(P.parallel outLen, F)` with simulator `parallelSim outLen sim`
and explicit bound `(outLen n : ℝ≥0) * (2 * νc n + εXor n (mapHop n r)) + ((2 : ℝ≥0) ^ n)⁻¹ +
εRtr n (mapRtr n r)`. -/
theorem parallel_functionalProgPrivateWith_of_reductionWithin
    {MasterKey ProgKey Index σ TargetRes HopRes RtrRes : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (hbit : ∀ n, P.outLen n = 1)
    {TargetWithin : ℕ → TargetRes →
      (ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ) → Prop}
    {HopWithin : ℕ → HopRes →
      (ℕ → TwoStage Unit (List Bool × List Bool) (Option ProgKey) Bool
        (ParallelHopState σ ProgKey)) → Prop}
    {RtrWithin : ℕ → RtrRes →
      (ℕ → TwoStage Unit Index (List Bool) Bool (σ × List Bool)) → Prop}
    (mapHop : ℕ → TargetRes → HopRes) (mapRtr : ℕ → TargetRes → RtrRes)
    (hmapHop : ∀ n r adversary, TargetWithin n r adversary →
      HopWithin n (mapHop n r) (parallelHopReduction P outLen sim F adversary))
    (hmapRtr : ∀ n r adversary, TargetWithin n r adversary →
      RtrWithin n (mapRtr n r) (parallelRtrReduction P outLen sim adversary))
    {νc : ℕ → ℝ≥0}
    (hcor : ∀ n x b, P.valid n x = true →
      Game.failProbability (ProbComp.eval (P.correctnessGame n x [b])) ≤ νc n)
    {εXor : ℕ → HopRes → ℝ≥0} {εRtr : ℕ → RtrRes → ℝ≥0}
    (hpriv : P.FunctionalProgPrivateWithWithin (xorFamily P.outLen) sim HopWithin εXor)
    (hrtr : F.RandomToRandomWithin outLen RtrWithin εRtr) :
    (P.parallel outLen).FunctionalProgPrivateWithWithin F (parallelSim outLen sim) TargetWithin
      fun n r =>
        (outLen n : ℝ≥0) * (2 * νc n + εXor n (mapHop n r)) + ((2 : ℝ≥0) ^ n)⁻¹ +
          εRtr n (mapRtr n r) := by
  intro n r adversary hA
  let frame := progPrivFrame (P.parallel outLen) adversary n
  have hB := hpriv n (mapHop n r) (parallelHopReduction P outLen sim F adversary) (hmapHop n r _ hA)
  have hC := hrtr n (mapRtr n r) (parallelRtrReduction P outLen sim adversary) (hmapRtr n r _ hA)
  have hhop := (advantage_parallelHopHybrid_le P outLen sim F adversary n (hbit n)).trans
    (add_le_add_left (mul_le_mul_right hB _) _)
  refine Game.advantage_le_of_approxEq (calc
      Pr[(P.parallel outLen).progPrivRealGame F adversary n]
        = Pr[frame (parallelHyb2 P outLen F adversary n)] := by
          rw [eval_progPrivRealGame_parallel]
      _ ≈[_] Pr[frame (parallelHopHybrid P outLen sim F adversary n 0)] :=
          Game.approxEq_of_advantage_le
            (advantage_parallelHyb2_le P outLen sim F adversary n (hcor n))
      _ ≈[_] Pr[frame (parallelHopHybrid P outLen sim F adversary n (outLen n))] :=
          Game.approxEq_of_advantage_le hhop
      _ = Pr[F.randomToRandomRealGame outLen (parallelRtrReduction P outLen sim adversary) n] := by
          rw [eval_parallelHopHybrid_last]
      _ ≈[_] Pr[FunctionFamily.randomToRandomIdealGame outLen
          (parallelRtrReduction P outLen sim adversary) n] := Game.approxEq_of_advantage_le hC
      _ = Pr[(P.parallel outLen).progPrivIdealGame (parallelSim outLen sim) adversary n] := by
          rw [eval_progPrivIdealGame_parallelSim]) (le_of_eq (by push_cast; ring))

end ProgrammablePRF

/-! ### 3. Concrete `< 1` regimes, sharpness, and boundary refutations -/

namespace GGM

/-- Explicit inverse-power `< 1` parameter regime for `binBallError`: whenever
`binBits n + 2 * k ≤ ballBits n`, the statistical privacy error `√(n / m) / 2` is at most
`(2 ^ (k + 1))⁻¹ < 1`. In particular, `binBits n ≤ ballBits n` already gives error `≤ 2⁻¹ < 1`. -/
theorem binBallError_le_inv_two_pow {binBits ballBits : ℕ → ℕ} {n k : ℕ}
    (hk : binBits n + 2 * k ≤ ballBits n) :
    binBallError binBits ballBits n ≤ ((2 : ℝ≥0) ^ (k + 1))⁻¹ := by
  rw [binBallError, div_le_iff₀ two_pos]
  have hpow : (2 : ℝ≥0) ^ (k + 1) ≠ 0 := by positivity
  have hmul : ((2 : ℝ≥0) ^ (k + 1))⁻¹ * 2 = ((2 : ℝ≥0) ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  rw [hmul, NNReal.sqrt_le_iff_le_sq, div_le_iff₀ (by positivity)]
  calc (2 : ℝ≥0) ^ binBits n
      ≤ (2 : ℝ≥0) ^ (binBits n + 2 * k) / (2 : ℝ≥0) ^ (2 * k) := by
          rw [pow_add, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (2 : ℝ≥0) ^ ballBits n / (2 : ℝ≥0) ^ (2 * k) := by
          gcongr
          norm_num
    _ = (((2 : ℝ≥0) ^ k)⁻¹) ^ 2 * (2 : ℝ≥0) ^ ballBits n := by
          rw [inv_pow, ← pow_mul, mul_comm k 2, div_eq_inv_mul]

/-- Exact vacuity threshold of `binBallError`: `1 ≤ binBallError binBits ballBits n` whenever
`ballBits n + 2 ≤ binBits n` (equivalently `4 * 2 ^ ballBits n ≤ 2 ^ binBits n`). -/
theorem binBallError_one_le_iff (binBits ballBits : ℕ → ℕ) (n : ℕ) :
    1 ≤ binBallError binBits ballBits n ↔ ballBits n + 2 ≤ binBits n :=
  not_lt.symm.trans ((binBallError_lt_one_iff binBits ballBits n).not.trans not_lt)

/-- Explicit `< 1` regime for the `smallDomainPRF` programming-correctness error bound
`2 * (miss + adv) + (2 ^ n)⁻¹`. -/
theorem smallDomainCorrectError_lt_one {n : ℕ} {miss adv : ℝ≥0}
    (herr : 2 * (miss + adv) < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    2 * (miss + adv) + ((2 : ℝ≥0) ^ n)⁻¹ < 1 :=
  lt_tsub_iff_right.mp herr

end GGM

namespace ProgrammablePRF

/-! #### 3a. Concrete `⊥`-failure refutation and `< 1` sharpness (`= 1` and `= 2⁻¹`) -/

/-- Uniform strict-PPT `TwoStage` adversary that chooses `(x₀ n, Δ₀ n)` and accepts iff the
received key is `none` (`⊥`). -/
@[expose] noncomputable def progFailAdversary {ProgKey : Type} (x₀ Δ₀ : ℕ → List Bool) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option ProgKey) Bool Unit :=
  fun n => ⟨fun _ => pure ((x₀ n, Δ₀ n), ()), fun _ sk => pure sk.isNone⟩

/-- Uniform strict-PPT `< 1` sharpness adversary (`advantage = 2⁻¹`): gates `sk.isNone` on one
fair coin flip. -/
@[expose] noncomputable def halfLeakProgFailAdversary {ProgKey : Type} (x₀ Δ₀ : ℕ → List Bool) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option ProgKey) Bool Unit :=
  fun n =>
    { choose := fun _ => pure ((x₀ n, Δ₀ n), ())
      guess := fun _ sk => do
        let coin ← ProbComp.uniform Bool
        return coin && sk.isNone }

theorem isPPT_progFailAdversary {ProgKey : Type} (encProgKey : ProgKey ↪ List Bool)
    {x₀ Δ₀ : ℕ → List Bool} (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hΔ₀ : ComputableInPolyTime Δ₀ encUnary encBits) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encProgKey) encBool encUnit
      (progFailAdversary x₀ Δ₀) where
  choose := by realize_ppt [progFailAdversary]
  guess := by realize_ppt [progFailAdversary]

theorem isPPT_halfLeakProgFailAdversary {ProgKey : Type} (encProgKey : ProgKey ↪ List Bool)
    {x₀ Δ₀ : ℕ → List Bool} (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hΔ₀ : ComputableInPolyTime Δ₀ encUnary encBits) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encProgKey) encBool encUnit
      (halfLeakProgFailAdversary x₀ Δ₀) where
  choose := by realize_ppt [halfLeakProgFailAdversary]
  guess := by realize_ppt [halfLeakProgFailAdversary]

private theorem eval_progPriv_progFail {MasterKey ProgKey Index : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (F : FunctionFamily Index)
    (sim : ℕ → ProbComp ProgKey) (x₀ : ℕ → List Bool) (i₀ : ℕ → Index) (n : ℕ)
    (hvalid : P.valid n (x₀ n) = true)
    (hnone : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      ∀ v ∈ (ProbComp.eval (F.apply n (i₀ n) (P.eval n msk (x₀ n)))).support,
        ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none) :
    ProbComp.eval (P.progPrivRealGame F
        (fun k => ⟨fun _ => pure ((x₀ k, i₀ k), ()), fun _ sk => pure sk.isNone⟩) n) =
      PMF.pure true ∧
    ProbComp.eval (P.progPrivIdealGame sim
        (fun k => ⟨fun _ => pure ((x₀ k, i₀ k), ()), fun _ sk => pure sk.isNone⟩) n) =
      PMF.pure false := by
  constructor
  · simp only [progPrivRealGame, hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support (ProbComp.eval (P.gen n)) _
      (fun _ => PMF.pure true) fun msk hmsk => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support
      (ProbComp.eval (F.apply n (i₀ n) (P.eval n msk (x₀ n)))) _ (fun _ => PMF.pure true)
      fun v hv => ?_).trans (PMF.bind_const _ _)
    rw [hnone msk hmsk v hv, PMF.pure_bind]
    simp
  · simp only [progPrivIdealGame, hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, Option.isNone_some]
    exact PMF.bind_const _ _

/-- **Exact `= 1` privacy break from `⊥` failure:** at any `(n, x₀ n, Δ₀ n)` where `P.prog`
outputs `none` with probability `1` on `xorFamily P.outLen` challenges, `progFailAdversary`
achieves advantage `1` against every simulator `sim`. -/
theorem advantage_progFailAdversary_eq_one {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (sim : ℕ → ProbComp ProgKey)
    (x₀ Δ₀ : ℕ → List Bool) (n : ℕ) (hvalid : P.valid n (x₀ n) = true)
    (hnone : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      ∀ v ∈ (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n) (P.eval n msk (x₀ n)))).support,
        ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none) :
    Game.advantage
      (ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen) (progFailAdversary x₀ Δ₀) n))
      (ProbComp.eval (P.progPrivIdealGame sim (progFailAdversary x₀ Δ₀) n)) = 1 := by
  have hev := eval_progPriv_progFail P (xorFamily P.outLen) sim x₀ Δ₀ n hvalid hnone
  change Game.advantage
    (ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen)
      (fun k => ⟨fun _ => pure ((x₀ k, Δ₀ k), ()), fun _ sk => pure sk.isNone⟩) n))
    (ProbComp.eval (P.progPrivIdealGame sim
      (fun k => ⟨fun _ => pure ((x₀ k, Δ₀ k), ()), fun _ sk => pure sk.isNone⟩) n)) = 1
  rw [hev.1, hev.2, Game.advantage_pure_true_left]
  exact NNReal.eq (by rw [Game.coe_failProbability, PMF.pure_apply]; simp)

/-- **Concrete `< 1` sharpness (`advantage = 2⁻¹`):** `halfLeakProgFailAdversary x₀ Δ₀` achieves
exact advantage `2⁻¹` against every simulator `sim` whenever `P.prog` returns `none` at
`(x₀ n, Δ₀ n)`. -/
theorem advantage_halfLeakProgFailAdversary_eq_half {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (sim : ℕ → ProbComp ProgKey)
    (x₀ Δ₀ : ℕ → List Bool) (n : ℕ) (hvalid : P.valid n (x₀ n) = true)
    (hnone : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      ∀ v ∈ (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n) (P.eval n msk (x₀ n)))).support,
        ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none) :
    Game.advantage
      (ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen)
        (halfLeakProgFailAdversary x₀ Δ₀) n))
      (ProbComp.eval (P.progPrivIdealGame sim (halfLeakProgFailAdversary x₀ Δ₀) n)) = 2⁻¹ := by
  have hreal :
      ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen) (halfLeakProgFailAdversary x₀ Δ₀) n) =
        PMF.uniformOfFintype Bool := by
    simp only [progPrivRealGame, halfLeakProgFailAdversary, hvalid, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support (ProbComp.eval (P.gen n)) _
      (fun _ => PMF.uniformOfFintype Bool) fun msk hmsk => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support
      (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n) (P.eval n msk (x₀ n)))) _
      (fun _ => PMF.uniformOfFintype Bool) fun v hv => ?_).trans (PMF.bind_const _ _)
    rw [hnone msk hmsk v hv, PMF.pure_bind, Option.isNone_none, ProbComp.eval_uniform]
    have hfun : (fun x : Bool => PMF.pure (x && true)) = PMF.pure := by
      funext x; cases x <;> rfl
    rw [hfun, PMF.bind_pure]
  have hideal :
      ProbComp.eval (P.progPrivIdealGame sim (halfLeakProgFailAdversary x₀ Δ₀) n) =
        PMF.pure false := by
    simp only [progPrivIdealGame, halfLeakProgFailAdversary, hvalid, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, Option.isNone_some, Bool.and_false,
      PMF.bind_const]
  rw [hreal, hideal, Game.advantage_pure_false]
  apply NNReal.eq
  rw [Game.coe_succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

/-- Concrete `WithinTwoStageControl` privacy refutation: no concrete bound `< 1` can hold when
`progFailAdversary x₀ Δ₀` forces `P.prog` to fail with probability `1`. -/
theorem not_functionalProgPrivateWithin_of_prog_none {MasterKey ProgKey : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (sim : ℕ → ProbComp ProgKey) {x₀ Δ₀ : ℕ → List Bool}
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hΔ₀ : ComputableInPolyTime Δ₀ encUnary encBits)
    (n : ℕ) (hvalid : P.valid n (x₀ n) = true)
    (hnone : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      ∀ v ∈ (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n) (P.eval n msk (x₀ n)))).support,
        ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0} (hε : ∀ B, ε n B < 1) :
    ¬ P.FunctionalProgPrivateWithWithin (xorFamily P.outLen) sim
        (WithinTwoStageControl encUnit (encProd encBits encBits) (encOption encProgKey) encBool
          encUnit) ε := by
  intro hind
  obtain ⟨B, _, _, hwB⟩ := (isPPT_progFailAdversary encProgKey hx₀ hΔ₀).exists_withinControl
  exact not_le_of_gt (hε B)
    ((advantage_progFailAdversary_eq_one P sim x₀ Δ₀ n hvalid hnone).symm.trans_le
      (hind n B (progFailAdversary x₀ Δ₀) (hwB n)))

/-- Concrete `< 1` sharpness refutation: no `WithinTwoStageControl` bound `< 2⁻¹` can hold under
the same `⊥`-failure witness. -/
theorem not_functionalProgPrivateWithin_half_of_prog_none {MasterKey ProgKey : Type}
    (encProgKey : ProgKey ↪ List Bool) (P : ProgrammablePRF MasterKey ProgKey)
    (sim : ℕ → ProbComp ProgKey) {x₀ Δ₀ : ℕ → List Bool}
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hΔ₀ : ComputableInPolyTime Δ₀ encUnary encBits)
    (n : ℕ) (hvalid : P.valid n (x₀ n) = true)
    (hnone : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      ∀ v ∈ (ProbComp.eval ((xorFamily P.outLen).apply n (Δ₀ n) (P.eval n msk (x₀ n)))).support,
        ProbComp.eval (P.prog n msk (x₀ n) v) = PMF.pure none)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0} (hε : ∀ B, ε n B < 2⁻¹) :
    ¬ P.FunctionalProgPrivateWithWithin (xorFamily P.outLen) sim
        (WithinTwoStageControl encUnit (encProd encBits encBits) (encOption encProgKey) encBool
          encUnit) ε := by
  intro hind
  obtain ⟨B, _, _, hwB⟩ := (isPPT_halfLeakProgFailAdversary encProgKey hx₀ hΔ₀).exists_withinControl
  exact not_le_of_gt (hε B)
    ((advantage_halfLeakProgFailAdversary_eq_half P sim x₀ Δ₀ n hvalid hnone).symm.trans_le
      (hind n B (halfLeakProgFailAdversary x₀ Δ₀) (hwB n)))

/-! #### 3b. Concrete `WithinTwoStageControl` and `WithinQueries` refutations -/

/-- Certified `TwoStage` distinguisher for a fixed index sequence `i₀` testing `y.headD (!b) = b`.
-/
@[expose] def constHeadRtrAdv {Index : Type} (i₀ : ℕ → Index) (b : Bool) :
    ℕ → TwoStage Unit Index (List Bool) Bool Unit :=
  fun n => ⟨fun _ => pure (i₀ n, ()), fun _ y => pure (y.headD (!b) == b)⟩

theorem isPPT_constHeadRtrAdv {Index : Type} {encIndex : Index ↪ List Bool} {i₀ : ℕ → Index}
    (hi₀ : ComputableInPolyTime i₀ encUnary encIndex) (b : Bool) :
    TwoStage.IsPPT encUnit encIndex encBits encBool encUnit (constHeadRtrAdv i₀ b) where
  choose := by realize_ppt [constHeadRtrAdv]
  guess := by realize_ppt [constHeadRtrAdv]

/-- Whenever `F.apply n (i₀ n) u` always returns a word with first bit `b` on `outLen n`-bit
uniform inputs (`1 ≤ outLen n`), `constHeadRtrAdv i₀ b` achieves exact random-to-random advantage
`2⁻¹`, refuting any `WithinTwoStageControl` bound `< 2⁻¹`. -/
theorem advantage_constHeadRtrAdv_eq_half {Index : Type} {F : FunctionFamily Index}
    {outLen : ℕ → ℕ} {i₀ : ℕ → Index} {b : Bool} {n : ℕ} (hout : 1 ≤ outLen n)
    (hhead : ∀ u ∈ (BitString.uniformList (outLen n)).support,
      ∀ w ∈ (ProbComp.eval (F.apply n (i₀ n) u)).support, w.headD (!b) = b) :
    Game.advantage
      (ProbComp.eval (F.randomToRandomRealGame outLen (constHeadRtrAdv i₀ b) n))
      (ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen (constHeadRtrAdv i₀ b) n)) =
      2⁻¹ := by
  have hreal : ProbComp.eval (F.randomToRandomRealGame outLen (constHeadRtrAdv i₀ b) n) =
      PMF.pure true := by
    simp only [FunctionFamily.randomToRandomRealGame, constHeadRtrAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    refine (Probability.PMF.bind_congr_on_support (BitString.uniformList (outLen n)) _
      (fun _ => PMF.pure true) fun u hu => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support (ProbComp.eval (F.apply n (i₀ n) u)) _
      (fun _ => PMF.pure true) fun w hw => ?_).trans (PMF.bind_const _ _)
    rw [hhead u hu w hw]
    simp
  have hsplit : BitString.uniformList (outLen n) =
      (PMF.uniformOfFintype Bool).bind fun c =>
        (BitString.uniformList (outLen n - 1)).map fun rest => c :: rest := by
    obtain ⟨m, hm⟩ : ∃ m, outLen n = m + 1 := ⟨outLen n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, BitString.uniformList_succ]
  have hideal : ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen
      (constHeadRtrAdv i₀ b) n) = PMF.uniformOfFintype Bool := by
    simp only [FunctionFamily.randomToRandomIdealGame, constHeadRtrAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    rw [hsplit, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, List.headD_cons, PMF.bind_const]
    have hmap : ((PMF.uniformOfFintype Bool).bind fun c => PMF.pure (c == b)) =
        (PMF.uniformOfFintype Bool).map fun c => c == b := rfl
    rw [hmap]
    cases b
    · exact Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm
    · have hid : (fun c : Bool => c == true) = id := by funext c; simp
      rw [hid, PMF.map_id]
  rw [hreal, hideal, Game.advantage_pure_true_left]
  apply NNReal.eq
  rw [Game.coe_failProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

/-- Concrete `WithinTwoStageControl` refutation for any function family whose member `i₀ n` has
deterministic first output bit `b`: no concrete bound `< 2⁻¹` holds. -/
theorem not_randomToRandomWithin_of_constHead {Index : Type} {encIndex : Index ↪ List Bool}
    {F : FunctionFamily Index} {outLen : ℕ → ℕ} {i₀ : ℕ → Index}
    (hi₀ : ComputableInPolyTime i₀ encUnary encIndex) (b : Bool) {n : ℕ} (hout : 1 ≤ outLen n)
    (hhead : ∀ u ∈ (BitString.uniformList (outLen n)).support,
      ∀ w ∈ (ProbComp.eval (F.apply n (i₀ n) u)).support, w.headD (!b) = b)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0} (hε : ∀ B, ε n B < 2⁻¹) :
    ¬ F.RandomToRandomWithin outLen
        (WithinTwoStageControl encUnit encIndex encBits encBool encUnit) ε := by
  intro hind
  obtain ⟨B, _, _, hwB⟩ := (isPPT_constHeadRtrAdv hi₀ b).exists_withinControl
  exact not_le_of_gt (hε B)
    ((advantage_constHeadRtrAdv_eq_half hout hhead).symm.trans_le
      (hind n B (constHeadRtrAdv i₀ b) (hwB n)))

/-- Minimal `1`-query `OracleDistinguisher` querying `x₀ n` and checking whether its first bit
equals `b`. -/
@[expose] noncomputable def firstBitConstQueryAdv (x₀ : ℕ → List Bool) (b : Bool) :
    OracleDistinguisher :=
  fun n _ => do
    let reply ← List.take 1 <$> ProbOracleComp.query ((), x₀ n)
    return (reply.headD (!b) == b)

theorem isQueryBounded_firstBitConstQueryAdv (x₀ : ℕ → List Bool) (b : Bool) (n : ℕ) :
    (firstBitConstQueryAdv x₀ b n []).IsQueryBounded 1 := by
  unfold firstBitConstQueryAdv
  exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0)

theorem isOraclePPT_firstBitConstQueryAdv {x₀ : ℕ → List Bool}
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits) (b : Bool) :
    IsOraclePPT encBool (firstBitConstQueryAdv x₀ b) := by
  unfold IsOraclePPT firstBitConstQueryAdv
  realize_ppt

/-- Concrete `1`-query PRF break: if `P.eval n msk (x₀ n)` has fixed first bit `b` at valid
point `x₀ n` (`P.outLen n = 1`), then `firstBitConstQueryAdv x₀ b` achieves advantage `2⁻¹`,
refuting any `Game.WithinQueries` bound `< 2⁻¹` at `q ≥ 1`. -/
theorem advantage_firstBitConstQueryAdv_eq_half {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (x₀ : ℕ → List Bool) (b : Bool) (n : ℕ)
    (hvalid : P.valid n (x₀ n) = true) (hout : P.outLen n = 1)
    (hhead : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      (P.eval n msk (x₀ n)).headD (!b) = b) :
    Game.advantage (ProbComp.eval (P.prfRealGame (firstBitConstQueryAdv x₀ b) n))
      (ProbComp.eval (prfIdealGameOn P.valid P.outLen (firstBitConstQueryAdv x₀ b) n)) = 2⁻¹ := by
  have hreal : ProbComp.eval (P.prfRealGame (firstBitConstQueryAdv x₀ b) n) = PMF.pure true := by
    simp only [prfRealGame, firstBitConstQueryAdv, ProbComp.eval_bind, ProbOracleComp.run_bind,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, hvalid, ↓reduceIte]
    refine (Probability.PMF.bind_congr_on_support (ProbComp.eval (P.gen n)) _
      (fun _ => PMF.pure true) fun msk hmsk => ?_).trans (PMF.bind_const _ _)
    obtain ⟨hb0, rest, hrest⟩ : ∃ a rest, P.eval n msk (x₀ n) = a :: rest := by
      have hlen := P.eval_length n msk hmsk (x₀ n) hvalid
      cases h : P.eval n msk (x₀ n) with
      | nil => simp [h, hout] at hlen
      | cons a rest => exact ⟨a, rest, rfl⟩
    have ha : hb0 = b := by
      have h' := hhead msk hmsk
      rw [hrest, List.headD_cons] at h'
      exact h'
    simp [hrest, ha]
  have hideal : ProbComp.eval (prfIdealGameOn P.valid P.outLen (firstBitConstQueryAdv x₀ b) n) =
      PMF.uniformOfFintype Bool := by
    rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    simp only [firstBitConstQueryAdv, cachedRandomFunctionOracle, hvalid, hout,
      eval_cachedSamplerOracle, cachedDistOracle, memoize, List.lookup_nil, ↓reduceIte,
      BitString.eval_sampleList, BitString.uniformList_succ 0, BitString.uniformList_zero,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map_bind,
      PMF.pure_map, Prod.map_apply, id_eq]
    have hmap : ((PMF.uniformOfFintype Bool).map fun c : Bool => (c :: [] : List Bool)).map
        (fun w : List Bool => w.headD (!b) == b) = PMF.uniformOfFintype Bool := by
      rw [PMF.map_comp]
      cases b
      · exact Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm
      · have hid : ((fun w : List Bool => w.headD (!true) == true) ∘
            fun c : Bool => (c :: [] : List Bool)) = id := by funext c; simp
        rw [hid, PMF.map_id]
    simpa [PMF.map] using hmap
  rw [hreal, hideal, Game.advantage_pure_true_left]
  apply NNReal.eq
  rw [Game.coe_failProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

theorem not_pseudorandomWithin_queries_of_constEval {MasterKey ProgKey : Type}
    (P : ProgrammablePRF MasterKey ProgKey) (x₀ : ℕ → List Bool) (b : Bool) (n q : ℕ)
    (hq : 1 ≤ q) (hvalid : P.valid n (x₀ n) = true) (hout : P.outLen n = 1)
    (hhead : ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
      (P.eval n msk (x₀ n)).headD (!b) = b)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε n q < 2⁻¹) :
    ¬ P.PseudorandomWithin (Game.WithinQueries (Query := Unit × List Bool) (α := Bool)
        (spec := fun _ => List Bool)) ε := by
  intro hind
  have hqb : (firstBitConstQueryAdv x₀ b n []).IsQueryBounded q :=
    (isQueryBounded_firstBitConstQueryAdv x₀ b n).mono hq
  exact not_le_of_gt hε
    ((advantage_firstBitConstQueryAdv_eq_half P x₀ b n hvalid hout hhead).symm.trans_le
      (hind n q (firstBitConstQueryAdv x₀ b) hqb))

end ProgrammablePRF

/-! #### 3c. Strict-PPT empty-bin necessity attack on `smallDomainPRF` (`m > n / 4`) -/

namespace GGM

/-- Uniform strict-PPT empty-bin adversary against `smallDomainPRF`: draws a random `binBits n`-bit
point `x`, requests programming to `Eval(x) ⊕ [true]` (so `smallDomainProg` punctures in bin `x`
rather than the special bin), and accepts iff programming returns `none` (`⊥`). -/
@[expose] noncomputable def smallDomainEmptyBinAdv (binBits : ℕ → ℕ) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option SmallDomainProgKey) Bool Unit :=
  fun n =>
    { choose := fun _ => do
        let x ← BitString.sampleList (binBits n)
        pure ((x, [true]), ())
      guess := fun _ sk => pure sk.isNone }

/-- `smallDomainEmptyBinAdv binBits` is uniform strict PPT whenever `binBits` is computable in
polynomial time in unary. -/
theorem isPPT_smallDomainEmptyBinAdv {binBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encSmallDomainProgKey) encBool
      encUnit (smallDomainEmptyBinAdv binBits) where
  choose := by
    have _ := hbinBits.polynomiallyBounded
    realize_ppt [smallDomainEmptyBinAdv]
  guess := by realize_ppt [smallDomainEmptyBinAdv]

/-- Ideal privacy game against `smallDomainEmptyBinAdv` rejects deterministically
(`= PMF.pure false`) for every simulator `sim`, because `progPrivIdealGame` always supplies
`some sk`. -/
private theorem eval_progPrivIdealGame_smallDomainEmptyBinAdv
    (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)
    (sim : ℕ → ProbComp SmallDomainProgKey) (n : ℕ) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame sim
      (smallDomainEmptyBinAdv binBits) n) = PMF.pure false := by
  simp only [ProgrammablePRF.progPrivIdealGame, smallDomainEmptyBinAdv, ProbComp.eval_bind,
    ProbComp.eval_pure, Option.isNone_some]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x _ => ?_).trans
    (PMF.bind_const _ _)
  split_ifs
  · exact (ProbComp.eval_bind _ _).trans (PMF.bind_const _ _)
  · exact ProbComp.eval_pure _

private theorem card_good_emptyBins_ge (binBits ballBits : ℕ) (occupied : Finset ℕ)
    (hocc : occupied.card ≤ 2 ^ ballBits) :
    2 ^ binBits - 1 - 2 ^ ballBits ≤
      (Finset.univ.filter fun t : Fin (2 ^ binBits) =>
        t.val ≠ specialBin binBits ∧ t.val ∉ occupied).card := by
  let bad : Finset (Fin (2 ^ binBits)) :=
    Finset.univ.filter fun t => t.val = specialBin binBits ∨ t.val ∈ occupied
  have hsub : Finset.univ \ bad ⊆
      Finset.univ.filter fun t : Fin (2 ^ binBits) =>
        t.val ≠ specialBin binBits ∧ t.val ∉ occupied := fun t ht => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_or, bad] at ht ⊢
    exact ht
  have hbad1 : (Finset.univ.filter fun t : Fin (2 ^ binBits) =>
      t.val = specialBin binBits).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ ha _ hb => Fin.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hbad2 : (Finset.univ.filter fun t : Fin (2 ^ binBits) =>
      t.val ∈ occupied).card ≤ occupied.card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ ht => (Finset.mem_filter.mp ht).2)
      fun _ _ _ _ h => Fin.ext h
  have hbad_le : bad.card ≤ 1 + 2 ^ ballBits := by
    have hunion : bad ⊆
        (Finset.univ.filter fun t : Fin (2 ^ binBits) => t.val = specialBin binBits) ∪
          (Finset.univ.filter fun t : Fin (2 ^ binBits) => t.val ∈ occupied) := fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, bad] at ht ⊢
      exact ht
    calc bad.card ≤ _ := Finset.card_le_card hunion
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 1 + occupied.card := add_le_add hbad1 hbad2
      _ ≤ 1 + 2 ^ ballBits := Nat.add_le_add_left hocc 1
  calc 2 ^ binBits - 1 - 2 ^ ballBits
      = (Finset.univ : Finset (Fin (2 ^ binBits))).card - (1 + 2 ^ ballBits) := by
          rw [Finset.card_fin]; omega
    _ ≤ (Finset.univ : Finset (Fin (2 ^ binBits))).card - bad.card :=
          Nat.sub_le_sub_left hbad_le _
    _ ≤ (Finset.univ \ bad).card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
          omega
    _ ≤ _ := Finset.card_le_card hsub

private theorem emptyBin_inner_ge
    (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)
    (n : ℕ) (msk : SmallDomainKey) :
    (((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n : ℝ≥0∞) ≤
      ((BitString.uniformList (binBits n)).bind fun x =>
        if (x.length == binBits n && x != List.replicate (binBits n) true) = true then
          (ProbComp.eval (smallDomainProg generator binBits ballBits n msk x
            (BitString.listXor 1
              [smallDomainEval generator binBits ballBits n msk x, [true]]))).bind
            fun sk => PMF.pure sk.isNone
        else PMF.pure false) true := by
  rw [uniformList_eq_map_binaryWord, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  let occupied : Finset ℕ :=
    ((allWords (ballBits n)).map fun ball =>
      shiftBin (binBits n) (leafBin (binBits n) (eval generator msk.puncturable (padTo n ball)))
        msk.offset).toFinset
  let good : Finset (Fin (2 ^ binBits n)) :=
    Finset.univ.filter fun t => t.val ≠ specialBin (binBits n) ∧ t.val ∉ occupied
  have hgood_card := card_good_emptyBins_ge (binBits n) (ballBits n) occupied
    ((List.toFinset_card_le _).trans (by simp [allWords]))
  have hterm (t : Fin (2 ^ binBits n)) (ht : t ∈ good) :
      PMF.uniformOfFintype (Fin (2 ^ binBits n)) t *
        ((if ((BitString.binaryWord (binBits n) t).length == binBits n &&
            BitString.binaryWord (binBits n) t != List.replicate (binBits n) true) = true then
          (ProbComp.eval (smallDomainProg generator binBits ballBits n msk
            (BitString.binaryWord (binBits n) t)
            (BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk
              (BitString.binaryWord (binBits n) t), [true]]))).bind fun sk => PMF.pure sk.isNone
        else PMF.pure false) true) =
      ((2 ^ binBits n : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at ht
    have hne_rep : BitString.binaryWord (binBits n) t ≠ List.replicate (binBits n) true := by
      intro hrep
      have hval := congrArg BitString.binaryValue hrep
      rw [BitString.binaryValue_binaryWord] at hval
      have hspec := BitString.binaryValue_replicate_true (binBits n)
      exact ht.1 (by unfold specialBin; omega)
    have hvalid : ((BitString.binaryWord (binBits n) t).length == binBits n &&
        BitString.binaryWord (binBits n) t != List.replicate (binBits n) true) = true := by
      simp [BitString.length_binaryWord t.isLt, hne_rep]
    have hxor_ne :
        BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk
          (BitString.binaryWord (binBits n) t), [true]] ≠
        smallDomainEval generator binBits ballBits n msk (BitString.binaryWord (binBits n) t) := by
      simp [smallDomainEval, BitString.listXor]
    have hempty : ballsInBin generator binBits ballBits n msk.puncturable msk.offset
        (BitString.binaryValue (BitString.binaryWord (binBits n) t)) = [] := by
      rw [BitString.binaryValue_binaryWord, List.eq_nil_iff_forall_not_mem]
      rintro ball hball
      simp only [ballsInBin, List.mem_filter, decide_eq_true_eq] at hball
      exact ht.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨ball, hball.1, hball.2⟩))
    simp only [hvalid, ↓reduceIte, smallDomainProg, hxor_ne, punctureInBin, hempty,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, Option.map_none, Option.isNone_none,
      PMF.pure_apply, mul_one, PMF.uniformOfFintype_apply, Fintype.card_fin]
  calc (((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n : ℝ≥0∞)
      = (2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) * (((2 ^ binBits n : ℕ) : ℝ≥0∞)⁻¹) := by
          simp only [ENNReal.coe_natCast, div_eq_mul_inv]; norm_cast
    _ ≤ (good.card : ℝ≥0∞) * (((2 ^ binBits n : ℕ) : ℝ≥0∞)⁻¹) := by gcongr
    _ = ∑ t ∈ good, PMF.uniformOfFintype (Fin (2 ^ binBits n)) t * _ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun t ht => (hterm t ht).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by simp

/-- Exact pigeonhole lower bound for `smallDomainEmptyBinAdv`: at any `n`, the real privacy game
outputs `true` with probability at least `((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) /
2 ^ binBits n`, refuting every simulator `sim` when `ballBits n + 2 ≤ binBits n` and
`2 ≤ binBits n`. -/
theorem advantage_smallDomainEmptyBinAdv_ge
    (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)
    (sim : ℕ → ProbComp SmallDomainProgKey) (n : ℕ) :
    ((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) / 2 ^ binBits n ≤
      Game.advantage
        (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivRealGame
          (xorFamily (smallDomainPRF generator binBits ballBits).outLen)
          (smallDomainEmptyBinAdv binBits) n))
        (ProbComp.eval ((smallDomainPRF generator binBits ballBits).progPrivIdealGame sim
          (smallDomainEmptyBinAdv binBits) n)) := by
  rw [eval_progPrivIdealGame_smallDomainEmptyBinAdv, Game.advantage_pure_false,
    ← NNReal.coe_le_coe, Game.coe_succProbability]
  simp only [ProgrammablePRF.progPrivRealGame, smallDomainEmptyBinAdv, xorFamily,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  have hinner (a : List Bool) :
      ProbComp.eval (if (smallDomainPRF generator binBits ballBits).valid n a = true then do
        let msk ← (smallDomainPRF generator binBits ballBits).gen n
        let v ← pure (BitString.listXor ((smallDomainPRF generator binBits ballBits).outLen n)
          [(smallDomainPRF generator binBits ballBits).eval n msk a, [true]])
        let sk ← (smallDomainPRF generator binBits ballBits).prog n msk a v
        pure sk.isNone
      else pure false) =
      (ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen n)).bind fun msk =>
        if (a.length == binBits n && a != List.replicate (binBits n) true) = true then
          (ProbComp.eval (smallDomainProg generator binBits ballBits n msk a
            (BitString.listXor 1 [smallDomainEval generator binBits ballBits n msk a,
              [true]]))).bind fun sk => PMF.pure sk.isNone
        else PMF.pure false := by
    by_cases hv : (a.length == binBits n && a != List.replicate (binBits n) true) = true
    · simp only [smallDomainPRF, hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
    · simp only [smallDomainPRF, hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.bind_const]
  rw [(congrArg (BitString.uniformList (binBits n)).bind (funext hinner)).trans
    (PMF.bind_comm _ _ _)]
  refine (ENNReal.toNNReal_le_toNNReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _)).2 ?_
  rw [PMF.bind_apply, ENNReal.coe_div (by positivity)]
  calc (((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) : ℝ≥0∞) /
        ((2 ^ binBits n : ℝ≥0) : ℝ≥0∞)
      = ∑' msk : SmallDomainKey,
          ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen n) msk *
            ((((2 ^ binBits n - 1 - 2 ^ ballBits n : ℕ) : ℝ≥0) : ℝ≥0∞) /
              ((2 ^ binBits n : ℝ≥0) : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun msk => mul_le_mul_of_nonneg_left
          (by simpa [ENNReal.coe_natCast] using emptyBin_inner_ge generator binBits ballBits n msk)
          zero_le


private theorem half_le_emptyBin_ratio {binBits ballBits : ℕ}
    (hb2 : 2 ≤ binBits) (hle : ballBits + 2 ≤ binBits) :
    (2⁻¹ : ℝ≥0) ≤ ((2 ^ binBits - 1 - 2 ^ ballBits : ℕ) : ℝ≥0) / 2 ^ binBits := by
  have h4 : 4 ≤ 2 ^ binBits :=
    le_trans (by decide) (Nat.pow_le_pow_right two_pos hb2)
  have hmul : 4 * 2 ^ ballBits ≤ 2 ^ binBits := by
    calc 4 * 2 ^ ballBits = 2 ^ (ballBits + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ binBits := Nat.pow_le_pow_right two_pos hle
  have hcount : 2 ^ binBits ≤ 2 * (2 ^ binBits - 1 - 2 ^ ballBits) := by omega
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by simpa [mul_comm] using hcount :
    1 * 2 ^ binBits ≤ (2 ^ binBits - 1 - 2 ^ ballBits) * 2)

/-- Concrete `WithinTwoStageControl` privacy refutation for `smallDomainPRF`: at any parameter `n`
with `2 ≤ binBits n` and `ballBits n + 2 ≤ binBits n`, no concrete bound `< 2⁻¹` can hold for any
simulator `sim`. -/
theorem not_smallDomainPRF_xorProgPrivateWithWithin_of_tooFewBalls
    (generator : List Bool → List Bool) {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (sim : ℕ → ProbComp SmallDomainProgKey) {n : ℕ}
    (hb2 : 2 ≤ binBits n) (hle : ballBits n + 2 ≤ binBits n)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0} (hε : ∀ B, ε n B < 2⁻¹) :
    ¬ (smallDomainPRF generator binBits ballBits).FunctionalProgPrivateWithWithin
        (xorFamily (smallDomainPRF generator binBits ballBits).outLen) sim
        (WithinTwoStageControl encUnit (encProd encBits encBits)
          (encOption encSmallDomainProgKey) encBool encUnit) ε := by
  intro hind
  obtain ⟨B, _, _, hwB⟩ := (isPPT_smallDomainEmptyBinAdv hbinBits).exists_withinControl
  have hadv := (half_le_emptyBin_ratio hb2 hle).trans
    (advantage_smallDomainEmptyBinAdv_ge generator binBits ballBits sim n)
  exact not_le_of_gt (hε B) (hadv.trans (hind n B (smallDomainEmptyBinAdv binBits) (hwB n)))

/-- **Necessity of `m > n / 4` (`ballBits n + 2 > binBits n`) for asymptotic `smallDomainPRF`
privacy:** whenever `ballBits n + 2 ≤ binBits n`, `2 ≤ binBits n`, and `δ n + c ≤ 2⁻¹` hold
infinitely often for some positive margin `c > 0`, `smallDomainPRF` cannot satisfy
`XorFunctionalProgPrivate` with error `δ`. -/
theorem not_smallDomainPRF_xorProgPrivate_of_tooFewBalls
    (generator : List Bool → List Bool) {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    {δ : ℕ → ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hreg : ∃ᶠ n in Filter.atTop,
      2 ≤ binBits n ∧ ballBits n + 2 ≤ binBits n ∧ δ n + c ≤ 2⁻¹) :
    ¬ (smallDomainPRF generator binBits ballBits).XorFunctionalProgPrivate
        encSmallDomainProgKey δ := by
  rintro ⟨sim, _, hpriv⟩
  obtain ⟨ν, hν, hle⟩ := hpriv encUnit (smallDomainEmptyBinAdv binBits)
    (isPPT_smallDomainEmptyBinAdv hbinBits)
  have hfreq : ∃ᶠ n in Filter.atTop, c ≤ ν n := by
    refine hreg.mono fun n ⟨hb2, hle_bits, hδ⟩ => ?_
    have hadv := (half_le_emptyBin_ratio hb2 hle_bits).trans
      (advantage_smallDomainEmptyBinAdv_ge generator binBits ballBits sim n)
    have hbound := hadv.trans (hle n)
    have hsum : δ n + c ≤ δ n + ν n := hδ.trans hbound
    exact le_of_add_le_add_left hsum
  obtain ⟨m, hm⟩ := (negligible_iff ν).mp hν 0 c hc
  obtain ⟨n, hcn, hnm⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop m)).exists
  have hlt := hm n hnm
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge hcn hlt

end GGM

end Cslib.Crypto
