/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS
public import CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Zero-Knowledge Spartan Core and Adaptive Multi-Theorem Programmable-ROM Zero Knowledge

This module composes the zero-knowledge blinded outer and inner Spartan sumchecks of
`CslibFrontier.Crypto.Protocols.Spartan.ZKBlinding` with a hiding multilinear witness commitment
(`CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS`) and connects the resulting commit-first
ZK-blinded Spartan core directly to the programmable-ROM adaptive multi-theorem zero-knowledge
machinery of `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK` (motivated by Setty
([Setty2020], CRYPTO 2020); original formalization, no locally audited PDF theorem/section locators
are claimed — see `https://github.com/cslib-community/cslib-frontier/issues/13571`).

1. **Full ZK-blinded Spartan core (`spartanZKCore`)**:
   * `spartanZKCommitStage`, `spartanZKFoldStage`, `spartanZKCore`, `spartanZKCoreSim`: composes a
     hiding witness commitment (`PCS_w`), outer `τ`, degree-3 `spartanOuterZKSumcheck`, inner fold
     weights `r` emitting the claimed inner-fold sum `vClaim`, and degree-2
     `spartanInnerZKSumcheck` on `spartanInnerRelIn`.
   * `spartanZKCore_complete`, `spartanZKCore_perfectHVZK`, `spartanZKCore_hvzk_of_statHiding`:
     exact `0`-error completeness and exact/statistical HVZK (additive error `δ_w + δ_out + δ_in`).
2. **Adaptive multi-theorem programmable-ROM zero knowledge (`spartanZKCoreSigma`)**:
   * `pedersenMultilinearCommit_unpredictable`: proves `1 / |F|` commitment unpredictability for
     `pedersenMultilinearCommit` whenever scalar multiplication by `key.blind` is injective.
   * `ZKSumcheckResp`, `sumcheckRoundTarget`, `verifyZKSumcheckResp`, `SpartanZKCoreChal`,
     `SpartanZKCoreResp`, `spartanZKCoreSigma`, `spartanZKCoreSigmaSim`: packages the commit-first
     ZK-blinded Spartan core as a canonical `SigmaProtocol` and proves `Complete` and `SpecialHVZK`
     directly from `maskToTranscriptEquiv`.
   * `spartanZKCoreSigma_fiatShamirNIZK_complete`, `spartanZKCoreSigma_fiatShamirNIZK_zk_bound`,
     `spartanZKCoreSigma_pedersen_zk_bound`: directly invokes
     `SigmaProtocol.fiatShamirNIZK_complete` and
     `SigmaProtocol.advantage_fiatShamirNIZKRealGame_simGame_le`, yielding adaptive multi-theorem
     programmable-ROM distinguishing advantage at most `Qp * (Qp + Qro) * δ` (and
     `Qp * (Qp + Qro) * (1 / |F|)` for `pedersenMultilinearPCS` + `pedersenMaskPCS`).

## Scope and model boundary

* `spartanZKCore` and `spartanZKCoreSigma` establish completeness, plain-model HVZK, and adaptive
  multi-theorem programmable-ROM zero knowledge (`spartanZKCoreSigma_fiatShamirNIZK_zk_bound`,
  `spartanZKCoreSigma_pedersen_zk_bound`) for the commit-first ZK-blinded Spartan core (witness
  commitment plus degree-3 outer and degree-2 inner blinded sumcheck transcripts, verifying all
  round-degree and sum-consistency equations via `verifyZKSumcheckResp`).
* This module does **not** prove soundness for `spartanZKCoreSigma` itself: `verifyZKSumcheckResp`
  checks the blinded sumcheck transcripts without final PCS/Spark evaluation openings, and over any
  field `F` exact `PolyCommitScheme.PerfectHiding` (or `StatHiding` with `δ < 1`) is mutually
  exclusive with perfect `PolyCommitScheme.CommitmentBinding` /
  `PolyCommitScheme.MultilinearExtractable`.
* Two-channel BCS ROM straight-line knowledge soundness and language soundness for PCS-compiled
  Spartan+Spark live in `CslibFrontier.Crypto.Protocols.Spartan.NIZK`; combining computational
  hiding with computational extractability/binding and succinct hiding PCS evaluation openings into
  one simultaneously sound and zero-knowledge NIZK, full multi-round BCS salt-based zero knowledge
  (`#6042`), and asymptotic PPT runtime certificates (`#5293`) remain follow-up work on `#13571`.

## Main definitions

* `Cslib.Crypto.Protocols.Spartan.spartanZKCommitSpec`, `.spartanZKCommitStage`,
  `.spartanZKFoldSpec`, `.spartanZKFoldStage`, `.spartanZKCoreSpec`, `.spartanZKCore`,
  `.spartanZKCoreSim`.
* `Cslib.Crypto.Protocols.Spartan.ZKSumcheckResp`, `.sumcheckRoundTarget`,
  `.verifyZKSumcheckResp`, `.SpartanZKCoreChal`, `.SpartanZKCoreResp`, `.spartanZKCoreSigma`,
  `.spartanZKCoreSigmaSim`.

## Main results

* `Cslib.Crypto.Protocols.Spartan.spartanZKCore_complete`, `.spartanZKCore_perfectHVZK`,
  `.spartanZKCore_hvzk_of_statHiding`.
* `Cslib.Crypto.Protocols.Spartan.pedersenMultilinearCommit_unpredictable`,
  `.spartanZKCoreSigma_complete`, `.spartanZKCoreSigma_specialHVZK`,
  `.spartanZKCoreSigma_unpredictableCommitments`,
  `.spartanZKCoreSigma_fiatShamirNIZK_complete`,
  `.spartanZKCoreSigma_fiatShamirNIZK_zk_bound`,
  `.spartanZKCoreSigma_pedersen_zk_bound`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
* A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems* ([FiatShamir1986]).
* D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6
  ([BonehShoup2023], Sections 19.4 and 20.3.3–20.3.5).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Sequential HVZK Composition and Full ZK-Blinded Spartan Core -/

section SpartanZKCore

private def simAppendConst {s₁ s₂ : Spec} {S₁ : Type}
    (Sim₁ : S₁ → ProbComp (Transcript s₁)) (sim₂ : ProbComp (Transcript s₂)) (x : S₁) :
    ProbComp (Transcript (s₁ ++ s₂)) := do
  let τ₁ ← Sim₁ x
  let τ₂ ← sim₂
  return Transcript.append s₁ s₂ τ₁ τ₂

private lemma honestTranscript_append_eq {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    (R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂)
    (R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₃ W₃)
    (x : S₁) (w : W₁) :
    (R₁.append R₂).honestTranscript x w =
      (plainLaw (R₁.prover x w >>= runStrategy s₁ R₁.verifier.samplers)).bind fun res =>
        (R₂.honestTranscript res.2.1 res.2.2).map (Transcript.append s₁ s₂ res.1) := by
  rw [Reduction.honestTranscript_eq_plainLaw, Reduction.plainLaw_run_append, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨τ₁, y, w'⟩ => ?_)
  rw [PMF.map_comp, Reduction.honestTranscript_eq_plainLaw, PMF.map_comp]
  rfl

private lemma relOut_of_mem_support_complete_zero {s : Spec} {S₁ W₁ S₂ W₂ : Type}
    {R : Reduction OracleSpec.empty OracleSpec.empty s S₁ W₁ S₂ W₂}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    (hComp : R.Complete World.plain rel₁ rel₂ 0) {x : S₁} {w : W₁} (hxw : rel₁ x w)
    {res : Transcript s × S₂ × W₂}
    (hmem : res ∈ (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)).support) :
    rel₂ res.2.1 res.2.2 := by
  have h0 := hComp x w hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    nonpos_iff_eq_zero] at h0
  by_contra hnot
  have hzero : (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)) res = 0 :=
    nonpos_iff_eq_zero.mp <| h0 ▸ (PMF.toOuterMeasure_apply_singleton _ res ▸
      MeasureTheory.measure_mono fun y hy => by subst hy; exact fun h => hnot h.2)
  exact (PMF.mem_support_iff _ _).mp hmem hzero

private lemma bind_honest_append_constSim {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ : Type}
    (R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂)
    (sim₂ : ProbComp (Transcript s₂)) (x : S₁) (w : W₁) :
    ((plainLaw (R₁.prover x w >>= runStrategy s₁ R₁.verifier.samplers)).bind fun res =>
        (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ res.1)) =
      (R₁.honestTranscript x w).bind fun τ₁ =>
        (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ τ₁) := by
  rw [Reduction.honestTranscript_eq_plainLaw, PMF.bind_map]
  rfl

private lemma eval_simAppendConst {s₁ s₂ : Spec} {S₁ : Type}
    (Sim₁ : S₁ → ProbComp (Transcript s₁)) (sim₂ : ProbComp (Transcript s₂)) (x : S₁) :
    ProbComp.eval (simAppendConst Sim₁ sim₂ x) =
      (ProbComp.eval (Sim₁ x)).bind fun τ₁ =>
        (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ τ₁) := by
  simp only [simAppendConst, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  rfl

private theorem hvzk_append_constSim {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₃ W₃}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → ProbComp (Transcript s₁)} {sim₂ : ProbComp (Transcript s₂)} {ε₁ ε₂ : ℝ≥0∞}
    (hComp₁ : R₁.Complete World.plain rel₁ rel₂ 0)
    (hZK₁ : R₁.HVZK rel₁ Sim₁ ε₁)
    (hZK₂ : R₂.HVZK rel₂ (fun _ => sim₂) ε₂) :
    (R₁.append R₂).HVZK rel₁ (simAppendConst Sim₁ sim₂) (ε₁ + ε₂) := by
  intro x w hxw
  change CloseTo ((R₁.append R₂).honestTranscript x w)
    (ProbComp.eval (simAppendConst Sim₁ sim₂ x)) (ε₁ + ε₂)
  rw [honestTranscript_append_eq, eval_simAppendConst, add_comm]
  have hmid :
      CloseTo
        ((plainLaw (R₁.prover x w >>= runStrategy s₁ R₁.verifier.samplers)).bind fun res =>
          (R₂.honestTranscript res.2.1 res.2.2).map (Transcript.append s₁ s₂ res.1))
        ((R₁.honestTranscript x w).bind fun τ₁ =>
          (ProbComp.eval sim₂).map (Transcript.append s₁ s₂ τ₁))
        ε₂ := by
    rw [← bind_honest_append_constSim]
    refine CloseTo.bind_right _ fun res hmem =>
      (hZK₂ res.2.1 res.2.2 (relOut_of_mem_support_complete_zero hComp₁ hxw hmem)).map _
  exact hmid.trans ((hZK₁ x w hxw).bind_left _)

private theorem perfectHVZK_append_constSim {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₂ W₂}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₃ W₃}
    {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → ProbComp (Transcript s₁)} {sim₂ : ProbComp (Transcript s₂)}
    (hComp₁ : R₁.Complete World.plain rel₁ rel₂ 0)
    (hZK₁ : R₁.PerfectHVZK rel₁ Sim₁)
    (hZK₂ : R₂.PerfectHVZK rel₂ (fun _ => sim₂)) :
    (R₁.append R₂).PerfectHVZK rel₁ (simAppendConst Sim₁ sim₂) := by
  intro x w hxw
  rw [honestTranscript_append_eq, eval_simAppendConst, ← hZK₁ x w hxw,
    ← bind_honest_append_constSim]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun res hmem => by
    rw [hZK₂ res.2.1 res.2.2 (relOut_of_mem_support_complete_zero hComp₁ hxw hmem)]

variable {F RandW CommitW ProofW RandO CommitO ProofO RandI CommitI ProofI : Type}
  [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Round specification for Stage 0 of `spartanZKCore`: witness commitment `CommitW` followed by
the outer zero-check challenge `τ : Fin (s + 1) → F`. -/
abbrev spartanZKCommitSpec (F CommitW : Type) (s : ℕ) : Spec :=
  [.prover CommitW (OracleInterface.full CommitW), .verifier (Fin (s + 1) → F)]

/-- Stage 0 of `spartanZKCore`: prover commits to `multilinearExtension w` using `PCS_w` and
`randW`; verifier samples `τ ← F^(s+1)` and emits `(x, τ)`. -/
noncomputable def spartanZKCommitStage
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanZKCommitSpec F CommitW s)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F)
      (SparseAffineInstance F s k × (Fin (s + 1) → F)) ((Fin s → Bool) → F) where
  prover x w :=
    pure (show ProbOracleComp OracleSpec.empty
        (CommitW × ((Fin (s + 1) → F) → ProbOracleComp OracleSpec.empty _)) from do
      let rw ← ProbOracleComp.sample randW
      return (PCS_w.commit (multilinearExtension w) rw, fun τ => pure ((x, τ), w)))
  verifier :=
    { samplers := (ProbComp.uniform (Fin (s + 1) → F), ())
      decide := fun x c => pure (some (x, c.1)) }

private noncomputable def spartanZKCommitSim
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) : ProbComp (Transcript (spartanZKCommitSpec F CommitW s)) := do
  let rw ← randW
  let τ ← ProbComp.uniform (Fin (s + 1) → F)
  return (PCS_w.commit 0 rw, (τ, ()))

omit [DecidableEq F] in
private theorem spartanZKCommitStage_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) :
    (spartanZKCommitStage (k := k) PCS_w randW).Complete World.plain
      SparseAffineInstance.Sat (fun p w => p.1.Sat w) 0 := by
  intro x w hsat
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [spartanZKCommitStage, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rw =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun τ => ?_
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, hsat⟩

omit [DecidableEq F] in
private lemma spartanZKCommitStage_honestTranscript
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F) :
    (spartanZKCommitStage PCS_w randW).honestTranscript x w =
      ((ProbComp.eval randW).map (PCS_w.commit (multilinearExtension w))).bind fun comm =>
        (PMF.uniformOfFintype (Fin (s + 1) → F)).map fun τ => (comm, (τ, ())) := by
  rw [Reduction.honestTranscript_eq_plainLaw]
  simp only [spartanZKCommitStage, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

omit [DecidableEq F] in
private lemma spartanZKCommitSim_eval
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW) :
    ProbComp.eval (spartanZKCommitSim (F := F) (s := s) PCS_w randW) =
      ((ProbComp.eval randW).map (PCS_w.commit 0)).bind fun comm =>
        (PMF.uniformOfFintype (Fin (s + 1) → F)).map fun τ => (comm, (τ, ())) := by
  simp only [spartanZKCommitSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Round specification for Stage 2 of `spartanZKCore`: inner linear-fold weights `r : Fin 3 → F`.
-/
abbrev spartanZKFoldSpec (F : Type) : Spec :=
  [.verifier (Fin 3 → F)]

/-- Stage 2 of `spartanZKCore`: verifier samples `r ← F^3` and passes `(x, rx, r)` together with
the witness pair `(w, vClaim)` (where `vClaim` is the exact inner-fold sum) to the inner
ZK-blinded sumcheck. -/
noncomputable def spartanZKFoldStage (F CommitO : Type) [Field F] [Fintype F] (s k : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanZKFoldSpec F)
      (ZKSumcheckEnd F CommitO (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1))
      ((Fin s → Bool) → F)
      (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F))
      (((Fin s → Bool) → F) × F) where
  prover st w :=
    let ⟨hdr, claim⟩ := st
    pure (fun r =>
      pure ((hdr.stmt.1, claim.challenges, r),
        (w, Sumcheck.partialSum (affineInnerPoly hdr.stmt.1 w claim.challenges r) Fin.elim0)))
  verifier :=
    { samplers := (ProbComp.uniform (Fin 3 → F), ())
      decide := fun st c =>
        let ⟨hdr, claim⟩ := st
        pure (some (hdr.stmt.1, claim.challenges, c.1)) }

private noncomputable def spartanZKFoldSim (F : Type) [Fintype F] [Nonempty F] :
    ProbComp (Transcript (spartanZKFoldSpec F)) := do
  let r ← ProbComp.uniform (Fin 3 → F)
  return (r, ())

private theorem spartanZKFoldStage_complete (F CommitO : Type) [Field F] [Fintype F] (s k : ℕ)
    (relIn : ZKSumcheckEnd F CommitO (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1) →
      ((Fin s → Bool) → F) → Prop) :
    (spartanZKFoldStage F CommitO s k).Complete World.plain relIn spartanInnerRelIn 0 := by
  rintro ⟨hdr, claim⟩ w _
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [spartanZKFoldStage, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun r => ?_
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨rfl, rfl⟩

private theorem spartanZKFoldStage_perfectHVZK (F CommitO : Type) [Field F] [Fintype F] (s k : ℕ)
    (relIn : ZKSumcheckEnd F CommitO (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1) →
      ((Fin s → Bool) → F) → Prop) :
    (spartanZKFoldStage F CommitO s k).PerfectHVZK relIn (fun _ => spartanZKFoldSim F) := by
  rintro ⟨hdr, claim⟩ w _
  rw [Reduction.honestTranscript_eq_plainLaw]
  simp only [spartanZKFoldStage, spartanZKFoldSim, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply]

/-- Complete round specification of the full ZK-blinded Spartan core (`CommitW`, `τ`, degree-3
outer ZK sumcheck, fold `r`, degree-2 inner ZK sumcheck). -/
abbrev spartanZKCoreSpec (F CommitW CommitO CommitI : Type) [Semiring F] (s : ℕ) : Spec :=
  (spartanZKCommitSpec F CommitW s ++ zkSumcheckSpec F CommitO (s + 1)) ++
    (spartanZKFoldSpec F ++ zkSumcheckSpec F CommitI (s + 1))

/-- **Full ZK-blinded Spartan core interactive reduction**: composes the hiding witness commitment
stage, the degree-3 outer ZK-blinded sumcheck (`spartanOuterZKSumcheck`), inner linear fold
sampling, and the degree-2 inner ZK-blinded sumcheck (`spartanInnerZKSumcheck`). -/
noncomputable def spartanZKCore
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanZKCoreSpec F CommitW CommitO CommitI s)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F)
      (ZKSumcheckEnd F CommitI
        (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) (s + 1))
      (((Fin s → Bool) → F) × F) :=
  ((spartanZKCommitStage PCS_w randW).append (spartanOuterZKSumcheck ComOut randO)).append
    ((spartanZKFoldStage F CommitO s k).append (spartanInnerZKSumcheck ComIn randI))

/-- Witness-free HVZK simulator for `spartanZKCore`. -/
noncomputable def spartanZKCoreSim
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (x : SparseAffineInstance F s k) :
    ProbComp (Transcript (spartanZKCoreSpec F CommitW CommitO CommitI s)) :=
  simAppendConst
    (simAppendConst
      (fun _ : SparseAffineInstance F s k => spartanZKCommitSim (F := F) (s := s) PCS_w randW)
      (zkSumcheckSim ComOut randO 3 (fun _ : Unit => (0 : F)) ()))
    (simAppendConst
      (fun _ : Unit => spartanZKFoldSim F)
      (zkSumcheckSim ComIn randI 2 (fun _ : Unit => (0 : F)) ()) ())
    x

/-- **Perfect completeness (`0` error) of `spartanZKCore`** on satisfying sparse affine R1CS
witnesses whenever `2 ≠ 0` and all masking polynomials are valid for `ComOut` and `ComIn`. -/
theorem spartanZKCore_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (h2 : (2 : F) ≠ 0)
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCore (k := k) PCS_w randW ComOut randO ComIn randI).Complete World.plain
      SparseAffineInstance.Sat
      (zkSumcheckRelOut ComIn 2
        (fun (x, rx, r) (w, vClaim) => affineInnerShiftedPoly x w rx r vClaim)) 0 := by
  have h0 := spartanZKCommitStage_complete (k := k) PCS_w randW
  have h1 := spartanOuterZKSumcheck_complete (k := k) ComOut randO hMaskOut
  have h2s := spartanZKFoldStage_complete F CommitO s k
    (zkSumcheckRelOut ComOut 3 (fun p w => affineOuterPoly p.1 w p.2))
  have h3 := spartanInnerZKSumcheck_complete (k := k) ComIn randI h2 hMaskIn
  unfold spartanZKCore
  simpa only [add_zero] using (h0.append h1).append (h2s.append h3)

omit [Fintype F] [DecidableEq F] in
private lemma validPoly_zero_of_mle
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w)) :
    PCS_w.ValidPoly 0 := by
  have h0mle : (0 : MvPolynomial (Fin s) F) = multilinearExtension (fun _ => (0 : F)) := by
    simp [multilinearExtension]
  rw [h0mle]
  exact hWValid (fun _ => 0)

private lemma spartanZKCommitOuter_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a)) :
    ((spartanZKCommitStage (k := k) PCS_w randW).append
        (spartanOuterZKSumcheck ComOut randO)).Complete World.plain SparseAffineInstance.Sat
      (zkSumcheckRelOut ComOut 3 (fun p w => affineOuterPoly p.1 w p.2)) 0 := by
  simpa only [add_zero] using
    (spartanZKCommitStage_complete (k := k) PCS_w randW).append
      (spartanOuterZKSumcheck_complete ComOut randO hMaskOut)

/-- **Exact `0`-error `PerfectHVZK` of `spartanZKCore`**: over any finite field with `2 ≠ 0`, when
`PCS_w`, `ComOut`, and `ComIn` are `PerfectHiding`, the full honest transcript of `spartanZKCore`
matches `spartanZKCoreSim` identically. -/
theorem spartanZKCore_perfectHVZK
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (h2 : (2 : F) ≠ 0)
    (hHideW : PCS_w.PerfectHiding randW)
    (hHideOut : ComOut.PerfectHiding randO)
    (hHideIn : ComIn.PerfectHiding randI)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w))
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCore (k := k) PCS_w randW ComOut randO ComIn randI).PerfectHVZK
      SparseAffineInstance.Sat
      (spartanZKCoreSim PCS_w randW ComOut randO ComIn randI) := by
  have hZK0 : (spartanZKCommitStage (k := k) PCS_w randW).PerfectHVZK SparseAffineInstance.Sat
      (fun _ => spartanZKCommitSim PCS_w randW) := fun x w _ => by
    rw [spartanZKCommitStage_honestTranscript, spartanZKCommitSim_eval,
      hHideW (multilinearExtension w) 0 (hWValid w) (validPoly_zero_of_mle PCS_w hWValid)]
  have hZKOut : (spartanOuterZKSumcheck (k := k) ComOut randO).PerfectHVZK
      (fun p w => p.1.Sat w) (fun _ => zkSumcheckSim ComOut randO 3 (fun _ : Unit => (0 : F)) ()) :=
    fun p w hsat =>
      (spartanOuterZKSumcheck_perfectHVZK (k := k) ComOut randO h2 hHideOut hMaskOut p w hsat).trans
        (congrArg ProbComp.eval (zkSumcheckSim_congr ComOut randO 3 _ _ rfl))
  have hZKIn : (spartanInnerZKSumcheck (k := k) ComIn randI).PerfectHVZK
      spartanInnerRelIn (fun _ => zkSumcheckSim ComIn randI 2 (fun _ : Unit => (0 : F)) ()) :=
    fun p w hrel =>
      (spartanInnerZKSumcheck_perfectHVZK (k := k) ComIn randI h2 hHideIn hMaskIn p w hrel).trans
        (congrArg ProbComp.eval (zkSumcheckSim_congr ComIn randI 2 _ _ rfl))
  exact perfectHVZK_append_constSim
    (spartanZKCommitOuter_complete PCS_w randW ComOut randO hMaskOut)
    (perfectHVZK_append_constSim (spartanZKCommitStage_complete PCS_w randW) hZK0 hZKOut)
    (perfectHVZK_append_constSim (spartanZKFoldStage_complete F CommitO s k _)
      (spartanZKFoldStage_perfectHVZK F CommitO s k _) hZKIn)

/-- **Statistical `(δ_w + δ_out + δ_in)`-HVZK of `spartanZKCore`**: under statistical hiding on
`PCS_w`, `ComOut`, and `ComIn`, the honest transcript of `spartanZKCore` is within statistical
distance `δ_w + δ_out + δ_in` of `spartanZKCoreSim`. -/
theorem spartanZKCore_hvzk_of_statHiding
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    {δ_w δ_out δ_in : ℝ≥0∞} (h2 : (2 : F) ≠ 0)
    (hHideW : PCS_w.StatHiding randW δ_w)
    (hHideOut : ComOut.StatHiding randO δ_out)
    (hHideIn : ComIn.StatHiding randI δ_in)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w))
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCore (k := k) PCS_w randW ComOut randO ComIn randI).HVZK
      SparseAffineInstance.Sat
      (spartanZKCoreSim PCS_w randW ComOut randO ComIn randI) (δ_w + δ_out + δ_in) := by
  have hZK0 : (spartanZKCommitStage (k := k) PCS_w randW).HVZK SparseAffineInstance.Sat
      (fun _ => spartanZKCommitSim PCS_w randW) δ_w := fun x w _ => by
    change CloseTo ((spartanZKCommitStage PCS_w randW).honestTranscript x w)
      (ProbComp.eval (spartanZKCommitSim PCS_w randW)) δ_w
    rw [spartanZKCommitStage_honestTranscript, spartanZKCommitSim_eval]
    exact (hHideW (multilinearExtension w) 0 (hWValid w)
      (validPoly_zero_of_mle PCS_w hWValid)).bind_left _
  have hZKOut : (spartanOuterZKSumcheck (k := k) ComOut randO).HVZK
      (fun p w => p.1.Sat w)
      (fun _ => zkSumcheckSim ComOut randO 3 (fun _ : Unit => (0 : F)) ()) δ_out := by
    intro p w hsat
    rw [← zkSumcheckSim_congr ComOut randO 3 (fun _ => (0 : F)) (fun _ : Unit => (0 : F))
      (x₁ := p) (x₂ := ()) rfl]
    exact spartanOuterZKSumcheck_hvzk_of_statHiding (k := k) ComOut randO h2 hHideOut hMaskOut p w
      hsat
  have hZKIn : (spartanInnerZKSumcheck (k := k) ComIn randI).HVZK
      spartanInnerRelIn
      (fun _ => zkSumcheckSim ComIn randI 2 (fun _ : Unit => (0 : F)) ()) δ_in := by
    intro p w hrel
    rw [← zkSumcheckSim_congr ComIn randI 2 (fun _ => (0 : F)) (fun _ : Unit => (0 : F))
      (x₁ := p) (x₂ := ()) rfl]
    exact spartanInnerZKSumcheck_hvzk_of_statHiding (k := k) ComIn randI h2 hHideIn hMaskIn p w hrel
  have hAll := hvzk_append_constSim
    (spartanZKCommitOuter_complete PCS_w randW ComOut randO hMaskOut)
    (hvzk_append_constSim (spartanZKCommitStage_complete PCS_w randW) hZK0 hZKOut)
    (hvzk_append_constSim (spartanZKFoldStage_complete F CommitO s k _)
      (spartanZKFoldStage_perfectHVZK F CommitO s k _).hvzk hZKIn)
  rw [zero_add] at hAll
  exact hAll

end SpartanZKCore

/-! ### Section 2: Programmable-ROM Adaptive Multi-Theorem Zero Knowledge -/

section ProgrammableROMZK

section PedersenUnpredictability

variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {s : ℕ}

/-- **Min-entropy / `1 / |F|` unpredictability of `pedersenMultilinearCommit`**: whenever scalar
multiplication `r ↦ r • key.blind` is injective (e.g. `key.blind ≠ 0`), every commitment value
occurs with probability at most `1 / |F|` under uniform blinding randomness `r ← F`. -/
theorem pedersenMultilinearCommit_unpredictable (key : PedersenMultilinearKey F G s)
    (hInj : Function.Injective fun r : F => r • key.blind) (table : (Fin s → Bool) → F) (c : G) :
    ((ProbComp.eval (ProbComp.uniform F)).map (pedersenMultilinearCommit key table)) c ≤
      (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hfInj : Function.Injective (pedersenMultilinearCommit key table) := fun r₁ r₂ h => by
    simp only [pedersenMultilinearCommit, vectorPedersenCommit, add_right_inj] at h
    exact hInj h
  rw [ProbComp.eval_uniform, PMF.map_apply]
  have hsum :
      (∑' r : F, if c = pedersenMultilinearCommit key table r then
          (PMF.uniformOfFintype F) r else 0) ≤
        ((Fintype.card F : ℝ≥0∞)⁻¹) := by
    by_cases hmem : ∃ r₀ : F, pedersenMultilinearCommit key table r₀ = c
    · obtain ⟨r₀, hr₀⟩ := hmem
      rw [tsum_eq_single r₀]
      · simp [hr₀, PMF.uniformOfFintype_apply]
      · intro r hr
        have hne : c ≠ pedersenMultilinearCommit key table r := fun heq =>
          hr (hfInj (heq.symm.trans hr₀.symm))
        simp [hne]
    · simp only [not_exists] at hmem
      have hzero : ∀ r : F,
          (if c = pedersenMultilinearCommit key table r then
            (PMF.uniformOfFintype F) r else 0) = 0 := fun r => by
        simp [Ne.symm (hmem r)]
      simp_rw [hzero]
      simp
  refine hsum.trans_eq ?_
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_one,
    ENNReal.coe_natCast, one_div]

end PedersenUnpredictability

section SpartanZKCoreSigma

variable {F RandW CommitW ProofW RandO CommitO ProofO RandI CommitI ProofI : Type}
  [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Prover response for an `n`-round ZK-blinded sumcheck: claimed mask sum, mask commitment, and
univariate round polynomials. -/
structure ZKSumcheckResp (F Commit : Type) [Semiring F] (n : ℕ) where
  /-- Claimed Boolean-hypercube sum of the masking polynomial. -/
  maskSumVal : F
  /-- Commitment to the masking polynomial. -/
  maskCommit : Commit
  /-- Univariate round polynomial sent at each round `i : Fin n`. -/
  roundPolys : Fin n → Polynomial F

/-- Target sum entering round `i : Fin n` of a sumcheck with initial claim `initClaim`, round
polynomials `gs`, and verifier challenges `r`. -/
@[expose] def sumcheckRoundTarget {F : Type} [Semiring F] {n : ℕ}
    (initClaim : F) (gs : Fin n → Polynomial F) (r : Fin n → F) : Fin n → F
  | ⟨0, _⟩ => initClaim
  | ⟨m + 1, hm⟩ => (gs ⟨m, Nat.lt_of_succ_lt hm⟩).eval (r ⟨m, Nat.lt_of_succ_lt hm⟩)

/-- Deterministic verification predicate for an `n`-round degree-`d` ZK-blinded sumcheck response
with public zero-sum target (`claimVal = 0`) at challenges `r`. -/
@[expose] def verifyZKSumcheckResp {F Commit : Type} [Semiring F] [DecidableEq F] {n : ℕ}
    (d : ℕ) (r : Fin n → F) (resp : ZKSumcheckResp F Commit n) : Bool :=
  decide (∀ i : Fin n,
    (resp.roundPolys i).natDegree ≤ d ∧
      (resp.roundPolys i).eval 0 + (resp.roundPolys i).eval 1 =
        sumcheckRoundTarget resp.maskSumVal resp.roundPolys r i)

private noncomputable def simRoundPolysAux {F : Type} [Field F] {n d : ℕ}
    (e₀ : F) (hi : Fin n → Fin d → F) (r : Fin n → F) : (m : ℕ) → m < n → Polynomial F
  | 0, hm => polyOfSumAndHighCoeffs e₀ (hi ⟨0, hm⟩)
  | m + 1, hm =>
      let prev := simRoundPolysAux e₀ hi r m (Nat.lt_of_succ_lt hm)
      polyOfSumAndHighCoeffs (prev.eval (r ⟨m, Nat.lt_of_succ_lt hm⟩)) (hi ⟨m + 1, hm⟩)

private noncomputable def simRoundPolys {F : Type} [Field F] {n d : ℕ}
    (e₀ : F) (hi : Fin n → Fin d → F) (r : Fin n → F) : Fin n → Polynomial F :=
  fun i => simRoundPolysAux e₀ hi r i.val i.isLt

omit [Fintype F] [DecidableEq F] in
private lemma simRoundPolys_eq {n d : ℕ} (e₀ : F) (hi : Fin n → Fin d → F) (r : Fin n → F)
    (i : Fin n) :
    simRoundPolys e₀ hi r i =
      polyOfSumAndHighCoeffs (sumcheckRoundTarget e₀ (simRoundPolys e₀ hi r) r i) (hi i) := by
  rcases i with ⟨m, hm⟩
  cases m <;> rfl

omit [Fintype F] in
private lemma verifyZKSumcheckResp_simRoundPolys {Commit : Type} {n d : ℕ} (h2 : (2 : F) ≠ 0)
    (e₀ : F) (comm : Commit) (hi : Fin n → Fin d → F) (r : Fin n → F) :
    verifyZKSumcheckResp d r ⟨e₀, comm, simRoundPolys e₀ hi r⟩ = true := by
  rw [verifyZKSumcheckResp, decide_eq_true_iff]
  intro i
  dsimp only
  rw [simRoundPolys_eq]
  exact ⟨natDegree_polyOfSumAndHighCoeffs_le _ _,
    eval_zero_add_one_polyOfSumAndHighCoeffs h2 _ _⟩

private noncomputable def honestRoundPolys {n d : ℕ} (P : MvPolynomial (Fin n) F) (ρ : F)
    (a : MaskCoins F n d) (r : Fin n → F) (i : Fin n) : Polynomial F :=
  Sumcheck.roundPoly (C ρ * P + maskPoly a)
    (fun j : Fin i.val => r ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)

omit [Fintype F] [DecidableEq F] in
private lemma honestRoundPolys_eq_simRoundPolys {n d : ℕ} (h2 : (2 : F) ≠ 0)
    (P : MvPolynomial (Fin n) F) (hdeg : ∀ i, P.degreeOf i ≤ d)
    (hsum : Sumcheck.partialSum P Fin.elim0 = 0) (ρ : F) (a : MaskCoins F n d)
    (r : Fin n → F) :
    honestRoundPolys P ρ a r =
      simRoundPolys (maskSum a) (maskToTranscriptEquiv h2 P ρ r a).2 r := by
  let Q := C ρ * P + maskPoly a
  let simG := simRoundPolys (maskSum a) (maskToTranscriptEquiv h2 P ρ r a).2 r
  have hQdeg : ∀ i, Q.degreeOf i ≤ d := fun i =>
    (degreeOf_add_le i _ _).trans
      (max_le ((degreeOf_C_mul_le _ _ _).trans (hdeg i)) (degreeOf_maskPoly_le a i))
  have hround : ∀ (m : ℕ) (hm : m < n),
      Sumcheck.partialSum Q (fun j : Fin m => r ⟨j.val, Nat.lt_trans j.isLt hm⟩) =
        sumcheckRoundTarget (maskSum a) simG r ⟨m, hm⟩ →
      honestRoundPolys P ρ a r ⟨m, hm⟩ = simG ⟨m, hm⟩ := fun m hm hps => by
    dsimp only [simG]
    rw [simRoundPolys_eq]
    have hnd := Sumcheck.natDegree_roundPoly_le d Q hQdeg hm
      (fun j : Fin m => r ⟨j.val, Nat.lt_trans j.isLt hm⟩)
    have hev := Sumcheck.roundPoly_eval_zero_add_one Q hm
      (fun j : Fin m => r ⟨j.val, Nat.lt_trans j.isLt hm⟩)
    rw [hps] at hev
    rw [honestRoundPolys, eq_polyOfSumAndHighCoeffs h2 hnd hev]
    congr 1
    exact funext fun j => coeff_roundPoly_blinded_succ hm P ρ a _ j
  have haux : ∀ (m : ℕ) (hm : m < n), honestRoundPolys P ρ a r ⟨m, hm⟩ = simG ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine hround 0 hm ?_
      rw [Subsingleton.elim (fun j : Fin 0 => r ⟨j.val, Nat.lt_trans j.isLt hm⟩) Fin.elim0,
        Sumcheck.partialSum_zero_eq_sum]
      simp only [Q, sumcheckRoundTarget, map_add, map_mul, eval_C, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Sumcheck.partialSum_zero_eq_sum, hsum, mul_zero, zero_add,
        partialSum_maskPoly_zero]
    | succ m ih =>
      intro hm
      refine hround (m + 1) hm ?_
      have hsnoc : (fun j : Fin (m + 1) => r ⟨j.val, Nat.lt_trans j.isLt hm⟩) =
          Fin.snoc (fun j : Fin m => r ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_of_succ_lt hm)⟩)
            (r ⟨m, Nat.lt_of_succ_lt hm⟩) :=
        funext fun j => Fin.lastCases (by simp) (fun i => by simp) j
      rw [sumcheckRoundTarget, ← ih (Nat.lt_of_succ_lt hm), hsnoc]
      exact (Sumcheck.eval_roundPoly_eq Q _ _).symm
  exact funext fun i => haux i.val i.isLt

private noncomputable def simZKSumcheckResp {Rand Commit Proof : Type} {n : ℕ}
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (r : Fin n → F) :
    PMF (ZKSumcheckResp F Commit n) := do
  let rand ← ProbComp.eval randSampler
  let p ← PMF.uniformOfFintype (F × (Fin n → Fin d → F))
  return ⟨p.1, Com.commit 0 rand, simRoundPolys p.1 p.2 r⟩

omit [DecidableEq F] in
private lemma simZKSumcheckResp_eq_honest {Rand Commit Proof : Type} {n d : ℕ}
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (h2 : (2 : F) ≠ 0) (hHide : Com.PerfectHiding randSampler)
    (hMaskValid : ∀ a : MaskCoins F n d, Com.ValidPoly (maskPoly a))
    (P : MvPolynomial (Fin n) F) (hdeg : ∀ i, P.degreeOf i ≤ d)
    (hsum : Sumcheck.partialSum P Fin.elim0 = 0) (ρ : F) (r : Fin n → F) :
    simZKSumcheckResp Com randSampler d r =
      (PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
        (ProbComp.eval randSampler).map fun rand =>
          ⟨maskSum a, Com.commit (maskPoly a) rand, honestRoundPolys P ρ a r⟩ := by
  have hzero : Com.ValidPoly 0 := maskPoly_zero (F := F) (n := n) (d := d) ▸ hMaskValid 0
  let mk (p : F × (Fin n → Fin d → F)) (c : Commit) : ZKSumcheckResp F Commit n :=
    ⟨p.1, c, simRoundPolys p.1 p.2 r⟩
  let e := maskToTranscriptEquiv (d := d) h2 P ρ r
  have hcomm :
      ((PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
        (ProbComp.eval randSampler).map fun rand =>
          (⟨maskSum a, Com.commit (maskPoly a) rand, honestRoundPolys P ρ a r⟩ :
            ZKSumcheckResp F Commit n)) =
      ((PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
        (ProbComp.eval randSampler).map fun rand => mk (e a) (Com.commit 0 rand)) := by
    congr 1 with a : 1
    rw [honestRoundPolys_eq_simRoundPolys h2 P hdeg hsum ρ a r]
    change (ProbComp.eval randSampler).map (mk (e a) ∘ Com.commit (maskPoly a)) =
      (ProbComp.eval randSampler).map (mk (e a) ∘ Com.commit 0)
    rw [← PMF.map_comp, ← PMF.map_comp, hHide (maskPoly a) 0 (hMaskValid a) hzero]
  rw [hcomm]
  have hrel :
      ((PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
        (ProbComp.eval randSampler).map fun rand => mk (e a) (Com.commit 0 rand)) =
      ((PMF.uniformOfFintype (F × (Fin n → Fin d → F))).bind fun p =>
        (ProbComp.eval randSampler).map fun rand => mk p (Com.commit 0 rand)) := by
    relabel_uniform e with a
  rw [hrel, simZKSumcheckResp]
  simp only [mk, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map]
  pmf_swap

/-- Combined verifier challenge vector for `spartanZKCoreSigma`: outer `τ`, outer ZK sumcheck
challenges `(outerFold, outerPoint)`, inner linear-fold weights `innerWeights`, and inner ZK
sumcheck challenges `(innerFold, innerPoint)`. -/
@[ext] structure SpartanZKCoreChal (F : Type) (s : ℕ) where
  /-- Outer zero-check random point `τ ∈ F^(s+1)`. -/
  tau : Fin (s + 1) → F
  /-- Outer ZK sumcheck folding challenge `ρ_out ∈ F`. -/
  outerFold : F
  /-- Outer ZK sumcheck evaluation point `r_out ∈ F^(s+1)`. -/
  outerPoint : Fin (s + 1) → F
  /-- Inner linear-fold weights `r_fold ∈ F^3`. -/
  innerWeights : Fin 3 → F
  /-- Inner ZK sumcheck folding challenge `ρ_in ∈ F`. -/
  innerFold : F
  /-- Inner ZK sumcheck evaluation point `r_in ∈ F^(s+1)`. -/
  innerPoint : Fin (s + 1) → F

instance {F : Type} [DecidableEq F] {s : ℕ} : DecidableEq (SpartanZKCoreChal F s) :=
  Equiv.decidableEq
    { toFun := fun c =>
        (c.tau, (c.outerFold, c.outerPoint), c.innerWeights, (c.innerFold, c.innerPoint))
      invFun := fun
        | (tau, (outerFold, outerPoint), innerWeights, (innerFold, innerPoint)) =>
            ⟨tau, outerFold, outerPoint, innerWeights, innerFold, innerPoint⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance {F : Type} [Fintype F] {s : ℕ} : Fintype (SpartanZKCoreChal F s) :=
  Fintype.ofEquiv _
    { toFun := fun
        | (tau, (outerFold, outerPoint), innerWeights, (innerFold, innerPoint)) =>
            ⟨tau, outerFold, outerPoint, innerWeights, innerFold, innerPoint⟩
      invFun := fun c =>
        (c.tau, (c.outerFold, c.outerPoint), c.innerWeights, (c.innerFold, c.innerPoint))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance {F : Type} [Nonempty F] {s : ℕ} : Nonempty (SpartanZKCoreChal F s) :=
  Nonempty.intro ⟨fun _ => Classical.arbitrary F, Classical.arbitrary F,
    fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary F, Classical.arbitrary F,
    fun _ => Classical.arbitrary F⟩

/-- Combined prover response for `spartanZKCoreSigma`: outer degree-3 and inner degree-2 ZK-blinded
sumcheck responses. -/
structure SpartanZKCoreResp (F CommitO CommitI : Type) [Semiring F] (s : ℕ) where
  /-- Outer degree-3 ZK-blinded sumcheck response. -/
  outer : ZKSumcheckResp F CommitO (s + 1)
  /-- Inner degree-2 ZK-blinded sumcheck response. -/
  inner : ZKSumcheckResp F CommitI (s + 1)

/-- **Commit-first ZK-blinded Spartan core packaged as a canonical `SigmaProtocol`**: Round 0
commits to the witness `w` with `PCS_w` and samples independent outer/inner masking polynomials;
given the challenge record `chals : SpartanZKCoreChal F s`, the prover answers both degree-3 outer
and degree-2 inner ZK-blinded sumchecks and the verifier checks all sumcheck degree and consistency
equations. -/
noncomputable def spartanZKCoreSigma
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) :
    SigmaProtocol ((Fin s → Bool) → F) (SparseAffineInstance F s k) CommitW
      (SpartanZKCoreChal F s) (SpartanZKCoreResp F CommitO CommitI s) where
  State := (MaskCoins F (s + 1) 3 × RandO) × (MaskCoins F (s + 1) 2 × RandI)
  commit w _ := do
    let rw ← ProbComp.eval randW
    let aOut ← PMF.uniformOfFintype (MaskCoins F (s + 1) 3)
    let rO ← ProbComp.eval randO
    let aIn ← PMF.uniformOfFintype (MaskCoins F (s + 1) 2)
    let rI ← ProbComp.eval randI
    return (PCS_w.commit (multilinearExtension w) rw, ((aOut, rO), (aIn, rI)))
  respond w x st chals :=
    let ((aOut, rO), (aIn, rI)) := st
    let vClaim := Sumcheck.partialSum
      (affineInnerPoly x w chals.outerPoint chals.innerWeights) Fin.elim0
    { outer := ⟨maskSum aOut, ComOut.commit (maskPoly aOut) rO,
        honestRoundPolys (affineOuterPoly x w chals.tau) chals.outerFold aOut chals.outerPoint⟩
      inner := ⟨maskSum aIn, ComIn.commit (maskPoly aIn) rI,
        honestRoundPolys
          (affineInnerShiftedPoly x w chals.outerPoint chals.innerWeights vClaim)
          chals.innerFold aIn chals.innerPoint⟩ }
  verify _ _ chals resp :=
    verifyZKSumcheckResp 3 chals.outerPoint resp.outer &&
      verifyZKSumcheckResp 2 chals.innerPoint resp.inner

/-- Witness-free special HVZK simulator for `spartanZKCoreSigma`. -/
noncomputable def spartanZKCoreSigmaSim
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI)
    (_x : SparseAffineInstance F s k) (chals : SpartanZKCoreChal F s) :
    PMF (CommitW × SpartanZKCoreResp F CommitO CommitI s) := do
  let rw ← ProbComp.eval randW
  let outer ← simZKSumcheckResp ComOut randO 3 chals.outerPoint
  let inner ← simZKSumcheckResp ComIn randI 2 chals.innerPoint
  return (PCS_w.commit 0 rw, ⟨outer, inner⟩)

/-- **Perfect completeness of `spartanZKCoreSigma`** whenever `2 ≠ 0`. -/
theorem spartanZKCoreSigma_complete
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) (h2 : (2 : F) ≠ 0) :
    (spartanZKCoreSigma (k := k) PCS_w randW ComOut randO ComIn randI).Complete
      (fun w x => x.Sat w) := by
  intro w x hsat chals tz htz
  simp only [SigmaProtocol.transcript, spartanZKCoreSigma] at htz
  supp_cases htz
  simp only [SigmaProtocol.Accepts, spartanZKCoreSigma, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [honestRoundPolys_eq_simRoundPolys h2 (affineOuterPoly x w chals.tau)
      (degreeOf_affineOuterPoly_le x w chals.tau)
      (partialSum_affineOuterPoly_zero_of_sat hsat chals.tau)]
    exact verifyZKSumcheckResp_simRoundPolys h2 _ _ _ _
  · let vClaim := Sumcheck.partialSum
      (affineInnerPoly x w chals.outerPoint chals.innerWeights) Fin.elim0
    rw [honestRoundPolys_eq_simRoundPolys h2
      (affineInnerShiftedPoly x w chals.outerPoint chals.innerWeights vClaim)
      (degreeOf_affineInnerShiftedPoly_le x w chals.outerPoint chals.innerWeights vClaim)
      ((partialSum_affineInnerShiftedPoly_eq_zero_iff h2 x w chals.outerPoint
        chals.innerWeights vClaim).mpr rfl)]
    exact verifyZKSumcheckResp_simRoundPolys h2 _ _ _ _

/-- **Special HVZK of `spartanZKCoreSigma`** under `2 ≠ 0` and `PerfectHiding` on `PCS_w`,
`ComOut`, and `ComIn`. -/
theorem spartanZKCoreSigma_specialHVZK
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) (h2 : (2 : F) ≠ 0)
    (hHideW : PCS_w.PerfectHiding randW)
    (hHideOut : ComOut.PerfectHiding randO)
    (hHideIn : ComIn.PerfectHiding randI)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w))
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a)) :
    (spartanZKCoreSigma (k := k) PCS_w randW ComOut randO ComIn randI).SpecialHVZK
      (fun w x => x.Sat w) (spartanZKCoreSigmaSim PCS_w randW ComOut randO ComIn randI) where
  accepts x chals tz htz := by
    simp only [spartanZKCoreSigmaSim, simZKSumcheckResp] at htz
    supp_cases htz
    simp only [SigmaProtocol.Accepts, spartanZKCoreSigma, Bool.and_eq_true]
    exact ⟨verifyZKSumcheckResp_simRoundPolys h2 _ _ _ _,
      verifyZKSumcheckResp_simRoundPolys h2 _ _ _ _⟩
  transcript_eq w x hsat chals := by
    let vClaim := Sumcheck.partialSum
      (affineInnerPoly x w chals.outerPoint chals.innerWeights) Fin.elim0
    have hOut := simZKSumcheckResp_eq_honest ComOut randO h2 hHideOut hMaskOut
      (affineOuterPoly x w chals.tau) (degreeOf_affineOuterPoly_le x w chals.tau)
      (partialSum_affineOuterPoly_zero_of_sat hsat chals.tau) chals.outerFold chals.outerPoint
    have hIn := simZKSumcheckResp_eq_honest ComIn randI h2 hHideIn hMaskIn
      (affineInnerShiftedPoly x w chals.outerPoint chals.innerWeights vClaim)
      (degreeOf_affineInnerShiftedPoly_le x w chals.outerPoint chals.innerWeights vClaim)
      ((partialSum_affineInnerShiftedPoly_eq_zero_iff h2 x w chals.outerPoint
        chals.innerWeights vClaim).mpr rfl) chals.innerFold chals.innerPoint
    have hW := hHideW (multilinearExtension w) 0 (hWValid w) (validPoly_zero_of_mle PCS_w hWValid)
    have hsim_eq :
        spartanZKCoreSigmaSim (k := k) PCS_w randW ComOut randO ComIn randI x chals =
          ((ProbComp.eval randW).map (PCS_w.commit 0)).bind fun cw =>
            (simZKSumcheckResp ComOut randO 3 chals.outerPoint).bind fun outer =>
              (simZKSumcheckResp ComIn randI 2 chals.innerPoint).map fun inner =>
                (cw, SpartanZKCoreResp.mk outer inner) := by
      simp only [spartanZKCoreSigmaSim, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hsim_eq, ← hW, hOut, hIn]
    simp only [SigmaProtocol.transcript, spartanZKCoreSigma, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl

/-- Commitment unpredictability of `spartanZKCoreSigma` reduces directly to unpredictability of the
Round-0 witness commitment `PCS_w`. -/
theorem spartanZKCoreSigma_unpredictableCommitments
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) {δ : ℝ≥0}
    (hUnpred : ∀ w : (Fin s → Bool) → F, ∀ c : CommitW,
      ((ProbComp.eval randW).map (PCS_w.commit (multilinearExtension w))) c ≤ (δ : ℝ≥0∞)) :
    (spartanZKCoreSigma (k := k) PCS_w randW ComOut randO ComIn randI).UnpredictableCommitments
      (fun w x => x.Sat w) δ := by
  intro w x _ c
  have hfst : ((spartanZKCoreSigma (k := k) PCS_w randW ComOut randO ComIn randI).commit w x).map
      Prod.fst = (ProbComp.eval randW).map (PCS_w.commit (multilinearExtension w)) := by
    simp only [spartanZKCoreSigma, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_apply, PMF.bind_const]
    rfl
  rw [hfst]
  exact hUnpred w c

/-- **Perfect completeness of the Fiat–Shamir compiled ZK-blinded Spartan core in the lazy
random-oracle model**, directly via `SigmaProtocol.fiatShamirNIZK_complete`. -/
theorem spartanZKCoreSigma_fiatShamirNIZK_complete
    [DecidableEq (SparseAffineInstance F s k)] [DecidableEq CommitW]
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) (h2 : (2 : F) ≠ 0)
    {x : SparseAffineInstance F s k} {w : (Fin s → Bool) → F} (hsat : x.Sat w)
    (cache : List ((SparseAffineInstance F s k × CommitW) × SpartanZKCoreChal F s)) :
    (do
      let coins ← (spartanZKCoreSigma (k := k) PCS_w randW ComOut randO ComIn randI).commit w x
      let (prf, cache') ←
        (OracleComp.interpret (ROMSignature.oracle (SpartanZKCoreChal F s))
          (fiatShamirNIZKProve (spartanZKCoreSigma PCS_w randW ComOut randO ComIn randI)
            w x coins)).run cache
      let (acc, _) ←
        (OracleComp.interpret (ROMSignature.oracle (SpartanZKCoreChal F s))
          (fiatShamirNIZKVerify (spartanZKCoreSigma PCS_w randW ComOut randO ComIn randI)
            x prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete
    (spartanZKCoreSigma_complete PCS_w randW ComOut randO ComIn randI h2) hsat cache

/-- **Adaptive multi-theorem programmable-ROM zero-knowledge bound for the Fiat–Shamir compiled
ZK-blinded Spartan core** (via `SigmaProtocol.advantage_fiatShamirNIZKRealGame_simGame_le` and
`RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded`): any
adaptive distinguisher `D` making at most `Qp` prove calls and `Qro` direct hash calls
distinguishes real proofs from witness-free programmable-ROM simulated proofs with advantage at
most `Qp * (Qp + Qro) * δ`. -/
theorem spartanZKCoreSigma_fiatShamirNIZK_zk_bound
    [DecidableEq (SparseAffineInstance F s k)] [DecidableEq CommitW]
    (PCS_w : PolyCommitScheme (MvPolynomial (Fin s) F) RandW (Fin s → F) F CommitW ProofW)
    (randW : ProbComp RandW)
    (ComOut : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandO (Fin (s + 1) → F) F
      CommitO ProofO)
    (randO : ProbComp RandO)
    (ComIn : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) RandI (Fin (s + 1) → F) F
      CommitI ProofI)
    (randI : ProbComp RandI) (h2 : (2 : F) ≠ 0)
    (hHideW : PCS_w.PerfectHiding randW)
    (hHideOut : ComOut.PerfectHiding randO)
    (hHideIn : ComIn.PerfectHiding randI)
    (hWValid : ∀ w : (Fin s → Bool) → F, PCS_w.ValidPoly (multilinearExtension w))
    (hMaskOut : ∀ a : MaskCoins F (s + 1) 3, ComOut.ValidPoly (maskPoly a))
    (hMaskIn : ∀ a : MaskCoins F (s + 1) 2, ComIn.ValidPoly (maskPoly a))
    {δ : ℝ≥0}
    (hUnpred : ∀ w : (Fin s → Bool) → F, ∀ c : CommitW,
      ((ProbComp.eval randW).map (PCS_w.commit (multilinearExtension w))) c ≤ (δ : ℝ≥0∞))
    {valid : ((Fin s → Bool) → F) → SparseAffineInstance F s k → Bool}
    (hvalid : ∀ w x, valid w x = true → x.Sat w)
    {D : OracleComp (NIZKDistinguisherSpec ((Fin s → Bool) → F) (SparseAffineInstance F s k)
      CommitW (SpartanZKCoreChal F s) (SpartanZKCoreResp F CommitO CommitI s)) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    Game.advantage
        (fiatShamirNIZKRealGame
          (spartanZKCoreSigma (k := k) PCS_w randW ComOut randO ComIn randI) valid D)
        (fiatShamirNIZKSimGame
          (spartanZKCoreSigmaSim (k := k) PCS_w randW ComOut randO ComIn randI) valid D) ≤
      Qp * (Qp + Qro) * δ :=
  advantage_fiatShamirNIZKRealGame_simGame_le hvalid
    (spartanZKCoreSigma_specialHVZK PCS_w randW ComOut randO ComIn randI h2
      hHideW hHideOut hHideIn hWValid hMaskOut hMaskIn)
    (spartanZKCoreSigma_unpredictableCommitments PCS_w randW ComOut randO ComIn randI hUnpred) hD

/-- **Concrete Pedersen instantiation of programmable-ROM zero knowledge**: instantiating
`spartanZKCoreSigma` with `pedersenMultilinearPCS` for the witness commitment and `pedersenMaskPCS`
for the outer and inner sumcheck mask commitments yields adaptive multi-theorem programmable-ROM
distinguishing advantage at most `Qp * (Qp + Qro) * (1 / |F|)`. -/
theorem spartanZKCoreSigma_pedersen_zk_bound {G : Type} [AddCommGroup G] [Module F G]
    [DecidableEq G] [DecidableEq (SparseAffineInstance F s k)]
    (keyW : PedersenMultilinearKey F G s)
    (keyOut : PedersenMaskKey F G (s + 1) 3)
    (keyIn : PedersenMaskKey F G (s + 1) 2)
    (h2 : (2 : F) ≠ 0)
    (hInjW : Function.Injective fun r : F => r • keyW.blind)
    (hGenW : ∀ b, ∃ t : F, keyW.gens b = t • keyW.blind)
    (hGenOut : ∀ idx, ∃ t : F, keyOut.gens idx = t • keyOut.blind)
    (hGenIn : ∀ idx, ∃ t : F, keyIn.gens idx = t • keyIn.blind)
    {valid : ((Fin s → Bool) → F) → SparseAffineInstance F s k → Bool}
    (hvalid : ∀ w x, valid w x = true → x.Sat w)
    {D : OracleComp (NIZKDistinguisherSpec ((Fin s → Bool) → F) (SparseAffineInstance F s k)
      G (SpartanZKCoreChal F s) (SpartanZKCoreResp F G G s)) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    Game.advantage
        (fiatShamirNIZKRealGame
          (spartanZKCoreSigma (k := k) (pedersenMultilinearPCS keyW) (ProbComp.uniform F)
            (pedersenMaskPCS keyOut) (ProbComp.uniform F)
            (pedersenMaskPCS keyIn) (ProbComp.uniform F)) valid D)
        (fiatShamirNIZKSimGame
          (spartanZKCoreSigmaSim (k := k) (pedersenMultilinearPCS keyW) (ProbComp.uniform F)
            (pedersenMaskPCS keyOut) (ProbComp.uniform F)
            (pedersenMaskPCS keyIn) (ProbComp.uniform F)) valid D) ≤
      Qp * (Qp + Qro) * ((1 : ℝ≥0) / Fintype.card F) :=
  spartanZKCoreSigma_fiatShamirNIZK_zk_bound
    (pedersenMultilinearPCS keyW) (ProbComp.uniform F)
    (pedersenMaskPCS keyOut) (ProbComp.uniform F)
    (pedersenMaskPCS keyIn) (ProbComp.uniform F)
    h2
    (pedersenMultilinearPCS_perfectHiding keyW hGenW)
    (pedersenMaskPCS_perfectHiding keyOut hGenOut)
    (pedersenMaskPCS_perfectHiding keyIn hGenIn)
    (fun w => degreeOf_multilinearExtension_le_one w) (fun a => ⟨a, rfl⟩) (fun a => ⟨a, rfl⟩)
    (fun w c => pedersenMultilinearCommit_unpredictable keyW hInjW
      (tableOfPoly (multilinearExtension w)) c)
    hvalid hD

end SpartanZKCoreSigma

end ProgrammableROMZK

end Cslib.Crypto.Protocols.Spartan
