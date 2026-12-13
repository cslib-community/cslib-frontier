/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.BavcVole
public import CslibFrontier.Crypto.Protocols.FAEST.VoleItHSecurity
public import CslibFrontier.Crypto.Quantum.QROM.BcsQrom
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.NormNum

/-!
# VOLE-in-the-Head QROM Transcript ZK Hybrid and Grinding BCS Knowledge Soundness

Provides two QROM-layer building blocks for the 5-move ideal-commitment VOLE-in-the-Head protocol
(advancing #4987), building on `CslibFrontier.Crypto.Protocols.FAEST.{BavcVole,VoleItHSecurity}`,
`CslibFrontier.Crypto.Quantum.QROM.O2H`, and `CslibFrontier.Crypto.Quantum.QROM.BcsQrom`:

1. **Ideal-leaf OneTree opening view and QROM transcript ZK hybrid**: defines the verifier-visible
   OneTree opening record `VoleItHOpeningView` and `oneTreeOpeningView` (polymorphic in `Seed`),
   proves co-path localization (`oneTreeOpeningView_eq_of_copath_agree`) and exact hidden-seed
   independence (`idealLeafOneTree_hiding_and_tOpen_indep`), combines them with
   `voleCommitWitness_indep` (`voleItHIdealViewPMF_eq`), and lifts shared-RO salted output hiding
   (`o2h_salted_ro_output_hiding`) to `VoleItHZkTranscript` (`voleItH_transcript_qrom_zk_hybrid`)
   with advantage at most `2 * q / √(2 ^ λ)` (no `√τ` loss).
2. **Adaptive straight-line QROM knowledge soundness for `voleItHIdeal5MoveGrindingIOP`**:
   `voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded` specializes
   `bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` (at `r = 2`, `d = 0`, `K = 2`) using
   the witness-only RBR bound `voleItHIdeal5MoveGrinding_exists_witness_rbr`, obtaining the sharper
   escape rate `max |F|⁻¹ (d_zk / 2 ^ λ)` without `IsUniversalHash` on `H_vh`, for sub-normalized
   two-channel adversaries (`‖A.init‖ ≤ 1`).

Two inline private examples check strict non-vacuity (`0 < LHS ≤ RHS < 1`): a 1-query salted-RO
ZK-hybrid witness (`λ = 4`, `τ = 1`, `w = 0`, `w₁ ≠ w₂`, non-trivial `overrideHidden`,
`LHS = 1 / 32 ≤ 1 / 2 < 1`), and a concrete `TwoChannelQromAlg` witness over `BinaryField 16`
(`λ = 16`, `τ = 1`, `w_grind = 1`, `σ = 16`, `Q_MT = Q_FS = 1`, satisfiable relation,
`0 < pAcc`, `0 < pFail ≤ rhs < 1`).

## Scope

* **Ideal-commitment and ideal-leaf models (#4987):** `voleItHIdeal5MoveGrindingIOP` commits
  `(w, v, uTrees)` directly in round 0 rather than coupling them through a BAVC tree, so this is an
  intermediate step toward full FAEST, not full BAVC-backed FAEST security. Likewise,
  `voleItH_transcript_qrom_zk_hybrid` bounds the salted-RO-to-ideal-commitment hop for fixed
  `iDelta` and independent ideal-leaf seeds; replacing a concrete PRG tree with ideal seeds is an
  external triangle-inequality hop.
* **Deterministic-extraction RBR (#6042, #5293):** the QROM knowledge-soundness theorem relies on
  `IOPDeterministicRoundByRoundKnowledgeSoundness` and a fixed deterministic two-channel query
  schedule over finite oracle domains; general probabilistic and state-restoration knowledge
  soundness remain open in #6042 and #5293.
* **Norm hypotheses:** `voleItH_transcript_qrom_zk_hybrid` requires unit-norm initial states
  (`‖(D tr).init‖ = 1`), inherited from `o2h_salted_ro_output_hiding`; the BCS QROM theorem allows
  sub-normalized initial states (`‖A.init‖ ≤ 1`).
* **Source correspondence:** original explicit-constant compositions motivated by [BaumBMRS2023],
  [BaumEtAl2025FAEST], [AHU2019], [CMS2019], and [Zhandry2019]; no internal theorem, lemma, or
  section locators are attributed (locators not verified).

## Main definitions

* `Cslib.Crypto.FAEST.VoleItHOpeningView`, `oneTreeOpeningView`: verifier-visible OneTree opening
  record `(tOpenOk, seeds)` reconstructed from co-path seeds.
* `Cslib.Crypto.FAEST.VoleItHZkTranscript`: joint transcript view `(openingView, hiddenCom,
  maskedWitness)`.
* `Cslib.Crypto.FAEST.voleItHIdealViewPMF`: joint distribution of `(oneTreeOpeningView,
  voleCommitWitness w)`.
* `Cslib.Crypto.FAEST.voleItHSaltedTranscriptProb`, `voleItHIdealTranscriptProb`: quantum
  distinguisher acceptance probabilities under salted shared-RO and independent uniform hidden-leaf
  commitments.

## Main results

* `Cslib.Crypto.FAEST.oneTreeOpeningView_eq_of_copath_agree`,
  `idealLeafOneTree_hiding_and_tOpen_indep`: OneTree co-path localization and exact hidden-seed
  independence (including `tOpenAccepted`).
* `Cslib.Crypto.FAEST.voleItHIdealViewPMF_eq`: exact `PMF` invariance of the non-RO view across
  arbitrary `(hiddenDist₁, w₁)` and `(hiddenDist₂, w₂)`.
* `Cslib.Crypto.FAEST.voleItH_transcript_qrom_zk_hybrid`: salted-RO vs. ideal-commitment QROM
  transcript-hiding bound `2 * q / √(2 ^ λ)` across arbitrary witnesses `w₁, w₂`.
* `voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded`:
  expanded adaptive straight-line QROM knowledge-soundness bound for `voleItHIdeal5MoveGrindingIOP`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head*][BaumBMRS2023], CRYPTO 2023 (locator not verified).
* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Cslib.Crypto.Protocols.VOLE Cslib.Crypto.QROM Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. OneTree opening view and salted-RO QROM transcript ZK hybrid -/

section ZkHybrid

universe u

/-- Verifier-visible ideal-leaf OneTree opening view: the `T_open` sibling-cap flag together with
the reconstructed leaf seeds (`none` at each challenged leaf `iDelta i`). -/
@[ext]
structure VoleItHOpeningView (p : FaestBavcParams) (Seed : Type*) where
  /-- Whether `iDelta` satisfies the `T_open` co-path sibling cap. -/
  tOpenOk : Bool
  /-- Reconstructed leaf seeds, masked to `none` at each challenged leaf `iDelta i`. -/
  seeds : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Option Seed
  deriving DecidableEq

/-- Canonical `Fintype` instance for `VoleItHOpeningView`. -/
instance instFintypeVoleItHOpeningView {p : FaestBavcParams} {Seed : Type*} [Fintype Seed] :
    Fintype (VoleItHOpeningView p Seed) :=
  Fintype.ofEquiv (Bool × (∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → Option Seed))
    ⟨fun x => ⟨x.1, x.2⟩, fun v => (v.tOpenOk, v.seeds), fun _ => rfl, fun _ => rfl⟩

/-- Verifier-visible OneTree opening view reconstructed from the co-path sibling table `copathVal`
for challenge `iDelta`. -/
@[expose] def oneTreeOpeningView (p : FaestBavcParams) {Seed : Type*}
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathVal : Fin (2 * p.totalLeavesL - 1) → Seed) : VoleItHOpeningView p Seed where
  tOpenOk := tOpenAccepted p iDelta
  seeds i j :=
    if j = iDelta i then none
    else some (reconstructOneTreeSeed expand
      (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) copathVal (posInTreeFin p i j))

/-- `oneTreeOpeningView` depends on `copathVal` only at `copathSiblings`. -/
theorem oneTreeOpeningView_eq_of_copath_agree (p : FaestBavcParams) {Seed : Type*}
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    {c₁ c₂ : Fin (2 * p.totalLeavesL - 1) → Seed}
    (hcop : ∀ x ∈ copathSiblings p.totalLeavesL
        (markedSet p.totalLeavesL (challengedLeafSet p iDelta)), c₁ x = c₂ x) :
    oneTreeOpeningView p expand iDelta c₁ = oneTreeOpeningView p expand iDelta c₂ := by
  refine VoleItHOpeningView.ext rfl (funext fun i => funext fun j => ?_)
  dsimp only [oneTreeOpeningView]
  split_ifs with hji
  · rfl
  · exact congrArg some (reconstructOneTreeSeed_eq_of_copath_agree expand
      (fun _ => root_mem_of_isMarkedClosure
        (isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta))
        (challengedLeafSet_nonempty p iDelta))
      c₁ c₂ hcop _ (posInTreeFin_not_mem_markedSet p iDelta hji))

/-- Ideal-leaf OneTree hiding and `T_open` independence: for any fixed challenge `iDelta` and any
`overrideHidden` preserving `copathSiblings`, the distribution of `oneTreeOpeningView` is identical
for any two hidden-seed distributions `hiddenDist₁` and `hiddenDist₂`. -/
theorem idealLeafOneTree_hiding_and_tOpen_indep (p : FaestBavcParams) {Seed : Type*}
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → Seed))
    (hiddenDist₁ hiddenDist₂ : PMF (Fin p.tau → Seed))
    (overrideHidden :
      (Fin (2 * p.totalLeavesL - 1) → Seed) → (Fin p.tau → Seed) →
        Fin (2 * p.totalLeavesL - 1) → Seed)
    (hpres : ∀ c h x,
      x ∈ copathSiblings p.totalLeavesL (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) →
        overrideHidden c h x = c x) :
    (do
      let c ← copathDist
      let h ← hiddenDist₁
      return oneTreeOpeningView p expand iDelta (overrideHidden c h)) =
    (do
      let c ← copathDist
      let h ← hiddenDist₂
      return oneTreeOpeningView p expand iDelta (overrideHidden c h)) := by
  have hconst (c : Fin (2 * p.totalLeavesL - 1) → Seed) (h : Fin p.tau → Seed) :
      oneTreeOpeningView p expand iDelta (overrideHidden c h) =
        oneTreeOpeningView p expand iDelta c :=
    oneTreeOpeningView_eq_of_copath_agree p expand iDelta (hpres c h)
  simp only [pmf_norm, hconst, PMF.bind_const]

/-- Joint VOLEitH verifier transcript view tying together OneTree co-path seed reconstruction,
salted BAVC leaf commitments for the `τ` unopened challenged leaves, and the OTP-masked witness
`w - u`. -/
structure VoleItHZkTranscript (p : FaestBavcParams) (nOut : ℕ) (Seed LeafCom R : Type*) where
  /-- Verifier-visible OneTree opening view reconstructed from the co-path. -/
  openingView : VoleItHOpeningView p Seed
  /-- Submitted leaf commitments for the `τ` unopened challenged leaves. -/
  hiddenCom : Fin p.tau → LeafCom
  /-- Masked witness `d = w - u`. -/
  maskedWitness : Fin nOut → R

/-- Joint `(oneTreeOpeningView, voleCommitWitness w)` distribution sampled from `copathDist`,
`hiddenDist`, and a uniform VOLE witness mask `u`. -/
@[expose] noncomputable def voleItHIdealViewPMF (p : FaestBavcParams) {nOut : ℕ}
    {Seed R : Type u} [CommRing R] [Fintype R]
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → Seed))
    (hiddenDist : PMF (Fin p.tau → Seed))
    (overrideHidden :
      (Fin (2 * p.totalLeavesL - 1) → Seed) → (Fin p.tau → Seed) →
        Fin (2 * p.totalLeavesL - 1) → Seed)
    (w : Fin nOut → R) : PMF (VoleItHOpeningView p Seed × (Fin nOut → R)) := do
  let c ← copathDist
  let h ← hiddenDist
  let u ← PMF.uniformOfFintype (Fin nOut → R)
  return (oneTreeOpeningView p expand iDelta (overrideHidden c h), voleCommitWitness w u)

/-- Exact `PMF` invariance of the non-RO view `(openingView, maskedWitness)` across arbitrary
`(hiddenDist₁, w₁)` and `(hiddenDist₂, w₂)`, combining `idealLeafOneTree_hiding_and_tOpen_indep`
and `voleCommitWitness_indep`. -/
theorem voleItHIdealViewPMF_eq (p : FaestBavcParams) {nOut : ℕ} {Seed R : Type u}
    [CommRing R] [Fintype R]
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → Seed))
    (hiddenDist₁ hiddenDist₂ : PMF (Fin p.tau → Seed))
    (overrideHidden :
      (Fin (2 * p.totalLeavesL - 1) → Seed) → (Fin p.tau → Seed) →
        Fin (2 * p.totalLeavesL - 1) → Seed)
    (hpres : ∀ c h x,
      x ∈ copathSiblings p.totalLeavesL (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) →
        overrideHidden c h x = c x)
    (w₁ w₂ : Fin nOut → R) :
    voleItHIdealViewPMF p expand iDelta copathDist hiddenDist₁ overrideHidden w₁ =
      voleItHIdealViewPMF p expand iDelta copathDist hiddenDist₂ overrideHidden w₂ := by
  have hfactor (hd : PMF (Fin p.tau → Seed)) (w : Fin nOut → R) :
      voleItHIdealViewPMF p expand iDelta copathDist hd overrideHidden w =
        (do
          let c ← copathDist
          let h ← hd
          return oneTreeOpeningView p expand iDelta (overrideHidden c h)).bind fun ov =>
            ((PMF.uniformOfFintype (Fin nOut → R)).map (voleCommitWitness w)).map fun mw =>
              (ov, mw) := by
    dsimp only [voleItHIdealViewPMF]
    simp only [pmf_norm, PMF.map]
  rw [hfactor hiddenDist₁ w₁, hfactor hiddenDist₂ w₂,
    idealLeafOneTree_hiding_and_tOpen_indep p expand iDelta copathDist hiddenDist₁ hiddenDist₂
      overrideHidden hpres,
    voleCommitWitness_indep w₁ w₂]

/-- Acceptance probability of a quantum distinguisher `D` receiving `VoleItHZkTranscript` where
`hiddenCom` is queried from a shared uniform random oracle `H` at uniform salted seeds
`s : Fin p.tau → BitString p.lambdaBits`. -/
@[expose] noncomputable def voleItHSaltedTranscriptProb {p : FaestBavcParams} {nOut : ℕ}
    {Seed R ι α V W : Type*} [Fintype Seed] [Fintype R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype V] [Fintype W]
    (emb : Fin p.tau × BitString p.lambdaBits ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (D : VoleItHZkTranscript p nOut Seed α R → QuantumOracleAlg ι V W)
    (acc : VoleItHZkTranscript p nOut Seed α R → Finset (ι × V × W))
    (viewPMF : PMF (VoleItHOpeningView p Seed × (Fin nOut → R))) : ℝ :=
  ∑ view : VoleItHOpeningView p Seed × (Fin nOut → R),
    (viewPMF view).toReal *
      (𝔼 H : ι → α, 𝔼 s : Fin p.tau → BitString p.lambdaBits,
        measureProb
          ((D ⟨view.1, fun j => H (emb (j, s j)), view.2⟩).run step H)
          (acc ⟨view.1, fun j => H (emb (j, s j)), view.2⟩))

/-- Acceptance probability of a quantum distinguisher `D` receiving `VoleItHZkTranscript` with
independent uniformly sampled leaf commitments `y : Fin p.tau → α` (ideal simulator view). -/
@[expose] noncomputable def voleItHIdealTranscriptProb {p : FaestBavcParams} {nOut : ℕ}
    {Seed R ι α V W : Type*} [Fintype Seed] [Fintype R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (D : VoleItHZkTranscript p nOut Seed α R → QuantumOracleAlg ι V W)
    (acc : VoleItHZkTranscript p nOut Seed α R → Finset (ι × V × W))
    (viewPMF : PMF (VoleItHOpeningView p Seed × (Fin nOut → R))) : ℝ :=
  ∑ view : VoleItHOpeningView p Seed × (Fin nOut → R),
    (viewPMF view).toReal *
      (𝔼 H : ι → α, 𝔼 y : Fin p.tau → α,
        measureProb ((D ⟨view.1, y, view.2⟩).run step H) (acc ⟨view.1, y, view.2⟩))

/-- Original transcript-linked VOLEitH QROM ZK hybrid (motivated by [BaumBMRS2023] and [AHU2019],
locators not verified): combining `o2h_salted_ro_output_hiding` with `voleItHIdealViewPMF_eq`, the
salted shared-RO transcript under `(hiddenDist₁, w₁)` and the ideal uniform-commitment transcript
under `(hiddenDist₂, w₂)` differ in acceptance probability by at most
`2 * q / √(2 ^ p.lambdaBits)` (no `√τ` loss) for every `q`-query unit-norm quantum distinguisher
`D`. -/
theorem voleItH_transcript_qrom_zk_hybrid {p : FaestBavcParams} {nOut : ℕ}
    {Seed R : Type u} [Fintype Seed] [CommRing R] [Fintype R]
    (expand : Seed → ℕ → Seed × Seed)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (copathDist : PMF (Fin (2 * p.totalLeavesL - 1) → Seed))
    (hiddenDist₁ hiddenDist₂ : PMF (Fin p.tau → Seed))
    (overrideHidden :
      (Fin (2 * p.totalLeavesL - 1) → Seed) → (Fin p.tau → Seed) →
        Fin (2 * p.totalLeavesL - 1) → Seed)
    (hpres : ∀ c h x,
      x ∈ copathSiblings p.totalLeavesL (markedSet p.totalLeavesL (challengedLeafSet p iDelta)) →
        overrideHidden c h x = c x)
    (w₁ w₂ : Fin nOut → R)
    {ι α V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    [Fintype V] [Fintype W]
    (emb : Fin p.tau × BitString p.lambdaBits ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (D : VoleItHZkTranscript p nOut Seed α R → QuantumOracleAlg ι V W)
    (acc : VoleItHZkTranscript p nOut Seed α R → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ tr, (D tr).queries ≤ q) (hinit : ∀ tr, ‖(D tr).init‖ = 1) :
    |voleItHSaltedTranscriptProb emb step D acc
        (voleItHIdealViewPMF p expand iDelta copathDist hiddenDist₁ overrideHidden w₁) -
      voleItHIdealTranscriptProb step D acc
        (voleItHIdealViewPMF p expand iDelta copathDist hiddenDist₂ overrideHidden w₂)| ≤
      2 * (q : ℝ) / Real.sqrt ((2 : ℝ) ^ p.lambdaBits) := by
  rw [← voleItHIdealViewPMF_eq p expand iDelta copathDist hiddenDist₁ hiddenDist₂
    overrideHidden hpres w₁ w₂]
  set pmf₁ := voleItHIdealViewPMF p expand iDelta copathDist hiddenDist₁ overrideHidden w₁
  simp only [voleItHSaltedTranscriptProb, voleItHIdealTranscriptProb, ← Finset.sum_sub_distrib,
    ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun view =>
    (pmf₁ view).toReal * (2 * (q : ℝ) / Real.sqrt ((2 : ℝ) ^ p.lambdaBits)))
    fun view _ => ?_).trans_eq ?_
  · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hro := o2h_salted_ro_output_hiding emb step
      (fun y => D ⟨view.1, y, view.2⟩) (fun y => acc ⟨view.1, y, view.2⟩) q
      (fun _ => hq _) (fun _ => hinit _)
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hro
    exact mul_le_mul_of_nonneg_left hro ENNReal.toReal_nonneg
  · rw [← Finset.sum_mul, sum_toReal pmf₁, one_mul]

end ZkHybrid

/-! ### 2. Adaptive straight-line QROM knowledge soundness for grinding VOLEitH -/

section QromKnowledgeSoundness

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH or FAEST; #4987): expanded adaptive
straight-line (zero-rewinding) online QROM knowledge soundness for `voleItHIdeal5MoveGrindingIOP`,
specializing `bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` (after [CMS2019] and
[Zhandry2019], locators not verified; general probabilistic and state-restoration knowledge
soundness remain open in #6042 and #5293). Uses the witness-only RBR bound
`voleItHIdeal5MoveGrinding_exists_witness_rbr`, so no `IsUniversalHash` assumption on `H_vh` is
needed and the per-round escape rate is `max |F|⁻¹ (d_zk / 2 ^ λ)`. -/
theorem voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {X Y K_vh : Type} [DecidableEq Y] [DecidableEq K_vh] [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams)
    [AddCommGroup (VoleItHChal F K_vh t (BitString pChal.securityBits))]
    [∀ x : VoleItHStmt F n t d_zk, DecidablePred (voleItHRel x)]
    (R_FS : QromRange (VoleItHChal F K_vh t (BitString pChal.securityBits)))
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (v0 : Fin n → F) (u0 : X) {σ : ℕ}
    {ι_MT ι_FS W : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype W] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (encSym : VoleItHSym F X Y n τ d_zk → List Bool)
    (decSym : List Bool → VoleItHSym F X Y n τ d_zk) (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) W → VoleItHStmt F n t d_zk)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) W →
      BCSProof 2 (VoleItHSym F X Y n τ d_zk))
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery (VoleItHStmt F n t d_zk)
      (VoleItHChal F K_vh t (BitString pChal.securityBits)))
    (fsEnc : BCSFSQuery (VoleItHStmt F n t d_zk)
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) → ι_FS)
    (hfs_inv : ∀ a (j : Fin 2)
      (chals : Fin 2 → VoleItHChal F K_vh t (BitString pChal.securityBits)),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : VoleItHSym F X Y n τ d_zk, toBits (mtEnc (encSym val)) = encSym val)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS
      (VoleItHChal F K_vh t (BitString pChal.securityBits)) W) (hinit : ‖A.init‖ ≤ 1) :
    let iop := voleItHIdeal5MoveGrindingIOP (t := t) (τ := τ) (d_zk := d_zk) pChal H_vh ι v0 u0
    let ε_rbr : ℝ := max (Fintype.card F : ℝ)⁻¹ ((d_zk : ℝ) / (2 : ℝ) ^ pChal.securityBits)
    let ψ_ext := bcsQromExtractorState (K := 2) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + 2 : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + 2 : ℕ) : ℝ)
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS
        (VoleItHChal F K_vh t (BitString pChal.securityBits)) W → Prop) [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) ×
            (ι_FS → VoleItHChal F K_vh t (BitString pChal.securityBits)),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext (univ.filter fun p =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true) =
      (𝔼 H : (ι_MT → BitString σ) ×
          (ι_FS → VoleItHChal F K_vh t (BitString pChal.securityBits)),
        measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter fun a =>
          bcsVerify iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a) (prf a) = true)) ∧
    measureProb ψ_ext (univ.filter (Function.uncurry fun e => Function.uncurry fun D_MT _ =>
        bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
        ¬ voleItHRel (stmt (bcsAugOrig e))
          (voleItHIopExtract (stmt (bcsAugOrig e))
            (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) 0
              (prf (bcsAugOrig e)).roots)))) ≤
      12 * Q_FS' ^ 2 * ε_rbr + 12 * Q_MT' ^ 2 * (3 * Q_MT' + 2 * Q_FS') / (2 : ℝ) ^ σ +
        4 / (Fintype.card (VoleItHChal F K_vh t (BitString pChal.securityBits)) : ℝ) +
        4 / (2 : ℝ) ^ σ := by
  classical
  obtain ⟨doomed, goodStep, hks, hesc⟩ :=
    voleItHIdeal5MoveGrinding_exists_witness_rbr (F := F) (n := n) (t := t) (τ := τ)
      (d_zk := d_zk) pChal H_vh ι v0 u0
  have hF_top : (Fintype.card F : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hd_top : (d_zk : ℝ≥0∞) / (2 : ℝ≥0∞) ^ pChal.securityBits ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have hε_eq : (max (Fintype.card F : ℝ≥0∞)⁻¹
      ((d_zk : ℝ≥0∞) / (2 : ℝ≥0∞) ^ pChal.securityBits)).toReal =
      max (Fintype.card F : ℝ)⁻¹ ((d_zk : ℝ) / (2 : ℝ) ^ pChal.securityBits) := by
    rw [ENNReal.toReal_max hF_top hd_top]
    ennreal_to_real
  obtain ⟨hmarg, hacc, hfail⟩ :=
    bcs_qrom_deterministic_rbr_knowledge_soundness_expanded (K := 2) R_FS x₁₀ x₂₀ w₀ hks
      (ε := max (Fintype.card F : ℝ)⁻¹ ((d_zk : ℝ) / (2 : ℝ) ^ pChal.securityBits))
      (fun x pref π hdom => by
        have hreal := ENNReal.toReal_mono (max_ne_top hF_top hd_top) (hesc x pref π hdom)
        rw [toOuterMeasure_uniformOfFintype_toReal, hε_eq] at hreal
        exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hreal)
      encSym decSym hdec defaultSym stmt prf toBits mtEnc fsDecode fsEnc hfs_inv hmt_leaf
      (fun h0 => absurd rfl h0) (fun _ _ => le_rfl) A hinit
  refine ⟨hmarg, ?_, ?_⟩
  · refine (congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])).trans
      (hacc.trans (Finset.expect_congr rfl fun _ _ =>
        congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])))
  · dsimp only at hfail ⊢
    refine (le_of_eq (congrArg (measureProb _) (Finset.ext fun ⟨_, _, _⟩ => by
      simp only [mem_filter, Function.uncurry_apply_pair]))).trans (hfail.trans_eq ?_)
    norm_num

end QromKnowledgeSoundness

/-! ### 3. Inline non-vacuity witnesses -/

section NonVacuity

private abbrev zkWitParams : FaestBavcParams where
  chal := ⟨4, 1, 0, by omega, by omega, by omega⟩
  tOpen := 16

private theorem expect_zmod2_eq_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    (𝔼 H : ι → ZMod 2, if H a = H b then (1 : ℝ) else 0) = 1 / 2 := by
  let flip : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
    Equiv.ofBijective (fun H => Function.update H a (H a + 1))
      (Function.Involutive.bijective fun H => by
        funext x
        by_cases hx : x = a
        · subst hx
          simp only [Function.update_self, add_assoc]
          exact add_eq_left.mpr (by decide : (1 : ZMod 2) + 1 = 0)
        · simp only [Function.update_of_ne hx])
  have hflip : (𝔼 H : ι → ZMod 2, if H a = H b then (1 : ℝ) else 0) =
      𝔼 H : ι → ZMod 2, if H a = H b then (0 : ℝ) else 1 := by
    refine (Fintype.expect_equiv flip _ _ fun H => ?_).symm
    dsimp only [flip, Equiv.ofBijective_apply]
    rw [Function.update_self, Function.update_of_ne hab.symm]
    by_cases h : H a = H b
    · rw [ite_eq_left h, ite_eq_right]
      intro heq
      have : (1 : ZMod 2) = 0 := add_left_cancel (heq.trans (by rw [h, add_zero]))
      exact absurd this (by decide)
    · rw [ite_eq_right h, ite_eq_left]
      have hne : H a ≠ H b := h
      revert hne
      generalize H a = u
      generalize H b = v
      revert u v
      decide
  have hadd : (𝔼 H : ι → ZMod 2, if H a = H b then (1 : ℝ) else 0) +
      (𝔼 H : ι → ZMod 2, if H a = H b then (0 : ℝ) else 1) = 1 := by
    rw [← Finset.expect_add_distrib]
    have h1 : ∀ H : ι → ZMod 2,
        (if H a = H b then (1 : ℝ) else 0) + (if H a = H b then (0 : ℝ) else 1) = 1 := fun H => by
      split_ifs <;> norm_num
    simp only [h1, Finset.expect_const, univ_nonempty]
  rw [← hflip] at hadd
  exact eq_div_of_mul_eq two_ne_zero (by rwa [mul_comm, two_mul])

private theorem zkWit_salted_expect_eq :
    (𝔼 H : Fin 1 × BitString 4 → ZMod 2, 𝔼 s : Fin 1 → BitString 4,
      if H (0, 0) = H (0, s 0) then (1 : ℝ) else 0) = 17 / 32 := by
  rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
  have hterm (s : Fin 1 → BitString 4) :
      (𝔼 H : Fin 1 × BitString 4 → ZMod 2,
        if H (0, 0) = H (0, s 0) then (1 : ℝ) else 0) =
        if s = 0 then (1 : ℝ) else 1 / 2 := by
    by_cases hs : s = 0
    · subst hs
      simp only [Pi.zero_apply, ↓reduceIte, Finset.expect_const, univ_nonempty]
    · rw [ite_eq_right hs]
      refine expect_zmod2_eq_half fun heq => hs (funext fun i => ?_)
      rw [Fin.eq_zero i, ← (Prod.mk.inj heq).2, Pi.zero_apply]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin 1 → BitString 4))]
  rw [ite_eq_left rfl, Finset.sum_congr rfl fun s hs => ite_eq_right (mem_erase.mp hs).1,
    Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, BitString.card]
  norm_num

-- Non-vacuity witness for `voleItH_transcript_qrom_zk_hybrid` (`λ = 4`, `τ = 1`, `w = 0`, `q = 1`,
-- `w₁ ≠ w₂`, non-trivial `overrideHidden`): exact advantage `1 / 32`, bounded by `1 / 2 < 1`.
private example :
    let iDelta : ∀ i : Fin zkWitParams.tau, Fin (2 ^ zkWitParams.treeDepth i.val) := fun _ => 0
    let expand : Bool → ℕ → Bool × Bool := fun s _ => (s, !s)
    let cop := copathSiblings zkWitParams.totalLeavesL
      (markedSet zkWitParams.totalLeavesL (challengedLeafSet zkWitParams iDelta))
    let overrideHidden : (Fin (2 * zkWitParams.totalLeavesL - 1) → Bool) →
        (Fin zkWitParams.tau → Bool) → Fin (2 * zkWitParams.totalLeavesL - 1) → Bool :=
      fun c h x => if x ∈ cop then c x else h 0
    let w₁ : Fin 1 → ZMod 2 := fun _ => 0
    let w₂ : Fin 1 → ZMod 2 := fun _ => 1
    let D : VoleItHZkTranscript zkWitParams 1 Bool (ZMod 2) (ZMod 2) →
        QuantumOracleAlg (Fin 1 × BitString 4) (ZMod 2) Unit := fun _ =>
      { queries := 1, init := ket ((0, 0), 0, ()), unitary := fun _ => LinearIsometry.id }
    let acc : VoleItHZkTranscript zkWitParams 1 Bool (ZMod 2) (ZMod 2) →
        Finset ((Fin 1 × BitString 4) × ZMod 2 × Unit) :=
      fun tr => {((0, 0), tr.hiddenCom 0, ())}
    let pmf₁ := voleItHIdealViewPMF zkWitParams expand iDelta (PMF.pure fun _ => false)
      (PMF.pure fun _ => false) overrideHidden w₁
    let pmf₂ := voleItHIdealViewPMF zkWitParams expand iDelta (PMF.pure fun _ => false)
      (PMF.pure fun _ => true) overrideHidden w₂
    let lhs := |voleItHSaltedTranscriptProb (Function.Embedding.refl _) addStep D acc pmf₁ -
      voleItHIdealTranscriptProb addStep D acc pmf₂|
    let rhs : ℝ := 2 * (1 : ℝ) / Real.sqrt ((2 : ℝ) ^ zkWitParams.lambdaBits)
    w₁ ≠ w₂ ∧ overrideHidden (fun _ => false) (fun _ => true) ≠ (fun _ => false) ∧
      lhs = 1 / 32 ∧ rhs = 1 / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  intro iDelta expand cop overrideHidden w₁ w₂ D acc pmf₁ pmf₂ lhs rhs
  have hrun (tr : VoleItHZkTranscript zkWitParams 1 Bool (ZMod 2) (ZMod 2))
      (H : Fin 1 × BitString 4 → ZMod 2) :
      measureProb ((D tr).run addStep H) (acc tr) =
        if H (0, 0) = tr.hiddenCom 0 then (1 : ℝ) else 0 := by
    simp only [D, acc, QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add, measureProb_ket, mem_singleton,
      Prod.mk.injEq, true_and, and_true]
  have hideal : voleItHIdealTranscriptProb addStep D acc pmf₂ = 1 / 2 := by
    simp only [voleItHIdealTranscriptProb, hrun]
    have hinner (H : Fin 1 × BitString 4 → ZMod 2) :
        (𝔼 y : Fin 1 → ZMod 2, if H (0, 0) = y 0 then (1 : ℝ) else 0) = 1 / 2 := by
      rw [Fintype.expect_eq_sum_div_card,
        Finset.sum_eq_single (fun _ => H (0, 0))
          (fun y _ hy => ite_eq_right fun h => hy (funext fun i => by rw [Fin.eq_zero i, h]))
          (fun h => (h (mem_univ _)).elim),
        ite_eq_left rfl, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_num
    simp only [hinner, Finset.expect_const, univ_nonempty]
    rw [← Finset.sum_mul, sum_toReal pmf₂, one_mul]
  have hsalted : voleItHSaltedTranscriptProb (Function.Embedding.refl _) addStep D acc pmf₁ =
      17 / 32 := by
    simp only [voleItHSaltedTranscriptProb, Function.Embedding.refl_apply, hrun]
    refine (Finset.sum_congr rfl fun x _ =>
      congrArg ((pmf₁ x).toReal * ·) zkWit_salted_expect_eq).trans ?_
    rw [← Finset.sum_mul, sum_toReal pmf₁, one_mul]
  have hlhs : lhs = 1 / 32 := by
    dsimp only [lhs]
    rw [hsalted, hideal]
    norm_num
  have hrhs : rhs = 1 / 2 := by
    dsimp only [rhs, zkWitParams, FaestBavcParams.lambdaBits]
    rw [show (2 : ℝ) ^ (4 : ℕ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hbound := voleItH_transcript_qrom_zk_hybrid expand iDelta (PMF.pure fun _ => false)
    (PMF.pure fun _ => false) (PMF.pure fun _ => true) overrideHidden
    (fun _ _ _ hx => ite_eq_left hx) w₁ w₂ (Function.Embedding.refl _) addStep D acc 1
    (fun _ => le_rfl) (fun _ => norm_ket _)
  have hroot_not_cop : (⟨0, by decide⟩ : Fin (2 * zkWitParams.totalLeavesL - 1)) ∉ cop := by
    simp [cop, copathSiblings]
  refine ⟨fun h => absurd (congrFun h 0) (by decide),
    (fun h => by
      have h0 := congrFun h ⟨0, by decide⟩
      simp only [overrideHidden, hroot_not_cop, ↓reduceIte] at h0
      cases h0),
    hlhs, hrhs, by rw [hlhs]; norm_num, by simpa only [Nat.cast_one] using hbound,
    by rw [hrhs]; norm_num⟩

private abbrev VoleQromF : Type := BinaryField 16

private noncomputable def voleQromBits : VoleQromF ≃+ BitString 16 :=
  BinaryField.equivBits (by decide)

private abbrev voleQromChalParams : ChallengeParams where
  securityBits := 16
  repetitions := 1
  grindingBits := 1
  grindingBits_le := by omega
  repetitions_pos := by omega
  repetitions_le := by omega

private noncomputable def voleQromEmb : BitString 15 ↪ VoleQromF :=
  BinaryField.embed (by decide) (by decide)

private abbrev VoleQromStmt : Type := VoleItHStmt VoleQromF 1 1 1
private abbrev VoleQromSym : Type := VoleItHSym VoleQromF Unit Unit 1 1 1
private abbrev VoleQromChal : Type := VoleItHChal VoleQromF Unit 1 (BitString 16)

private noncomputable def voleQromChalEquiv : VoleQromChal ≃ BitString (16 + 16) where
  toFun c := Fin.append (voleQromBits (c.chi 0)) c.delta
  invFun b := ⟨(), fun _ => voleQromBits.symm (fstBits b), sndBits b⟩
  left_inv c := by
    rcases c with ⟨⟨⟩, χ, cd⟩
    simp only [fstBits_append, sndBits_append, AddEquiv.symm_apply_apply, VoleItHChal.mk.injEq,
      true_and, and_true]
    exact funext fun i => by rw [Fin.eq_zero i]
  right_inv b := by
    dsimp only
    rw [AddEquiv.apply_symm_apply, append_fstBits_sndBits]

private noncomputable local instance : AddCommGroup VoleQromChal :=
  Equiv.addCommGroup voleQromChalEquiv

private noncomputable def voleQromFsRange : QromRange VoleQromChal :=
  QromRange.ofAddEquiv voleQromChalEquiv.addEquiv (bitStringQromRange 32)

private noncomputable def voleQromSymEquiv : VoleQromSym ≃ BitString (16 + 16) ⊕ BitString 16 where
  toFun
    | .inl com => .inl (Fin.append (voleQromBits (com.w 0)) (voleQromBits (com.v 0)))
    | .inr rep => .inr (voleQromBits (rep.qsReply 0))
  invFun
    | .inl b => .inl ⟨fun _ => voleQromBits.symm (fstBits b),
        fun _ => voleQromBits.symm (sndBits b), fun _ => ()⟩
    | .inr b => .inr ⟨(), fun _ => voleQromBits.symm b⟩
  left_inv
    | .inl ⟨w, v, u⟩ => by
      simp only [fstBits_append, sndBits_append, AddEquiv.symm_apply_apply, Sum.inl.injEq,
        VoleItHCommit.mk.injEq]
      exact ⟨funext fun i => by rw [Fin.eq_zero i], funext fun i => by rw [Fin.eq_zero i],
        trivial⟩
    | .inr ⟨⟨⟩, qs⟩ => by
      simp only [AddEquiv.symm_apply_apply, Sum.inr.injEq, VoleItHReply.mk.injEq, true_and]
      exact funext fun i => by rw [Fin.eq_zero i]
  right_inv
    | .inl b => by simp only [AddEquiv.apply_symm_apply, append_fstBits_sndBits]
    | .inr b => by simp only [AddEquiv.apply_symm_apply]

private noncomputable local instance : Fintype VoleQromSym :=
  Fintype.ofEquiv _ voleQromSymEquiv.symm

private noncomputable local instance : DecidableEq VoleQromSym :=
  voleQromSymEquiv.decidableEq

private noncomputable def voleQromEncSym (s : VoleQromSym) : List Bool :=
  match voleQromSymEquiv s with
  | .inl b => false :: List.ofFn b
  | .inr b => true :: List.ofFn b

private noncomputable def voleQromDecSym : List Bool → VoleQromSym
  | false :: rest => voleQromSymEquiv.symm (.inl (BitString.ofList 32 rest))
  | true :: rest => voleQromSymEquiv.symm (.inr (BitString.ofList 16 rest))
  | [] => .inl ⟨0, 0, fun _ => ()⟩

private theorem voleQromDecSym_leftInv : Function.LeftInverse voleQromDecSym voleQromEncSym :=
  fun s => by
    dsimp only [voleQromEncSym]
    cases h : voleQromSymEquiv s <;>
      simp only [voleQromDecSym, BitString.ofList_ofFn, ← h, Equiv.symm_apply_apply]

private noncomputable def voleQromSatStmt : VoleQromStmt :=
  ⟨fun _ => MvPolynomial.X 0, fun _ => by simp only [MvPolynomial.totalDegree_X, le_refl]⟩

private noncomputable def voleQromUnsatStmt : VoleQromStmt :=
  ⟨fun _ => 1, fun _ => by simp only [MvPolynomial.totalDegree_one, Nat.zero_le]⟩

private theorem voleQrom_unsatStmt_false (w : Fin 1 → VoleQromF) :
    ¬ voleItHRel voleQromUnsatStmt w := fun h => by
  have h0 := h 0
  simp only [voleQromUnsatStmt, map_one] at h0
  exact one_ne_zero h0

private noncomputable local instance (x : VoleQromStmt) : DecidablePred (voleItHRel x) :=
  fun w => inferInstanceAs (Decidable (∀ i : Fin 1, MvPolynomial.eval w (x.constraints i) = 0))

private noncomputable def voleQromDefaultSym : VoleQromSym := .inl ⟨0, 0, fun _ => ()⟩

private noncomputable def voleQromPrf : BCSProof 2 VoleQromSym where
  roots _ := List.ofFn (0 : BitString 16)
  openings := [⟨.inl ⟨0, 0, fun _ => ()⟩, []⟩, ⟨.inr ⟨(), 0⟩, []⟩]

private abbrev VoleQromFsDom : Type := Σ j : Fin 2, Fin j.val → VoleQromChal

private noncomputable local instance : DecidableEq VoleQromFsDom := Classical.decEq _

private noncomputable def voleQromFsDecode :
    VoleQromFsDom → BCSFSQuery VoleQromStmt VoleQromChal
  | ⟨j, ch⟩ => (voleQromUnsatStmt, rootPrefix voleQromPrf.roots j, List.ofFn ch)

private noncomputable def voleQromFsEnc :
    BCSFSQuery VoleQromStmt VoleQromChal → VoleQromFsDom :=
  have : Nonempty VoleQromFsDom := ⟨⟨0, Fin.elim0⟩⟩
  Function.invFun voleQromFsDecode

private theorem voleQrom_hfs_inv
    (_a : TwoAdvReg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal Unit)
    (j : Fin 2) (chals : Fin 2 → VoleQromChal) :
    voleQromFsDecode (voleQromFsEnc (voleQromUnsatStmt, rootPrefix voleQromPrf.roots j,
        List.ofFn (prefixChallenges chals j))) =
      (voleQromUnsatStmt, rootPrefix voleQromPrf.roots j,
        List.ofFn (prefixChallenges chals j)) := by
  have : Nonempty VoleQromFsDom := ⟨⟨0, Fin.elim0⟩⟩
  exact Function.invFun_eq ⟨⟨j, prefixChallenges chals j⟩, rfl⟩

private noncomputable def voleQromAlg :
    TwoChannelQromAlg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal Unit where
  sched := [false, true]
  init := ket ((voleQromDefaultSym, 0), (⟨0, Fin.elim0⟩, 0), ())
  unitary _ := LinearIsometry.id

private noncomputable def voleQromZeroChal : VoleQromChal := ⟨(), 0, 0⟩

private theorem voleQrom_verify_zero :
    bcsVerify (voleItHIdeal5MoveGrindingIOP (t := 1) (τ := 1) (d_zk := 1) voleQromChalParams
        (fun (_ : Unit) (_ : Unit) => ()) voleQromEmb 0 ())
      (fun _ _ => List.ofFn (0 : BitString 16)) [] voleQromEncSym
      (chainedFS ((fun _ : VoleQromFsDom => voleQromZeroChal) ∘ voleQromFsEnc))
      voleQromUnsatStmt voleQromPrf = true := by
  have hch : bcsChallenge
      (chainedFS ((fun _ : VoleQromFsDom => voleQromZeroChal) ∘ voleQromFsEnc))
      voleQromUnsatStmt voleQromPrf.roots = fun _ => voleQromZeroChal := rfl
  have hgrind : grindingAccepted voleQromChalParams (0 : BitString 16) = true :=
    (grindingAccepted_eq_true_iff voleQromChalParams 0).mpr fun _ => rfl
  dsimp only [bcsVerify]
  rw [hch]
  simp only [voleItHIdeal5MoveGrindingIOP, voleItHIdeal5MoveIOPWith, voleQromPrf,
    voleQromZeroChal, grindingDecode, hgrind, ↓reduceDIte, List.length_cons, List.length_nil,
    beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    List.map_cons, List.map_nil, MerkleOpening.verify, merkleVerify, merkleRootOfPath,
    pow_zero, Fin.val_zero, Nat.zero_lt_one, decide_true, Bool.and_true, Bool.true_and,
    decide_eq_true_eq, voleItHBatchPoly, Pi.zero_apply, Polynomial.C_0,
    zero_mul, sum_const_zero, Polynomial.eval_zero, qsPolySum]
  exact fun _ => trivial

@[instance_reducible]
private noncomputable def voleQromExtFintype :
    Fintype (TwoAdvReg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal
        (BcsAugWork 2 0 16 2 VoleQromSym VoleQromFsDom VoleQromChal Unit) ×
      (OracleDB VoleQromSym (BitString 16) × OracleDB VoleQromFsDom VoleQromChal)) :=
  @instFintypeProd _ _
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (inferInstanceAs (Fintype (Unit ×
        TwoAdvReg VoleQromSym (BitString 16) VoleQromFsDom VoleQromChal Unit ×
        (Fin 2 → VoleQromChal) × (Fin (2 * (0 + 1)) → BitString 16))))))
    (@instFintypeProd _ _ Pi.instFintype Pi.instFintype)

attribute [local instance] voleQromExtFintype

-- Non-vacuity witness for
-- `voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded` over
-- `BinaryField 16` (`λ = 16`, `τ = 1`, `w_grind = 1`, `σ = 16`, `Q_MT = Q_FS = 1`): non-empty
-- relation, `0 < pAcc`, and `0 < pFail ≤ rhs < 1`.
private example :
    let iop := voleItHIdeal5MoveGrindingIOP (t := 1) (τ := 1) (d_zk := 1) voleQromChalParams
      (fun (_ : Unit) (_ : Unit) => ()) voleQromEmb 0 ()
    let ε_rbr : ℝ := max (Fintype.card VoleQromF : ℝ)⁻¹ ((1 : ℝ) / (2 : ℝ) ^ (16 : ℕ))
    let ψ_ext := bcsQromExtractorState (K := 2) voleQromDefaultSym
      (⟨0, Fin.elim0⟩ : VoleQromFsDom) () iop voleQromEncSym (fun _ => voleQromUnsatStmt)
      (fun _ => voleQromPrf) voleQromDecSym voleQromFsEnc voleQromAlg
    let pAcc := measureProb ψ_ext (univ.filter fun p =>
      bcsVerifyFromAcc iop (fun _ => voleQromUnsatStmt) (fun _ => voleQromPrf)
        (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true)
    let pFail := measureProb ψ_ext (univ.filter (Function.uncurry fun e =>
      Function.uncurry fun D_MT _ =>
        bcsVerifyFromAcc iop (fun _ => voleQromUnsatStmt) (fun _ => voleQromPrf)
            (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true ∧
          ¬ voleItHRel voleQromUnsatStmt
            (voleItHIopExtract voleQromUnsatStmt
              (bcsExtractOracles voleQromDecSym voleQromDefaultSym
                (dbToTrace voleQromEncSym D_MT) 0 voleQromPrf.roots))))
    let Q_MT' : ℝ := ((1 + 2 : ℕ) : ℝ)
    let Q_FS' : ℝ := ((1 + 2 : ℕ) : ℝ)
    let rhs : ℝ := 12 * Q_FS' ^ 2 * ε_rbr +
      12 * Q_MT' ^ 2 * (3 * Q_MT' + 2 * Q_FS') / (2 : ℝ) ^ (16 : ℕ) +
      4 / (Fintype.card VoleQromChal : ℝ) + 4 / (2 : ℝ) ^ (16 : ℕ)
    schedCountChan1 voleQromAlg.sched voleQromAlg.sched.length = 1 ∧
      schedCountChan2 voleQromAlg.sched voleQromAlg.sched.length = 1 ∧
      (∃ x : VoleQromStmt, ∃ w : Fin 1 → VoleQromF, voleItHRel x w) ∧
      0 < pAcc ∧ 0 < pFail ∧ pFail ≤ rhs ∧ rhs < 1 := by
  obtain ⟨_, hacc_eq, hfail_le⟩ :=
    voleItHIdeal5MoveGrinding_qrom_deterministic_rbr_knowledge_soundness_expanded
      voleQromChalParams voleQromFsRange (fun (_ : Unit) (_ : Unit) => ()) voleQromEmb 0 ()
      voleQromDefaultSym (⟨0, Fin.elim0⟩ : VoleQromFsDom) () voleQromEncSym voleQromDecSym
      voleQromDecSym_leftInv voleQromDefaultSym (fun _ => voleQromUnsatStmt)
      (fun _ => voleQromPrf) voleQromEncSym voleQromDecSym voleQromFsDecode voleQromFsEnc
      voleQrom_hfs_inv (fun v => congrArg voleQromEncSym (voleQromDecSym_leftInv v))
      voleQromAlg (norm_ket _).le
  intro iop ε_rbr ψ_ext pAcc pFail Q_MT' Q_FS' rhs
  have hreal_pos : 0 < 𝔼 H : (VoleQromSym → BitString 16) × (VoleQromFsDom → VoleQromChal),
      measureProb (voleQromAlg.runAt H.1 H.2 voleQromAlg.sched.length)
        (univ.filter fun _ =>
          bcsVerify iop (fun _ b => List.ofFn (H.1 (voleQromDecSym b))) [] voleQromEncSym
            (chainedFS (H.2 ∘ voleQromFsEnc)) voleQromUnsatStmt voleQromPrf = true) := by
    refine Finset.expect_pos' (fun _ _ => measureProb_nonneg _ _)
      ⟨(fun _ => 0, fun _ => voleQromZeroChal), @Finset.mem_univ _ _ _, ?_⟩
    dsimp only
    rw [Finset.filter_true_of_mem fun _ _ => voleQrom_verify_zero, measureProb_univ,
      voleQromAlg.norm_runAt, show ‖voleQromAlg.init‖ = 1 from norm_ket _, one_pow]
    exact zero_lt_one
  have hacc_pos : 0 < pAcc := hreal_pos.trans_eq hacc_eq.symm
  have hfail_eq : pFail = pAcc := congrArg (measureProb ψ_ext) (Finset.ext fun ⟨_, _, _⟩ => by
    simp only [mem_filter, mem_univ, true_and, Function.uncurry_apply_pair,
      voleQrom_unsatStmt_false, not_false_eq_true, and_true])
  have hsat : ∃ x : VoleQromStmt, ∃ w : Fin 1 → VoleQromF, voleItHRel x w :=
    ⟨voleQromSatStmt, 0, fun _ => by
      simp only [voleQromSatStmt, MvPolynomial.eval_X, Pi.zero_apply]⟩
  refine ⟨rfl, rfl, hsat, hacc_pos, hfail_eq ▸ hacc_pos, ?_, ?_⟩
  · dsimp only [pFail, rhs, ε_rbr, Q_MT', Q_FS'] at hfail_le ⊢
    simpa only [show schedCountChan1 voleQromAlg.sched voleQromAlg.sched.length = 1 from rfl,
      show schedCountChan2 voleQromAlg.sched voleQromAlg.sched.length = 1 from rfl,
      Nat.cast_one] using hfail_le
  · have hF : Fintype.card VoleQromF = 2 ^ 16 := BinaryField.card (by decide)
    have hC : Fintype.card VoleQromChal = 2 ^ 32 := by
      rw [Fintype.card_congr voleQromChalEquiv, BitString.card]
    dsimp only [rhs, ε_rbr, Q_MT', Q_FS']
    rw [hF, hC]
    norm_num

end NonVacuity

end Cslib.Crypto.FAEST
