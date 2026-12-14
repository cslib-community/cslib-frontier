/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.TargetCollision
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.ReplaceRow
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds and sharpness witnesses for inaccessible entropy

Provides finite-control recovery bridges, unconditional end-to-end concrete inequalities, explicit
finite-control `Game.SuccWithin` transfers (without constructed-reduction premises), `< 1`
operating-regime criteria, and concrete sharpness witnesses across the
`CslibFrontier/Crypto/Computational/InaccessibleEntropy` hierarchy (`Basic.lean`,
`Repetition.lean`, `EntropyReduction.lean`, `Amplify.lean`, `OneWay.lean`, and
`TargetCollision.lean`).

## Cost models and scope

* **Finite-control recovery (`..._of_controlWithin`):** Bridges finite-control
  `ControlTime.WithinControlProfile` bounds (`WithinWordAdversaryControl`,
  `WithinTargetCollisionControl`) back to uniform strict-PPT asymptotic security for
  `accessibleEscapeGame`, `InaccessibleEntropyFamily`, `randomCollisionGame`,
  `ShrinkingCollisionGrid`, and `TargetCollisionResistantOn`.
* **Unconditional composition and amplification inequalities (`succProbability_..._le`):**
  Derives explicit per-adversary concrete inequalities for parallel-repeated hash shrinkage
  (`succProbability_repShrunkHash_randomCollision_le`), HHRVW STEPS 1–3 gap amplification
  (`succProbability_ampShrunkHash_randomCollision_le`), and `rompelHash`
  (`succProbability_targetCollisionGame_rompelHash_le`).
* **Explicit finite-control transfers (`..._controlWithin`):** Realizes
  `sanitizeWordCollisionFinder`, `repEscapeInverter`, `shrunkHashEscapeInverter`,
  `repShrunkHashEscapeInverter`, `rompelBaseInverter`, and `uowhfTreeAdversary` (`rompelHash` to
  `rompelCompression`) inside fixed additive `(kGlue, sGlue, c, d)` `wordReductionControlProfile`
  overheads independent of the adversary and security parameter, deriving `Game.SuccWithin`
  transfers without caller-supplied constructed-reduction premises. For
  `rompelCompressionInverter`, whose `ShoupComposition` stages encapsulate a private decoder,
  encapsulate a private decoder, `succProbability_targetCollisionGame_rompelCompression_le` and
  `succProbability_targetCollisionGame_rompelHash_le` state the unconditional per-adversary
  concrete inequalities directly.
* **Operating regime and sharpness:** States explicit `< 1` operating conditions (including
  `5 ≤ n` for HHRVW amplification's `(4 * n + 6) * 2⁻¹ ^ n` error surface) together with
  unconditional sharpness counterexamples (minimal-accessible escape, zero-gap full-fiber
  non-escapability, finite-domain pigeonhole colliding pairs, leading-bit collisions, and
  `> 2 ^ n` tree-capacity overflow on `rompelHash`). Combine the `= 1` / `≥ ε` bounds directly
  with `Game.SuccWithin.not_of_lt` in `CslibFrontier/Crypto/Game/Concrete.lean` to refute any
  incompatible concrete security claim.

## Main definitions

* `Cslib.Crypto.WithinWordAdversaryControl`, `Cslib.Crypto.WithinTargetCollisionControl`:
  finite-control `ControlProfile` predicates for word-level adversaries and two-stage
  `TargetCollisionFinder`s.
* `Cslib.Crypto.wordReductionStep2`, `Cslib.Crypto.wordReductionSteps`,
  `Cslib.Crypto.wordReductionControlProfile`: finite-control `sample`/`prepare`/post-processing
  step schedule and profile transformation.
* `Cslib.Crypto.ampConcreteGoodIdx`: explicit concrete HHRVW candidate-grid truncation index
  computed at a single security parameter from the `accessibleSetExpectation` threshold.
* `Cslib.Crypto.repShrunkHashEscapeInverter`, `Cslib.Crypto.rompelHashInverter`: explicit composed
  reduction adversaries for `repEvalWord` + `shrunkHashEvalWord` and `rompelHash`.
* `Cslib.Crypto.flipHeadWordAdversary`, `Cslib.Crypto.pairCollisionInverter`: uniform strict-PPT
  sharpness adversaries.

## Main results

* `Cslib.Crypto.negligible_accessibleEscapeGame_of_controlWithin`,
  `Cslib.Crypto.inaccessibleEntropyFamilyOfControlWithin`,
  `Cslib.Crypto.negligible_randomCollisionGame_of_controlWithin`,
  `Cslib.Crypto.shrinkingCollisionGridOfControlWithin`,
  `Cslib.Crypto.targetCollisionResistantOn_of_controlWithin`: finite-control concrete-to-asymptotic
  recovery bridges.
* `Cslib.Crypto.succProbability_targetCollisionGame_rompelHash_le`,
  `Cslib.Crypto.succProbability_repShrunkHash_randomCollision_le`,
  `Cslib.Crypto.succProbability_ampShrunkHash_randomCollision_le`: unconditional concrete bounds.
* `Cslib.Crypto.succWithin_accessibleEscapeGame_sanitize_controlWithin`,
  `Cslib.Crypto.succWithin_accessibleEscapeGame_rep_controlWithin`,
  `Cslib.Crypto.succWithin_randomCollisionGame_shrunkHash_controlWithin`,
  `Cslib.Crypto.succWithin_repShrunkHash_randomCollision_controlWithin`,
  `Cslib.Crypto.succWithin_ampShrunkHash_randomCollision_controlWithin`,
  `Cslib.Crypto.succWithin_accessibleEscapeGame_rompelBase_controlWithin`,
  `Cslib.Crypto.succWithin_targetCollisionGame_rompelHash_of_compression_controlWithin`:
  self-contained finite-control `Game.SuccWithin` transfers without constructed-reduction
  premises.
* `Cslib.Crypto.repShrunkHash_err_lt_one_of_quarters`,
  `Cslib.Crypto.ampShrunkHash_err_lt_one_of_five_le`,
  `Cslib.Crypto.succWithin_targetCollisionGame_rompelCompression_lt_one`,
  `Cslib.Crypto.succWithin_targetCollisionGame_rompelHash_lt_one`: explicit `< 1` operating-regime
  criteria.
* `Cslib.Crypto.succProbability_accessibleEscapeGame_flipHead_eq_one`,
  `Cslib.Crypto.succProbability_accessibleEscapeGame_singleton_const_eq_one`,
  `Cslib.Crypto.succProbability_accessibleEscapeGame_fullFiber_eq_zero`,
  `Cslib.Crypto.succProbability_randomCollisionGame_pair_ge`,
  `Cslib.Crypto.exists_colliding_pair_of_lt_inLen`,
  `Cslib.Crypto.succProbability_randomCollisionGame_flipHead_eq_one`,
  `Cslib.Crypto.succProbability_targetCollisionGame_rompelHash_overflow_eq_one`,
  `Cslib.Crypto.succProbability_targetCollisionGame_rompelHash_fixedOverflow_eq_one`: sharp
  concrete lower and upper bounds.

## References

* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*][HHRVW2020]
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*][Rompel1990]
* [V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*][Shoup2000]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Probability.ControlTime Cslib.BitString.LinearHash Finset ProbComp
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section FiniteControlRecovery

/-! ### Finite-control predicates and concrete-to-asymptotic recovery -/

/-- A word-level adversary `A : ℕ → List Bool → ProbComp (List Bool)` runs within finite-control
profile `B` (`B.tapes`, `B.states`, `B.profile`) on `encProd encUnary encBits (n, zWord)`. -/
abbrev WithinWordAdversaryControl (n : ℕ) (B : ControlProfile)
    (A : ℕ → List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits n B fun p => A p.1 p.2

/-- A two-stage `TargetCollisionFinder` satisfies the paired finite-control profiles `(B₁, B₂)`
when `choose` runs within `B₁` and `find` runs within `B₂`. -/
abbrev WithinTargetCollisionControl (n : ℕ) (B : ControlProfile × ControlProfile)
    (adversary : TargetCollisionFinder) : Prop :=
  WithinControlProfile encUnary (encProd encBits encBits) n B.1 adversary.choose ∧
    WithinControlProfile (encProd encUnary (encProd encBits encBits)) encBits n B.2
      fun p => match p with | (m, st, K) => adversary.find m st K

/-- Recover uniform strict-PPT `accessibleEscapeGame` negligibility from finite-control
`WithinWordAdversaryControl` bounds whose error surface is negligible for every polynomially
bounded step profile. -/
theorem negligible_accessibleEscapeGame_of_controlWithin
    {evalWord : ℕ → List Bool → List Bool} {inLen : ℕ → ℕ}
    {accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n))
      WithinWordAdversaryControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ A : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n)) := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hconc n b A (hw n)

/-- Construct an `InaccessibleEntropyFamily` from uniform polynomial-time parameters, an eventual
`1 / denom n` entropy gap, and concrete `WithinWordAdversaryControl` escape bounds. -/
def inaccessibleEntropyFamilyOfControlWithin
    (inLen outLen denom : ℕ → ℕ) (evalWord : ℕ → List Bool → List Bool)
    (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdenom : ComputableInPolyTime denom encUnary encUnary)
    (hdenomPos : ∀ n, 1 ≤ denom n)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlen : ∀ n z, z.length = inLen n → (evalWord n z).length = outLen n)
    (hself : ∀ n z, z ∈ accSet n z)
    (hsub : ∀ n z, accSet n z ⊆
      fiberSet (wordToFinMap (inLen n) (outLen n) (evalWord n))
        (wordToFinMap (inLen n) (outLen n) (evalWord n) z))
    (hgap : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      accessibleSetExpectation (accSet n) ≤
        PMF.conditionalEntropy
          ((PMF.uniformOfFintype (BitString (inLen n))).map fun z =>
            (wordToFinMap (inLen n) (outLen n) (evalWord n) z, z)) -
          1 / (denom n : ℝ))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n))
      WithinWordAdversaryControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    InaccessibleEntropyFamily where
  inLen := inLen
  outLen := outLen
  denom := denom
  evalWord := evalWord
  accSet := accSet
  polyTime_inLen := hin
  polyTime_outLen := hout
  polyTime_denom := hdenom
  denom_pos := hdenomPos
  polyTime_evalWord := heval
  length_evalWord := hlen
  self_mem_accSet := hself
  accSet_subset_fiber := hsub
  eventually_entropy_gap := hgap
  escape_negligible := negligible_accessibleEscapeGame_of_controlWithin hconc hneg

/-- Recover uniform strict-PPT `randomCollisionGame` negligibility from finite-control
`WithinWordAdversaryControl` bounds whose error surface is negligible for every polynomially
bounded step profile. -/
theorem negligible_randomCollisionGame_of_controlWithin
    {evalWord : ℕ → List Bool → List Bool} {inLen : ℕ → ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun A n => ProbComp.eval (randomCollisionGame evalWord inLen A n))
      WithinWordAdversaryControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ A : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (randomCollisionGame evalWord inLen A n)) := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hconc n b A (hw n)

/-- Construct a `ShrinkingCollisionGrid` when every finite-control profile `B` with a
polynomially bounded step schedule admits an in-range candidate sequence `goodIdx` satisfying a
negligible `Game.SuccWithin` bound on `randomCollisionGame` against all
`WithinWordAdversaryControl · B` adversaries. -/
def shrinkingCollisionGridOfControlWithin
    (inLen outLen shrinkLen gridCount : ℕ → ℕ)
    (evalGrid : ℕ → ℕ → List Bool → List Bool)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hshrink : ComputableInPolyTime shrinkLen encUnary encUnary)
    (hgrid : ComputableInPolyTime gridCount encUnary encUnary)
    (heval : ComputableInPolyTime (fun ⟨n, q, raw⟩ => evalGrid n q raw)
      (encProd encUnary (encProd encUnary encBits)) encBits)
    (hgridPos : ∀ n, 1 ≤ gridCount n)
    (hshrinkPos : ∀ n, 1 ≤ shrinkLen n)
    (hleOut : ∀ n, n + 1 ≤ outLen n)
    (haddShrink : ∀ n, outLen n + shrinkLen n = inLen n)
    (hlen : ∀ n q raw, (evalGrid n q raw).length = outLen n)
    (hgood : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∃ goodIdx : ℕ → ℕ, ∃ ε : ℕ → ℝ≥0,
        (∀ n, goodIdx n < gridCount n) ∧
        Negligible ε ∧
        ∀ n A, WithinWordAdversaryControl n B A →
          Game.succProbability (ProbComp.eval
            (randomCollisionGame (fun k => evalGrid k (goodIdx k)) inLen A n)) ≤ ε n) :
    ShrinkingCollisionGrid where
  inLen := inLen
  outLen := outLen
  shrinkLen := shrinkLen
  gridCount := gridCount
  evalGrid := evalGrid
  polyTime_inLen := hin
  polyTime_outLen := hout
  polyTime_shrinkLen := hshrink
  polyTime_gridCount := hgrid
  polyTime_evalGrid := heval
  gridCount_pos := hgridPos
  shrinkLen_pos := hshrinkPos
  le_outLen := hleOut
  outLen_add_shrink := haddShrink
  length_evalGrid := hlen
  exists_good_candidate A hA := by
    obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
    obtain ⟨goodIdx, ε, hlt, hneg, hbound⟩ := hgood b hb
    exact ⟨goodIdx, hlt, negligible_of_le hneg fun n => hbound n A (hw n)⟩

/-- Recover `TargetCollisionResistantOn` from paired finite-control `WithinTargetCollisionControl`
bounds whose error surface is negligible whenever both stage step profiles are polynomially
bounded. -/
theorem targetCollisionResistantOn_of_controlWithin
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {ε : ℕ → ControlProfile × ControlProfile → ℝ≥0}
    (hTCR : Game.SuccWithin (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      WithinTargetCollisionControl ε)
    (hneg : ∀ b₁ b₂ : ControlProfile,
      PolynomiallyBounded b₁.profile → PolynomiallyBounded b₂.profile →
      Negligible fun n => ε n (b₁, b₂)) :
    TargetCollisionResistantOn keyLen H valid := by
  refine TargetCollisionResistantOn.of_negligible fun adversary hadv => ?_
  obtain ⟨b₁, hb₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hadv.choose
  obtain ⟨b₂, hb₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hadv.find
  exact negligible_of_le (hneg b₁ b₂ hb₁ hb₂) fun n =>
    hTCR n (b₁, b₂) adversary ⟨hw₁ n, hw₂ n⟩

end FiniteControlRecovery

section UnconditionalComposition

/-! ### Unconditional concrete composition and amplification bounds -/

/-- End-to-end uniform reduction adversary from `targetCollisionGame` on `rompelHash G` to
`randomCollisionGame` on `G`, composing `uowhfTreeAdversary` with `rompelCompressionInverter`. -/
@[expose]
noncomputable def rompelHashInverter (G : ShrinkingCollisionGrid) (maxBlocks : ℕ → ℕ)
    (adversary : TargetCollisionFinder) : ℕ → List Bool → ProbComp (List Bool) :=
  rompelCompressionInverter G
    (uowhfTreeAdversary (rompelCompression G).eval (rompelCompression G).keyLen
      (rompelCompression G).blockLen maxBlocks adversary)

/-- Uniform strict-PPT certificate for `rompelHashInverter`. -/
theorem isPPT_rompelHashInverter (G : ShrinkingCollisionGrid) {maxBlocks : ℕ → ℕ}
    {adversary : TargetCollisionFinder}
    (hmax : ComputableInPolyTime maxBlocks encUnary encUnary) (ha : adversary.IsPPT) :
    IsPPT encBits (rompelHashInverter G maxBlocks adversary) :=
  isPPT_rompelCompressionInverter G
    (isPPT_uowhfTreeAdversary (rompelCompression G).polyTime
      (rompelCompression G).keyLen_polyTime (rompelCompression G).blockLen_polyTime hmax ha)

/-- **Unconditional end-to-end concrete inequality for `rompelHash G`**: at any `1 ≤ n` with
`1 ≤ maxBlocks n` and `maxBlocks n < 2 ^ n`, any `qStar < G.gridCount n`, and any
`TargetCollisionFinder` satisfying `WithinMsgLen` within `(maxBlocks n, 2 ^ n - 1)`, the target
collision probability of `rompelHash G` is at most
`dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
  dyadicSize (rompelCascadeSteps G n)`
times the `randomCollisionGame` probability of `rompelHashInverter G maxBlocks adversary` on
candidate `qStar`. -/
theorem succProbability_targetCollisionGame_rompelHash_le
    (G : ShrinkingCollisionGrid) {maxBlocks : ℕ → ℕ}
    (adversary : TargetCollisionFinder) {n qStar : ℕ}
    (hM_ge : n ≤ (rompelCompression G).blockLen n)
    (hB : 1 ≤ maxBlocks n) (hmax_lt : maxBlocks n < 2 ^ n)
    (hqStar : qStar < G.gridCount n)
    (hmsg : adversary.WithinMsgLen (rompelHash G).keyLen n (maxBlocks n, 2 ^ n - 1)) :
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true)
        adversary n)) ≤
      (dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
        dyadicSize (rompelCascadeSteps G n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (randomCollisionGame (fun k => G.evalGrid k qStar) G.inLen
            (rompelHashInverter G maxBlocks adversary) n)) := by
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let treeAdv := uowhfTreeAdversary (rompelCompression G).eval (rompelCompression G).keyLen
    (rompelCompression G).blockLen maxBlocks adversary
  have htree := succProbability_targetCollisionGame_uowhfTreeHash_le
    (h := (rompelCompression G).eval) (keyLen := (rompelCompression G).keyLen)
    (blockLen := (rompelCompression G).blockLen) (maxBlocks := maxBlocks)
    adversary n hM_ge hB
    (fun k x hk hx => (rompelCompression G).length_eq n k x hk hx)
    (fun choice hc => ⟨hmsg.1 choice hc, (hmsg.1 choice hc).trans_lt hmax_lt⟩)
    (fun choice hc K hK m₁ hm => (hmsg.2 choice hc K hK m₁ hm).trans_lt (by omega))
  have hcomp := succProbability_targetCollisionGame_rompelCompression_le G treeAdv hqStar
  change Game.succProbability (ProbComp.eval
    (targetCollisionGame (fun m => (m + 1) * (rompelCompression G).keyLen m)
      (uowhfTreeHash (rompelCompression G).eval (rompelCompression G).keyLen
        (rompelCompression G).blockLen) (fun _ _ => true) adversary n)) ≤ _
  refine (htree.trans (mul_le_mul_of_nonneg_left hcomp zero_le)).trans_eq ?_
  dsimp only [rompelHashInverter, treeAdv]
  ring

/-- Composed uniform reduction adversary from `randomCollisionGame` on the repeated+shrunk hash
construction (`repEvalWord` + `shrunkHashEvalWord`) back to single-copy `accessibleEscapeGame`. -/
@[expose]
noncomputable def repShrunkHashEscapeInverter (t inLen₀ outLen₀ s : ℕ → ℕ)
    (B : ℕ → List Bool → ProbComp (List Bool)) : ℕ → List Bool → ProbComp (List Bool) :=
  repEscapeInverter t inLen₀
    (shrunkHashEscapeInverter (fun k => t k * inLen₀ k) (fun k => t k * outLen₀ k) s B)

/-- Plain uniform strict-PPT certificate for `repShrunkHashEscapeInverter`. -/
theorem isPPT_repShrunkHashEscapeInverter {t inLen₀ outLen₀ s : ℕ → ℕ}
    {B : ℕ → List Bool → ProbComp (List Bool)}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (hout₀ : ComputableInPolyTime outLen₀ encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : IsPPT encBits B) :
    IsPPT encBits (repShrunkHashEscapeInverter t inLen₀ outLen₀ s B) :=
  isPPT_repEscapeInverter ht hin₀
    (isPPT_shrunkHashEscapeInverter (by fun_prop) (by fun_prop) hs hB)

/-- **Unconditional composed concrete inequality for repeated+shrunk hashing** (combining
`shrunkHash_randomCollision_le`, `repEscape_le_dyadicSize_mul_escape`, and the Hoeffding tail
bounds `repBitAccessibleSet_logb_card_ge_prob` and `repEvalWord_realSampleEntropy_le_prob`). -/
theorem succProbability_repShrunkHash_randomCollision_le
    (t inLen₀ outLen₀ j s : ℕ → ℕ)
    (evalWord₀ : ℕ → List Bool → List Bool)
    (L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n)))
    (B : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ)
    (ht : 0 < t n) (hin₀ : 0 < inLen₀ n)
    (hs : s n ≤ inputHashInLen (t n * inLen₀ n))
    (hself : ∀ x, x ∈ L₀ n x)
    (hlen₀ : ∀ u : List Bool, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    {Δ A_max K_min : ℝ} (hΔ : 0 ≤ Δ)
    (hA_max : (t n : ℝ) * accessibleSetExpectation (L₀ n) + Δ ≤ A_max)
    (hK_min : K_min ≤
      (t n : ℝ) * PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (inLen₀ n))).map
        fun z => (wordToFinMap (inLen₀ n) (outLen₀ n) (evalWord₀ n) z, z)) - Δ) :
    (Game.succProbability (ProbComp.eval
      (randomCollisionGame
        (fun k => shrunkHashEvalWord (t k * inLen₀ k) (t k * outLen₀ k)
          (repEvalWord (t k) (inLen₀ k) (evalWord₀ k)) (j k) (s k))
        (fun k => shrunkHashInLen (t k * inLen₀ k) (t k * outLen₀ k) (s k)) B n)) : ℝ) ≤
      (dyadicSize (t n) : ℝ) *
        (Game.succProbability (ProbComp.eval
          (accessibleEscapeGame evalWord₀ inLen₀ L₀
            (repShrunkHashEscapeInverter t inLen₀ outLen₀ s B) n)) : ℝ) +
      Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
      (2 : ℝ) ^ (A_max - (min (j n) (t n * inLen₀ n) : ℝ)) +
      (2 : ℝ) ^ (s n) *
        (Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
          (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min)) := by
  let n₁ (k : ℕ) : ℕ := t k * inLen₀ k
  let m₁ (k : ℕ) : ℕ := t k * outLen₀ k
  let eval₁ (k : ℕ) : List Bool → List Bool := repEvalWord (t k) (inLen₀ k) (evalWord₀ k)
  let L₁ (k : ℕ) := repBitAccessibleSet (t k) (inLen₀ k) (L₀ k)
  have hshrunk := shrunkHash_randomCollision_le n₁ m₁ j s eval₁ L₁ B n hs
    (fun u _ => length_repEvalWord hlen₀ u) A_max K_min
  have hrep := repEscape_le_dyadicSize_mul_escape t inLen₀ outLen₀ evalWord₀ L₀
    (shrunkHashEscapeInverter n₁ m₁ s B) n hlen₀
  have htail_acc :
      ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
        {z | A_max ≤ Real.logb 2 #(L₁ n z)}).toReal ≤
        Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) :=
    (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
      (PMF.toOuterMeasure_mono _ fun _ ⟨hz, _⟩ => hA_max.trans hz)).trans
      (repBitAccessibleSet_logb_card_ge_prob (t n) (inLen₀ n) ht hin₀ (L₀ n) hself hΔ)
  have htail_ent :
      ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
        {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (eval₁ n)) z ≤ K_min}).toReal ≤
        Real.exp (-2 * Δ ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) :=
    (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
      (PMF.toOuterMeasure_mono _ fun _ ⟨hz, _⟩ => le_trans hz hK_min)).trans
      (repEvalWord_realSampleEntropy_le_prob ht hin₀ hlen₀ hΔ)
  have hpow2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (s n) := by positivity
  calc
    (Game.succProbability (ProbComp.eval
        (randomCollisionGame
          (fun k => shrunkHashEvalWord (n₁ k) (m₁ k) (eval₁ k) (j k) (s k))
          (fun k => shrunkHashInLen (n₁ k) (m₁ k) (s k)) B n)) : ℝ)
      ≤ (Game.succProbability (ProbComp.eval
            (accessibleEscapeGame eval₁ n₁ L₁ (shrunkHashEscapeInverter n₁ m₁ s B) n)) : ℝ) +
          ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
            {z | A_max ≤ Real.logb 2 #(L₁ n z)}).toReal +
          (2 : ℝ) ^ (A_max - (min (j n) (n₁ n) : ℝ)) +
          (2 : ℝ) ^ (s n) *
            (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
              {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (eval₁ n)) z ≤ K_min}).toReal +
              (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min)) := hshrunk
    _ ≤ _ := by
        refine add_le_add
          (add_le_add
            (add_le_add hrep htail_acc)
            (le_of_eq (by dsimp only [n₁]; push_cast; rfl)))
          (mul_le_mul_of_nonneg_left
            (add_le_add htail_ent (le_of_eq (by dsimp only [n₁]; push_cast; rfl)))
            hpow2_nonneg)

/-- Explicit concrete HHRVW candidate-grid truncation index at parameter `n` for an
`AdversaryInaccessibleEntropyFamily` `F` and accessible-set family `accSet`. -/
@[expose] noncomputable def ampConcreteGoodIdx (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n)))
    (n : ℕ) : ℕ :=
  Nat.floor (((ampReps F n : ℝ) * accessibleSetExpectation (accSet n)) / (ampSlack F n : ℝ)) + 3

private theorem le_ampSlack_concrete (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) :
    3 * (n + 2) ≤ ampSlack F n :=
  (Nat.le_mul_of_pos_right _ (F.denom_pos n)).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))

private theorem ampReps_pos_concrete (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) :
    0 < ampReps F n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (F.denom_pos n))
    (lt_of_lt_of_le (by omega) (le_ampSlack_concrete F n))

/-- Whenever `accSet n` exhibits the `1 / F.denom n` entropy gap, `ampConcreteGoodIdx F accSet n`
lies strictly inside `[0, ampGridCount F n)`. -/
theorem ampConcreteGoodIdx_lt_ampGridCount (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n))) {n : ℕ}
    (hgap : accessibleSetExpectation (accSet n) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - 1 / (F.denom n : ℝ)) :
    ampConcreteGoodIdx F accSet n < ampGridCount F n := by
  have hk_le : PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map
      fun z => (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) ≤ F.inLen n :=
    (PMF.conditionalEntropy_le_log_card _).trans_eq (by simp [Real.logb_pow])
  have hD_pos : (0 : ℝ) < F.denom n := Nat.cast_pos.2 (F.denom_pos n)
  have hΔ_pos : (0 : ℝ) < ampSlack F n :=
    Nat.cast_pos.2 (lt_of_lt_of_le (by omega) (le_ampSlack_concrete F n))
  refine Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.floor_le_of_le (n := 6 * F.denom n * F.inLen n) ?_) 3) ?_
  · dsimp only [ampReps]
    push_cast
    rw [mul_assoc, mul_comm (ampSlack F n : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hΔ_pos.ne']
    gcongr
    linarith [hgap, div_pos zero_lt_one hD_pos]
  · rw [ampGridCount, mul_add]
    linarith [F.denom_pos n]

private theorem ampConcrete_gap_and_hw₀_ne
    (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n))) {n : ℕ}
    (hgap : accessibleSetExpectation (accSet n) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - 1 / (F.denom n : ℝ)) :
    F.inLen n ≠ 0 ∧
      6 * (ampSlack F n : ℝ) ≤
        (ampReps F n : ℝ) *
          (PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
            (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) -
            accessibleSetExpectation (accSet n)) ∧
      -2 * (ampSlack F n : ℝ) ^ 2 / ((ampReps F n : ℝ) * (F.inLen n : ℝ) ^ 2) ≤ -(n : ℝ) := by
  let t := ampReps F n
  let w₀ := F.inLen n
  let Δ := ampSlack F n
  let k₀ := PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString w₀)).map fun z =>
    (wordToFinMap w₀ (F.outLen n) (F.evalWord n) z, z))
  have hD_pos : (0 : ℝ) < F.denom n := Nat.cast_pos.2 (F.denom_pos n)
  have hw₀_ne : w₀ ≠ 0 := fun h0 => by
    have hk : k₀ ≤ (w₀ : ℝ) :=
      (PMF.conditionalEntropy_le_log_card _).trans_eq (by simp [Real.logb_pow])
    linarith [accessibleSetExpectation_nonneg (accSet n), hgap, div_pos zero_lt_one hD_pos,
      (Nat.cast_eq_zero (R := ℝ)).mpr h0]
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) (le_ampSlack_concrete F n))
  have hgap_scaled : 6 * (Δ : ℝ) ≤ (t : ℝ) * (k₀ - accessibleSetExpectation (accSet n)) := by
    have hmul : 6 * (Δ : ℝ) = (t : ℝ) * (1 / (F.denom n : ℝ)) := by
      simp only [t, Δ, ampReps, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hD_pos.ne']
    exact hmul.le.trans (mul_le_mul_of_nonneg_left (by linarith [hgap]) (Nat.cast_nonneg t))
  have hhoeff : -2 * (Δ : ℝ) ^ 2 / ((t : ℝ) * (w₀ : ℝ) ^ 2) ≤ -(n : ℝ) := by
    have ht : (t : ℝ) = 6 * (F.denom n : ℝ) * (Δ : ℝ) := by push_cast [t, ampReps]; rfl
    have hD : (1 : ℝ) ≤ F.denom n := by exact_mod_cast F.denom_pos n
    have hw : (1 : ℝ) ≤ w₀ := by exact_mod_cast Nat.pos_of_ne_zero hw₀_ne
    rw [div_le_iff₀ (by rw [ht]; positivity)]
    have hkey : (n : ℝ) * ((t : ℝ) * (w₀ : ℝ) ^ 2) ≤ 2 * (Δ : ℝ) ^ 2 := calc
      (n : ℝ) * ((t : ℝ) * (w₀ : ℝ) ^ 2)
        ≤ ((n : ℝ) + 2) * ((6 * (F.denom n : ℝ) * (Δ : ℝ)) * ((w₀ : ℝ) + 1) ^ 2) := by
            rw [← ht]; gcongr <;> nlinarith
      _ = 2 * (Δ : ℝ) ^ 2 := by dsimp only [Δ, w₀, ampSlack]; push_cast; ring
    linarith
  exact ⟨hw₀_ne, hgap_scaled, hhoeff⟩

private theorem ampConcrete_tails_sum_le
    (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n))) {n : ℕ}
    (hgap_scaled : 6 * (ampSlack F n : ℝ) ≤
      (ampReps F n : ℝ) *
        (PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
          (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) -
          accessibleSetExpectation (accSet n)))
    (hhoeff : -2 * (ampSlack F n : ℝ) ^ 2 /
      ((ampReps F n : ℝ) * (F.inLen n : ℝ) ^ 2) ≤ -(n : ℝ)) :
    Real.exp (-2 * (ampSlack F n : ℝ) ^ 2 / ((ampReps F n : ℝ) * (F.inLen n : ℝ) ^ 2)) +
      (2 : ℝ) ^ ((ampReps F n : ℝ) * accessibleSetExpectation (accSet n) + (ampSlack F n : ℝ) -
        (min (ampConcreteGoodIdx F accSet n * ampSlack F n) (ampReps F n * F.inLen n) : ℝ)) +
      (2 : ℝ) ^ ampShrinkLen n *
        (Real.exp (-2 * (ampSlack F n : ℝ) ^ 2 /
            ((ampReps F n : ℝ) * (F.inLen n : ℝ) ^ 2)) +
          (2 : ℝ) ^ ((min (ampConcreteGoodIdx F accSet n * ampSlack F n)
              (ampReps F n * F.inLen n) : ℝ) -
            ((ampReps F n : ℝ) * PMF.conditionalEntropy
                ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
                  (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) -
              (ampSlack F n : ℝ)))) ≤
      (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n := by
  let t := ampReps F n; let w₀ := F.inLen n; let Δ := ampSlack F n
  let a₀ := accessibleSetExpectation (accSet n)
  let k₀ := PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString w₀)).map fun z =>
    (wordToFinMap w₀ (F.outLen n) (F.evalWord n) z, z))
  have hk₀_le : k₀ ≤ (w₀ : ℝ) :=
    (PMF.conditionalEntropy_le_log_card _).trans_eq (by simp [Real.logb_pow])
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) (le_ampSlack_concrete F n))
  let qFloor := Nat.floor (((t : ℝ) * a₀) / (Δ : ℝ))
  have hfloor_le : (qFloor : ℝ) * (Δ : ℝ) ≤ (t : ℝ) * a₀ :=
    (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (accessibleSetExpectation_nonneg _)) hΔ_pos.le))
  have hlt_floor_succ : (t : ℝ) * a₀ < ((qFloor : ℝ) + 1) * (Δ : ℝ) :=
    (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
  let j₀ : ℕ := ampConcreteGoodIdx F accSet n * Δ
  have hj₀_real : (j₀ : ℝ) = ((qFloor : ℝ) + 3) * (Δ : ℝ) := by
    simp only [j₀, ampConcreteGoodIdx, t, a₀, Δ, qFloor]; push_cast; ring
  have hmin_eq : (min j₀ (t * w₀) : ℝ) = (j₀ : ℝ) := min_eq_left <| by
    have hmul := mul_sub (t : ℝ) k₀ a₀; cast_nlinarith [hk₀_le, hgap_scaled]
  have htail := Real.exp_le_half_pow n hhoeff
  have hpow_in : (2 : ℝ) ^ ((t : ℝ) * a₀ + (Δ : ℝ) - (min j₀ (t * w₀) : ℝ)) ≤ (1 / 2 : ℝ) ^ n :=
    Real.two_rpow_le_half_pow n (by rw [hmin_eq]; cast_linarith [le_ampSlack_concrete F n])
  have hpow_out :
      (2 : ℝ) ^ ((min j₀ (t * w₀) : ℝ) - ((t : ℝ) * k₀ - (Δ : ℝ))) ≤ (1 / 2 : ℝ) ^ n := by
    have hmul := mul_sub (t : ℝ) k₀ a₀
    exact Real.two_rpow_le_half_pow n
      (by rw [hmin_eq]; cast_linarith [le_ampSlack_concrete F n, hgap_scaled])
  have hout_term :
      (2 : ℝ) ^ ampShrinkLen n *
        (Real.exp (-2 * (Δ : ℝ) ^ 2 / ((t : ℝ) * (w₀ : ℝ) ^ 2)) +
          (2 : ℝ) ^ ((min j₀ (t * w₀) : ℝ) - ((t : ℝ) * k₀ - (Δ : ℝ)))) ≤
        4 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
    have h2s : (2 : ℝ) ^ ampShrinkLen n ≤ 2 * (n + 1) := by exact_mod_cast two_pow_ampShrinkLen_le n
    exact (mul_le_mul h2s (add_le_add htail hpow_out) (by positivity) (by positivity)).trans_eq
      (by ring)
  dsimp only [t, w₀, j₀, Δ, a₀, k₀] at htail hpow_in hout_term
  simp only [Nat.cast_mul] at hpow_in hout_term
  linarith [htail, hpow_in, hout_term]

/-- **Unconditional concrete HHRVW gap-amplification inequality** (`[HHRVW2020]`, Section 5.1.5,
STEPS 1–3, pp. 30–31): at any security parameter `n` where `accSet n` witnesses the
`1 / F.denom n` entropy gap, `randomCollisionGame` on candidate `ampConcreteGoodIdx F accSet` has
success probability at most `dyadicSize (ampReps F n)` times the single-copy escape probability of
`repShrunkHashEscapeInverter` plus `((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n`. -/
theorem succProbability_ampShrunkHash_randomCollision_le
    (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n)))
    {n : ℕ} (hself : ∀ z, z ∈ accSet n z)
    (hgap : accessibleSetExpectation (accSet n) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - 1 / (F.denom n : ℝ))
    (B : ℕ → List Bool → ProbComp (List Bool)) :
    Game.succProbability (ProbComp.eval
      (randomCollisionGame
        (fun k => shrunkHashEvalWord (ampRepInLen F k) (ampRepOutLen F k)
          (ampRepEvalWord F k) (ampConcreteGoodIdx F accSet k * ampSlack F k) (ampShrinkLen k))
        (fun k => shrunkHashInLen (ampRepInLen F k) (ampRepOutLen F k) (ampShrinkLen k)) B n)) ≤
      (dyadicSize (ampReps F n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (accessibleEscapeGame F.evalWord F.inLen accSet
            (repShrunkHashEscapeInverter (ampReps F) F.inLen F.outLen ampShrinkLen B) n)) +
      ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  obtain ⟨hw₀_ne, hgap_scaled, hhoeff⟩ := ampConcrete_gap_and_hw₀_ne F accSet hgap
  have hs_le : ampShrinkLen n ≤ inputHashInLen (ampReps F n * F.inLen n) := by
    have h1 : 1 ≤ 6 * F.denom n * F.inLen n := by
      nlinarith [F.denom_pos n, Nat.pos_of_ne_zero hw₀_ne]
    have h2 : ampSlack F n ≤ ampReps F n * F.inLen n :=
      (Nat.le_mul_of_pos_left _ h1).trans_eq (by dsimp only [ampReps]; ring)
    have := le_ampSlack_concrete F n; have := ampShrinkLen_le n
    unfold inputHashInLen; omega
  have hcomp := succProbability_repShrunkHash_randomCollision_le (ampReps F) F.inLen F.outLen
    (fun k => ampConcreteGoodIdx F accSet k * ampSlack F k) ampShrinkLen F.evalWord accSet B n
    (ampReps_pos_concrete F n) (Nat.pos_of_ne_zero hw₀_ne) hs_le hself
    (fun u hu => F.length_evalWord n u hu)
    (A_max := (ampReps F n : ℝ) * accessibleSetExpectation (accSet n) + (ampSlack F n : ℝ))
    (K_min := (ampReps F n : ℝ) * PMF.conditionalEntropy
      ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - (ampSlack F n : ℝ))
    (Nat.cast_nonneg _) le_rfl le_rfl
  have htail_sum := ampConcrete_tails_sum_le F accSet hgap_scaled hhoeff
  have hn_eq : ampRepInLen F n = ampReps F n * F.inLen n := ite_eq_right hw₀_ne
  have hm_eq : ampRepOutLen F n = ampReps F n * F.outLen n := ite_eq_right hw₀_ne
  have he_eq : ampRepEvalWord F n = repEvalWord (ampReps F n) (F.inLen n) (F.evalWord n) :=
    funext fun _ => ite_eq_right hw₀_ne
  rw [← NNReal.coe_le_coe]
  simp only [randomCollisionGame, hn_eq, hm_eq, he_eq]
  dsimp only [randomCollisionGame] at hcomp; simp only [Nat.cast_mul] at hcomp
  calc
    (Game.succProbability (ProbComp.eval _) : ℝ) ≤ _ := hcomp
    _ ≤ (dyadicSize (ampReps F n) : ℝ) * (Game.succProbability (ProbComp.eval
            (accessibleEscapeGame F.evalWord F.inLen accSet
              (repShrunkHashEscapeInverter (ampReps F) F.inLen F.outLen ampShrinkLen B) n)) :
            ℝ) + (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n := by linarith [htail_sum]
    _ = _ := by push_cast; ring

end UnconditionalComposition

section FiniteControlTransfers

/-! ### Explicit finite-control `WithinControlProfile` transfers -/

/-- Second-stage step envelope for `wordReductionSteps`: covers `keep` + `prepare` with reduction
constants `(c, d)` ahead of an inner program with step schedule `t`. -/
@[expose] def wordReductionStep2 (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Explicit step schedule achieved by a `sample`/`prepare`/post-processing word reduction with
polynomial glue constants `(c, d)` wrapping an adversary profile `t`. -/
@[expose] def wordReductionSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (seqTime (fun m => 2 * gluePoly c d m) (wordReductionStep2 c d t)) (gluePoly c d)

/-- Finite-control profile lifted across `sample`/`prepare`/post-processing reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def wordReductionControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := wordReductionSteps c d B.profile

/-- Polynomial closure of `wordReductionSteps`. -/
theorem polynomiallyBounded_wordReductionSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) : PolynomiallyBounded (wordReductionSteps c d t) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hs2 : PolynomiallyBounded (wordReductionStep2 c d t) :=
    (((PolynomiallyBounded.const 3).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  exact polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg) hs2) hg

private theorem wordReductionStep2_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (wordReductionStep2 c d t) := by
  intro _ _ h
  have h₁ := gluePoly_mono_right c d h
  have h₂ := stepEnvelope_mono t h₁
  simp only [wordReductionStep2]
  omega

private theorem exists_keep_prep_controlTime {α β : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd input output) (tp + t₀) (sp + s₀)
        (fun a => wordReductionStep2 c d T (input a).length)
        (fun a => (fun b => (a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {γ} {output} {program} {tp} {sp} {T} hprog => ?_⟩
  have hc := h2 (h1 hprog)
  refine hc.mono (by omega) (by omega) fun a => ?_
  have h₁_le := gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
    (le_refl (input a).length)
  have h₂_le := gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
    (le_refl (input a).length)
  have hstep := stepEnvelope_mono T h₁_le
  simp only [wordReductionStep2]
  omega

private theorem exists_wordReduction_controlTime
    {α β γ δ ζ : Type}
    {encX : α ↪ List Bool} {encS : β ↪ List Bool}
    {encMid : γ ↪ List Bool} {encOut : δ ↪ List Bool} {encFinal : ζ ↪ List Bool}
    {samp : α → ProbComp β} {prep : α × β → γ} {post : (α × β) × δ → ProbComp ζ}
    (hsamp : IsPPTOn encX encS samp)
    (hprep : ComputableInPolyTime prep (encProd encX encS) encMid)
    (hpost : IsPPTOn (encProd (encProd encX encS) encOut) encFinal post) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : γ → ProbComp δ),
        WithinControlProfile encMid encOut n B program →
        WithinControlProfile encX encFinal n (wordReductionControlProfile kGlue sGlue c d B)
          (fun a => do
            let s ← samp a
            let r ← program (prep (a, s))
            post ((a, s), r)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_prep_controlTime hprep
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_computesInControlTimeOn_of_isPPTOn hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + t₂ + t₁ + 4, s₁ + s₂ + s₃ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B program hB => ?_⟩
  have hfirst : ComputesInControlTimeOn encX (encProd encX encS) t₁ s₁
      (fun a => 2 * gluePoly c d (encX a).length)
      (fun a => (fun s => (a, s)) <$> samp a) :=
    hfirst₀.mono le_rfl le_rfl fun _ =>
      Nat.mul_le_mul_left 2
        (gluePoly_mono (Nat.le_add_right c₁ c₂ |>.trans (Nat.le_add_right _ c₃))
          (Nat.le_add_right d₁ d₂ |>.trans (Nat.le_add_right _ d₃)) le_rfl)
  have hsecond : ComputesInControlTimeOn (encProd encX encS)
      (encProd (encProd encX encS) encOut) (B.tapes + t₂) (B.states + s₂)
      (fun z => wordReductionStep2 c d B.profile (encProd encX encS z).length)
      (fun z => (fun r => (z, r)) <$> program (prep z)) :=
    (h2 hB).mono le_rfl le_rfl fun z => by
      have ha := gluePoly_mono
        (show c₂ ≤ c by omega) (show d₂ ≤ d by omega) (le_refl (encProd encX encS z).length)
      have hb := stepEnvelope_mono B.profile ha
      simp only [wordReductionStep2]
      omega
  have h12 := hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (wordReductionStep2_mono c d B.profile) hsecond
  have hthird : ComputesInControlTimeOn (encProd (encProd encX encS) encOut) encFinal t₃ s₃
      (fun z => gluePoly c d (encProd (encProd encX encS) encOut z).length) post :=
    h3.mono le_rfl le_rfl fun _ =>
      gluePoly_mono (show c₃ ≤ c by omega) (show d₃ ≤ d by omega) le_rfl
  have hcomb := h12.bind_seqTime (gluePoly_mono_right c d) hthird
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [wordReductionControlProfile]; omega
  · dsimp only [wordReductionControlProfile]; omega
  simp only [pmf_norm, Function.comp_def]

private theorem exists_withinWordAdversaryControl_reduction
    {β : Type} {encS : β ↪ List Bool}
    {samp : ℕ × List Bool → ProbComp β}
    {prep : (ℕ × List Bool) × β → ℕ × List Bool}
    {post : ((ℕ × List Bool) × β) × List Bool → ProbComp (List Bool)}
    (hsamp : IsPPTOn (encProd encUnary encBits) encS samp)
    (hprep : ComputableInPolyTime prep (encProd (encProd encUnary encBits) encS)
      (encProd encUnary encBits))
    (hpost : IsPPTOn (encProd (encProd (encProd encUnary encBits) encS) encBits) encBits post)
    {inv : (ℕ → List Bool → ProbComp (List Bool)) → ℕ → List Bool → ProbComp (List Bool)}
    (hinv : ∀ A n zWord,
      ProbComp.eval (inv A n zWord) =
        ProbComp.eval (do
          let s ← samp (n, zWord)
          let r ← (fun p => A p.1 p.2) (prep ((n, zWord), s))
          post (((n, zWord), s), r))) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinWordAdversaryControl n B A →
        WithinWordAdversaryControl n (wordReductionControlProfile kGlue sGlue c d B) (inv A) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hred⟩ := exists_wordReduction_controlTime hsamp hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  exact (hred n B (fun p => A p.1 p.2) hA).congr fun p => (hinv A p.1 p.2).symm

/-- Explicit finite-control lift for `sanitizeWordCollisionFinder`: fixed overheads `(kGlue, sGlue,
c, d)` lift every `WithinWordAdversaryControl` adversary cleanly without constructed-reduction
premises. -/
theorem exists_withinControlProfile_sanitizeWordCollisionFinder {inLen : ℕ → ℕ}
    {evalWord : ℕ → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinWordAdversaryControl n B A →
        WithinWordAdversaryControl n (wordReductionControlProfile kGlue sGlue c d B)
          (sanitizeWordCollisionFinder inLen evalWord A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBool fun _ => pure false := by
    realize_ppt
  have hprep : ComputableInPolyTime (fun z : (ℕ × List Bool) × Bool => z.1)
      (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) := by
    fun_prop
  have _ := hinLen
  have _ := heval
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Bool) × List Bool =>
        q.2.length == inLen q.1.1.1 && evalWord q.1.1.1 q.2 == evalWord q.1.1.1 q.1.1.2)
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBool := by
    polytime
  have hpost : IsPPTOn (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits
      fun q =>
        pure (if q.2.length == inLen q.1.1.1 && evalWord q.1.1.1 q.2 == evalWord q.1.1.1 q.1.1.2
          then q.2 else q.1.1.2) :=
    (ComputableInPolyTime.ite hcond (by fun_prop) (by fun_prop)).isPPTOn
  exact exists_withinWordAdversaryControl_reduction hsamp hprep hpost fun A n zWord => by
    simp only [sanitizeWordCollisionFinder, pmf_norm]

/-- **Self-contained finite-control sanitization transfer**: any `Game.SuccWithin` bound holding
against finite-control word collision finders (`IsWordCollisionFinder`) lifts unconditionally to all
`WithinWordAdversaryControl` adversaries with fixed `(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_accessibleEscapeGame_sanitize_controlWithin
    {inLen : ℕ → ℕ} {evalWord : ℕ → List Bool → List Bool}
    {accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hself : ∀ n z, z ∈ accSet n z)
    (hSan : ∀ n B A, IsWordCollisionFinder inLen evalWord A →
      WithinWordAdversaryControl n B A →
      Game.succProbability (ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n)) ≤
        ε n B) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun A n => ProbComp.eval (accessibleEscapeGame evalWord inLen accSet A n))
        WithinWordAdversaryControl
        fun n B => ε n (wordReductionControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_sanitizeWordCollisionFinder hinLen heval
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  dsimp only
  rw [← accessibleEscapeGame_sanitizeWordCollisionFinder evalWord inLen accSet A n (hself n)]
  exact hSan n _ _ (isWordCollisionFinder_sanitizeWordCollisionFinder inLen evalWord A)
    (hmap n B A hA)

/-- Explicit finite-control lift for `repEscapeInverter`: fixed overheads `(kGlue, sGlue, c, d)`
lift every `WithinWordAdversaryControl` adversary cleanly without constructed-reduction premises. -/
theorem exists_withinControlProfile_repEscapeInverter {t inLen₀ : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinWordAdversaryControl n B A →
        WithinWordAdversaryControl n (wordReductionControlProfile kGlue sGlue c d B)
          (repEscapeInverter t inLen₀ A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encUnary encBits)
      fun p : ℕ × List Bool => do
        let idx ← sampleDyadicIndex (t p.1)
        let dummy ← BitString.sampleList (t p.1 * inLen₀ p.1)
        return (idx, dummy) := by
    have := isPPTOn_sampleDyadicIndex (ht.comp (.fst encUnary encBits))
    realize_ppt
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
        (z.1.1, BitString.replaceRow (inLen₀ z.1.1) (t z.1.1) z.2.1
          (z.1.2.take (inLen₀ z.1.1)) z.2.2))
      (encProd (encProd encUnary encBits) (encProd encUnary encBits))
      (encProd encUnary encBits) := by realize_ppt
  exact exists_withinWordAdversaryControl_reduction hsamp hprep
    (post := fun q => pure (BitString.listRow (inLen₀ q.1.1.1) q.1.2.1 q.2))
    (by realize_ppt) fun A n zWord => by
      simp only [repEscapeInverter, pmf_norm]

/-- **Self-contained finite-control parallel-repetition transfer** (`[HHRVW2020]`, Lemma 5.3(ii)):
lifts a single-copy `accessibleEscapeGame` `Game.SuccWithin` bound under
`WithinWordAdversaryControl` to `t`-fold parallel repetition with loss `dyadicSize (t n)` and fixed
`(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_accessibleEscapeGame_rep_controlWithin
    {t inLen₀ outLen₀ : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (evalWord₀ : ℕ → List Bool → List Bool)
    (L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n)))
    (hlen : ∀ n u, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSingle : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord₀ inLen₀ L₀ A n))
      WithinWordAdversaryControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (accessibleEscapeGame
            (fun k => repEvalWord (t k) (inLen₀ k) (evalWord₀ k))
            (fun k => t k * inLen₀ k)
            (fun k => repBitAccessibleSet (t k) (inLen₀ k) (L₀ k)) A n))
        WithinWordAdversaryControl
        fun n B =>
          (dyadicSize (t n) : ℝ≥0) * ε n (wordReductionControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_repEscapeInverter ht hin₀
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hreal := repEscape_le_dyadicSize_mul_escape t inLen₀ outLen₀ evalWord₀ L₀ A n (hlen n)
  have hbound := NNReal.coe_le_coe.mpr
    (hSingle n _ (repEscapeInverter t inLen₀ A) (hmap n B A hA))
  exact_mod_cast hreal.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

/-- Explicit finite-control lift for `shrunkHashEscapeInverter`: fixed overheads `(kGlue, sGlue,
c, d)` lift every `WithinWordAdversaryControl` adversary cleanly without constructed-reduction
premises. -/
theorem exists_withinControlProfile_shrunkHashEscapeInverter {n₁ m₁ s : ℕ → ℕ}
    (hn₁ : ComputableInPolyTime n₁ encUnary encUnary)
    (hm₁ : ComputableInPolyTime m₁ encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinWordAdversaryControl n B A →
        WithinWordAdversaryControl n (wordReductionControlProfile kGlue sGlue c d B)
          (shrunkHashEscapeInverter n₁ m₁ s A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      fun p : ℕ × List Bool => do
        let inSeed ← BitString.sampleList (n₁ p.1 * n₁ p.1)
        let outSeed ← BitString.sampleList
          (outHashLen (n₁ p.1) (s p.1) * inputHashOutLen (n₁ p.1) (m₁ p.1))
        return (inSeed, outSeed) := by
    realize_ppt [outHashLen, inputHashOutLen, inputHashInLen]
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (List Bool × List Bool) =>
        (z.1.1, BitString.listRow (n₁ z.1.1) 0 z.1.2 ++ z.2.1 ++ z.2.2))
      (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encUnary encBits) := by
    realize_ppt
  have hpost : IsPPTOn
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits) encBits
      fun q => pure (q.2.take (n₁ q.1.1.1)) := by
    realize_ppt
  exact exists_withinWordAdversaryControl_reduction hsamp hprep hpost fun A n zWord => by
    simp only [shrunkHashEscapeInverter, pmf_norm]

/-- **Self-contained finite-control shrunk-hash transfer** (`[HHRVW2020]`, Lemmas 5.4–5.5):
transfers an `accessibleEscapeGame` `Game.SuccWithin` bound under `WithinWordAdversaryControl` to
`randomCollisionGame` on `shrunkHashEvalWord` with fixed `(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_randomCollisionGame_shrunkHash_controlWithin
    {n₁ m₁ j s : ℕ → ℕ}
    (hn₁ : ComputableInPolyTime n₁ encUnary encUnary)
    (hm₁ : ComputableInPolyTime m₁ encUnary encUnary)
    (hsCap : ∀ n, s n ≤ inputHashInLen (n₁ n))
    (hsPoly : ComputableInPolyTime s encUnary encUnary)
    (evalWord₁ : ℕ → List Bool → List Bool)
    (L₁ : (n : ℕ) → BitString (n₁ n) → Finset (BitString (n₁ n)))
    (hlen₁ : ∀ n u, u.length = n₁ n → (evalWord₁ n u).length = m₁ n)
    (A_max K_min : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hEsc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord₁ n₁ L₁ A n))
      WithinWordAdversaryControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (n₁ k) (m₁ k) (evalWord₁ k) (j k) (s k))
            (fun k => shrunkHashInLen (n₁ k) (m₁ k) (s k)) B n))
        WithinWordAdversaryControl
        fun n B =>
          ε n (wordReductionControlProfile kGlue sGlue c d B) +
            Real.toNNReal (
              ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
                {z | A_max n ≤ Real.logb 2 #(L₁ n z)}).toReal +
              (2 : ℝ) ^ (A_max n - (min (j n) (n₁ n) : ℝ)) +
              (2 : ℝ) ^ (s n) *
                (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
                  {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (evalWord₁ n)) z ≤
                    K_min n}).toReal +
                  (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min n))) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_shrunkHashEscapeInverter hn₁ hm₁ hsPoly
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hshrunk := shrunkHash_randomCollision_le n₁ m₁ j s evalWord₁ L₁ A n
    (hsCap n) (hlen₁ n) (A_max n) (K_min n)
  have hesc := NNReal.coe_le_coe.mpr
    (hEsc n _ (shrunkHashEscapeInverter n₁ m₁ s A) (hmap n B A hA))
  have hreal :
      (Game.succProbability (ProbComp.eval
        (randomCollisionGame
          (fun k => shrunkHashEvalWord (n₁ k) (m₁ k) (evalWord₁ k) (j k) (s k))
          (fun k => shrunkHashInLen (n₁ k) (m₁ k) (s k)) A n)) : ℝ) ≤
      (ε n (wordReductionControlProfile kGlue sGlue c d B) : ℝ) +
        (Real.toNNReal (
          ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
            {z | A_max n ≤ Real.logb 2 #(L₁ n z)}).toReal +
          (2 : ℝ) ^ (A_max n - (min (j n) (n₁ n) : ℝ)) +
          (2 : ℝ) ^ (s n) *
            (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
              {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (evalWord₁ n)) z ≤
                K_min n}).toReal +
              (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min n))) : ℝ) := by
    have htail_le := Real.le_coe_toNNReal (
      ((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
        {z | A_max n ≤ Real.logb 2 #(L₁ n z)}).toReal +
      (2 : ℝ) ^ (A_max n - (min (j n) (n₁ n) : ℝ)) +
      (2 : ℝ) ^ (s n) *
        (((PMF.uniformOfFintype (BitString (n₁ n))).toOuterMeasure
          {z | realSampleEntropy (wordToFinMap (n₁ n) (m₁ n) (evalWord₁ n)) z ≤
            K_min n}).toReal +
          (2 : ℝ) ^ ((min (j n) (n₁ n) : ℝ) - K_min n)))
    linarith [hshrunk, hesc, htail_le]
  exact_mod_cast hreal

/-- Explicit finite-control lift for `repShrunkHashEscapeInverter`: composes
`exists_withinControlProfile_shrunkHashEscapeInverter` and
`exists_withinControlProfile_repEscapeInverter` with fixed overheads `(k₁, s₁, c₁, d₁)` and
`(k₂, s₂, c₂, d₂)`. -/
theorem exists_withinControlProfile_repShrunkHashEscapeInverter
    {t inLen₀ outLen₀ s : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (hout₀ : ComputableInPolyTime outLen₀ encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinWordAdversaryControl n B A →
        WithinWordAdversaryControl n
          (wordReductionControlProfile k₂ s₂ c₂ d₂ (wordReductionControlProfile k₁ s₁ c₁ d₁ B))
          (repShrunkHashEscapeInverter t inLen₀ outLen₀ s A) := by
  have hmul₁ : ComputableInPolyTime (fun k => t k * inLen₀ k) encUnary encUnary := by
    have := ht; have := hin₀; realize_ppt
  have hmul₂ : ComputableInPolyTime (fun k => t k * outLen₀ k) encUnary encUnary := by
    have := ht; have := hout₀; realize_ppt
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hS⟩ :=
    exists_withinControlProfile_shrunkHashEscapeInverter hmul₁ hmul₂ hs
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hR⟩ :=
    exists_withinControlProfile_repEscapeInverter ht hin₀
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA =>
    hR n _ _ (hS n B A hA)⟩

/-- **Self-contained finite-control composed repeated+shrunk transfer**: transfers a single-copy
`accessibleEscapeGame` `Game.SuccWithin` bound under `WithinWordAdversaryControl` directly to
`randomCollisionGame` on `shrunkHashEvalWord` over `repEvalWord`, with fixed control overheads and
additive Hoeffding + universal-hash tails. -/
theorem succWithin_repShrunkHash_randomCollision_controlWithin
    {t inLen₀ outLen₀ j s : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hin₀ : ComputableInPolyTime inLen₀ encUnary encUnary)
    (hout₀ : ComputableInPolyTime outLen₀ encUnary encUnary)
    (hsPoly : ComputableInPolyTime s encUnary encUnary)
    (htPos : ∀ n, 0 < t n) (hinPos : ∀ n, 0 < inLen₀ n)
    (hsCap : ∀ n, s n ≤ inputHashInLen (t n * inLen₀ n))
    (evalWord₀ : ℕ → List Bool → List Bool)
    (L₀ : (n : ℕ) → BitString (inLen₀ n) → Finset (BitString (inLen₀ n)))
    (hself : ∀ n x, x ∈ L₀ n x)
    (hlen₀ : ∀ n u, u.length = inLen₀ n → (evalWord₀ n u).length = outLen₀ n)
    (Δ A_max K_min : ℕ → ℝ) (hΔ : ∀ n, 0 ≤ Δ n)
    (hA_max : ∀ n, (t n : ℝ) * accessibleSetExpectation (L₀ n) + Δ n ≤ A_max n)
    (hK_min : ∀ n, K_min n ≤
      (t n : ℝ) * PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (inLen₀ n))).map
        fun z => (wordToFinMap (inLen₀ n) (outLen₀ n) (evalWord₀ n) z, z)) - Δ n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hEsc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame evalWord₀ inLen₀ L₀ A n))
      WithinWordAdversaryControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (t k * inLen₀ k) (t k * outLen₀ k)
              (repEvalWord (t k) (inLen₀ k) (evalWord₀ k)) (j k) (s k))
            (fun k => shrunkHashInLen (t k * inLen₀ k) (t k * outLen₀ k) (s k)) B n))
        WithinWordAdversaryControl
        fun n B =>
          (dyadicSize (t n) : ℝ≥0) *
            ε n (wordReductionControlProfile k₂ s₂ c₂ d₂
              (wordReductionControlProfile k₁ s₁ c₁ d₁ B)) +
          Real.toNNReal (
            Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
            (2 : ℝ) ^ (A_max n - (min (j n) (t n * inLen₀ n) : ℝ)) +
            (2 : ℝ) ^ (s n) *
              (Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
                (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min n))) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinControlProfile_repShrunkHashEscapeInverter ht hin₀ hout₀ hsPoly
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA => ?_⟩
  have hcomp := succProbability_repShrunkHash_randomCollision_le t inLen₀ outLen₀ j s evalWord₀ L₀
    A n (htPos n) (hinPos n) (hsCap n) (hself n) (hlen₀ n) (hΔ n) (hA_max n) (hK_min n)
  have hesc := NNReal.coe_le_coe.mpr (hEsc n _ _ (hmap n B A hA))
  have hreal :
      (Game.succProbability (ProbComp.eval
        (randomCollisionGame
          (fun k => shrunkHashEvalWord (t k * inLen₀ k) (t k * outLen₀ k)
            (repEvalWord (t k) (inLen₀ k) (evalWord₀ k)) (j k) (s k))
          (fun k => shrunkHashInLen (t k * inLen₀ k) (t k * outLen₀ k) (s k)) A n)) : ℝ) ≤
      (dyadicSize (t n) : ℝ) *
        (ε n (wordReductionControlProfile k₂ s₂ c₂ d₂
          (wordReductionControlProfile k₁ s₁ c₁ d₁ B)) : ℝ) +
      (Real.toNNReal (
        Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
        (2 : ℝ) ^ (A_max n - (min (j n) (t n * inLen₀ n) : ℝ)) +
        (2 : ℝ) ^ (s n) *
          (Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
            (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min n))) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hesc (Nat.cast_nonneg (dyadicSize (t n)))
    have htail := Real.le_coe_toNNReal (
      Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
      (2 : ℝ) ^ (A_max n - (min (j n) (t n * inLen₀ n) : ℝ)) +
      (2 : ℝ) ^ (s n) *
        (Real.exp (-2 * Δ n ^ 2 / ((t n : ℝ) * (inLen₀ n : ℝ) ^ 2)) +
          (2 : ℝ) ^ ((min (j n) (t n * inLen₀ n) : ℝ) - K_min n)))
    linarith [hcomp, hmul, htail]
  exact_mod_cast hreal

/-- **Self-contained finite-control HHRVW gap-amplification transfer** (`[HHRVW2020]`, Theorem 5.1,
STEPS 1–3, pp. 30–31): transfers a single-copy `accessibleEscapeGame` `Game.SuccWithin` bound under
`WithinWordAdversaryControl` to candidate `ampConcreteGoodIdx F accSet` with loss
`dyadicSize (ampReps F n)` and explicit exponential error `((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2) ^ n`
above the gap threshold `N₀`. -/
theorem succWithin_ampShrunkHash_randomCollision_controlWithin
    (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n)))
    (hself : ∀ n z, z ∈ accSet n z) {N₀ : ℕ}
    (hgap : ∀ n ≥ N₀, accessibleSetExpectation (accSet n) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - 1 / (F.denom n : ℝ))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hEsc : Game.SuccWithin
      (fun A n => ProbComp.eval (accessibleEscapeGame F.evalWord F.inLen accSet A n))
      WithinWordAdversaryControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun B n => ProbComp.eval
          (randomCollisionGame
            (fun k => shrunkHashEvalWord (ampRepInLen F k) (ampRepOutLen F k)
              (ampRepEvalWord F k) (ampConcreteGoodIdx F accSet k * ampSlack F k)
              (ampShrinkLen k))
            (fun k => shrunkHashInLen (ampRepInLen F k) (ampRepOutLen F k) (ampShrinkLen k))
            B n))
        WithinWordAdversaryControl
        fun n B =>
          if n < N₀ then 1
          else
            (dyadicSize (ampReps F n) : ℝ≥0) *
              ε n (wordReductionControlProfile k₂ s₂ c₂ d₂
                (wordReductionControlProfile k₁ s₁ c₁ d₁ B)) +
            ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  have _ := F.polyTime_inLen
  have _ := F.polyTime_outLen
  have _ := F.polyTime_denom
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinControlProfile_repShrunkHashEscapeInverter
      (computableInPolyTime_ampReps F) F.polyTime_inLen F.polyTime_outLen
      computableInPolyTime_ampShrinkLen
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA => ?_⟩
  dsimp only
  split_ifs with hlt
  · exact Game.succProbability_le_one _
  · have hamp := succProbability_ampShrunkHash_randomCollision_le F accSet (hself n)
      (hgap n (not_lt.mp hlt)) A
    exact hamp.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hEsc n _ _ (hmap n B A hA)) zero_le) le_rfl)

/-- Explicit finite-control lift for `rompelBaseInverter`: fixed overheads `(kGlue, sGlue, c, d)`
lift every `WithinWordAdversaryControl` adversary cleanly without constructed-reduction premises. -/
theorem exists_withinControlProfile_rompelBaseInverter {g : List Bool → List Bool}
    {outLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → List Bool → ProbComp (List Bool)),
        WithinWordAdversaryControl n B A →
        WithinWordAdversaryControl n (wordReductionControlProfile kGlue sGlue c d B)
          (rompelBaseInverter g outLen A) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBits (encProd encBits encBits))
      fun p : ℕ × List Bool => do
        let x ← BitString.sampleList p.1
        let rBits ← BitString.sampleList (rompelTruncWidth p.1)
        let rawSeed ← BitString.sampleList (rompelSeedWidth p.1 (outLen p.1))
        return (x, rBits, rawSeed) := by
    realize_ppt [rompelSeedWidth]
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × (List Bool × List Bool × List Bool) =>
        (z.1.1, z.2.1 ++
          wordAdjustAffineSeed z.1.1 (outLen z.1.1)
            (BitString.boundedBinaryValue z.1.1 z.2.2.1) z.1.2 (g z.2.1) z.2.2.2 ++
          z.2.2.1))
      (encProd (encProd encUnary encBits) (encProd encBits (encProd encBits encBits)))
      (encProd encUnary encBits) := by
    realize_ppt
  have hpost : IsPPTOn
      (encProd (encProd (encProd encUnary encBits)
        (encProd encBits (encProd encBits encBits))) encBits) encBits
      fun q => pure (q.2.take q.1.1.1) := by
    realize_ppt
  exact exists_withinWordAdversaryControl_reduction hsamp hprep hpost fun A n zWord => by
    simp only [rompelBaseInverter, pmf_norm]

/-- **Self-contained finite-control OWF-to-inaccessible-entropy transfer** (`[HHRVW2020]`,
Claim 4.6, pp. 21–22): lifts a `Game.SuccWithin` bound on `inversionGame g` under
`WithinWordAdversaryControl` to `accessibleEscapeGame` on `rompelBaseEvalWord g outLen` with loss
`4 * (n + 1) ^ c₀` and fixed `(kGlue, sGlue, c, d)` overheads. -/
theorem succWithin_accessibleEscapeGame_rompelBase_controlWithin
    {c₀ : ℕ} {g : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ n w, w.length = n → (g w).length = outLen n)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hInv : Game.SuccWithin (fun A n => ProbComp.eval (inversionGame g A n))
      WithinWordAdversaryControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (accessibleEscapeGame (rompelBaseEvalWord g outLen)
            (fun k => rompelBaseInLen k (outLen k)) (rompelAccessibleSet c₀ g outLen) A n))
        WithinWordAdversaryControl
        fun n B => ((4 * (n + 1) ^ c₀ : ℕ) : ℝ≥0) *
          ε n (wordReductionControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_rompelBaseInverter hg houtLen
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => ?_⟩
  have hreal := rompelBase_escape_le_mul_inversion c₀ g outLen A n (hlen n)
  have hinv := NNReal.coe_le_coe.mpr
    (hInv n _ (rompelBaseInverter g outLen A) (hmap n B A hA))
  have hloss : (4 * (n + 1 : ℝ) ^ c₀) = (((4 * (n + 1) ^ c₀ : ℕ) : ℝ≥0) : ℝ) := by
    push_cast
    rfl
  rw [hloss] at hreal
  exact_mod_cast hreal.trans (mul_le_mul_of_nonneg_left hinv (by positivity))

/-- Explicit paired finite-control lift for `uowhfTreeAdversary`: fixed reduction overheads
`(k₁, s₁, c₁, d₁)` (for `choose`) and `(k₂, s₂, c₂, d₂)` (for `find`) lift any
`WithinTargetCollisionControl` adversary cleanly without constructed-reduction premises. -/
theorem exists_withinTargetCollisionControl_uowhfTreeAdversary
    {h : ℕ → List Bool → List Bool → List Bool} {keyLen blockLen maxBlocks : ℕ → ℕ}
    (hh : ComputableInPolyTime (fun ⟨n, k, x⟩ => h n k x) (encKeyedInput encBits) encBits)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hblockLen : ComputableInPolyTime blockLen encUnary encUnary)
    (hmaxBlocks : ComputableInPolyTime maxBlocks encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile × ControlProfile) (adversary : TargetCollisionFinder),
        WithinTargetCollisionControl n B adversary →
        WithinTargetCollisionControl n
          (wordReductionControlProfile k₁ s₁ c₁ d₁ B.1,
            wordReductionControlProfile k₂ s₂ c₂ d₂ B.2)
          (uowhfTreeAdversary h keyLen blockLen maxBlocks adversary) := by
  have _ := uowhfTreeStateDecoder.computableInPolyTime
  have hsamp₁ : IsPPTOn encUnary encUnary fun n => sampleDyadicIndex ((n + 1) * maxBlocks n) :=
    isPPTOn_sampleDyadicIndex (by fun_prop)
  have hprep₁ : ComputableInPolyTime (fun z : ℕ × ℕ => z.1)
      (encProd encUnary encUnary) encUnary := by
    fun_prop
  have hpost₁ : IsPPTOn
      (encProd (encProd encUnary encUnary) (encProd encBits encBits))
      (encProd encBits encBits) fun q => do
        let active := decide (q.1.2 < (q.1.1 + 1) * maxBlocks q.1.1)
        let i := if active then q.1.2 / maxBlocks q.1.1 else 0
        let j := if active then q.1.2 % maxBlocks q.1.1 else 0
        let front ← BitString.sampleList (i * keyLen q.1.1)
        let x₀ := uowhfCandidateInput h q.1.1 (keyLen q.1.1) (blockLen q.1.1) i j front q.2.1
        return (x₀, encUowhfTreeState ⟨active, i, j, front, q.2.2⟩) := by
    realize_ppt
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hchooseRed⟩ :=
    exists_wordReduction_controlTime hsamp₁ hprep₁ hpost₁
  have hsamp₂ : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p : ℕ × List Bool × List Bool =>
        BitString.sampleList ((p.1 - min p.1 (uowhfTreeStateDecoder.decode p.2.1).level) *
          keyLen p.1) := by
    realize_ppt
  have hprep₂ : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool =>
        let s := uowhfTreeStateDecoder.decode z.1.2.1
        (z.1.1, s.state, s.front ++ z.1.2.2 ++ z.2))
      (encProd (encProd encUnary (encProd encBits encBits)) encBits)
      (encProd encUnary (encProd encBits encBits)) := by
    realize_ppt
  have hpost₂ : IsPPTOn
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits) encBits
      fun q =>
        let s := uowhfTreeStateDecoder.decode q.1.1.2.1
        pure (if s.active then
          uowhfCandidateInput h q.1.1.1 (keyLen q.1.1.1) (blockLen q.1.1.1)
            (min q.1.1.1 s.level) s.block s.front q.2
          else []) := by
    realize_ppt
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hfindRed⟩ :=
    exists_wordReduction_controlTime hsamp₂ hprep₂ hpost₂
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A ⟨hB₁, hB₂⟩ => ?_⟩
  refine ⟨(hchooseRed n B.1 A.choose hB₁).congr fun m => ?_,
    (hfindRed n B.2 (fun p => A.find p.1 p.2.1 p.2.2) hB₂).congr fun p => ?_⟩
  · simp only [uowhfTreeAdversary, pmf_norm]
  · simp only [uowhfTreeAdversary, pmf_norm]

/-- **Self-contained finite-control tree-UOWHF transfer (`rompelHash` to `rompelCompression`)**:
inside the `< 2 ^ n` capacity regime of the target adversary's `WithinTargetCollisionControl`
stage profiles (`B.1.profile n ≤ maxBlocks n < 2 ^ n` and stage-2 step envelope `< 2 ^ n`),
a `Game.SuccWithin` bound on `rompelCompression G` lifts unconditionally to `rompelHash G` with
multiplicative loss `dyadicSize ((n + 1) * maxBlocks n)` and fixed overheads (falling back to the
trivial `1` probability bound outside the `< 2 ^ n` tree capacity). -/
theorem succWithin_targetCollisionGame_rompelHash_of_compression_controlWithin
    (G : ShrinkingCollisionGrid) {maxBlocks : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxBlocks encUnary encUnary)
    {ε : ℕ → ControlProfile × ControlProfile → ℝ≥0}
    (hComp : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (rompelCompression G).keyLen (rompelCompression G).eval
          (rompelCompression G).validInput A n))
      WithinTargetCollisionControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true) A n))
        WithinTargetCollisionControl
        fun n B =>
          if 1 ≤ n ∧ 1 ≤ maxBlocks n ∧ maxBlocks n < 2 ^ n ∧ B.1.profile n ≤ maxBlocks n ∧
              stepEnvelope B.2.profile
                (2 * n + 2 * maxBlocks n + (n + 1) * (rompelCompression G).keyLen n + 4) < 2 ^ n
            then
              (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
                ε n (wordReductionControlProfile k₁ s₁ c₁ d₁ B.1,
                  wordReductionControlProfile k₂ s₂ c₂ d₂ B.2)
            else 1 := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinTargetCollisionControl_uowhfTreeAdversary
      (rompelCompression G).polyTime (rompelCompression G).keyLen_polyTime
      (rompelCompression G).blockLen_polyTime hmax
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A ⟨hB₁, hB₂⟩ => ?_⟩
  dsimp only
  split_ifs with hreg
  · obtain ⟨hn, hB_pos, hmax_lt, hprof1, hprof2⟩ := hreg
    have hM_ge : n ≤ (rompelCompression G).blockLen n := le_rompelBlockLen G n
    have hm₀_bound : ∀ choice ∈ (ProbComp.eval (A.choose n)).support,
        choice.1.length ≤ maxBlocks n ∧ choice.1.length < 2 ^ n := by
      intro choice hchoice
      have hlen := hB₁.length_le n hchoice
      simp only [length_encProd, encBits, Function.Embedding.refl_apply, encUnary_apply,
        List.length_replicate] at hlen
      have hle : choice.1.length ≤ maxBlocks n := by omega
      exact ⟨hle, hle.trans_lt hmax_lt⟩
    have hm₁_bound : ∀ choice ∈ (ProbComp.eval (A.choose n)).support,
        ∀ K ∈ (BitString.uniformList ((n + 1) * (rompelCompression G).keyLen n)).support,
        ∀ m₁ ∈ (ProbComp.eval (A.find n choice.2 K)).support,
        m₁.length < 2 ^ n := by
      intro choice hchoice K hK m₁ hm₁
      have hlen₁ := hB₁.length_le n hchoice
      simp only [length_encProd, encBits, Function.Embedding.refl_apply, encUnary_apply,
        List.length_replicate] at hlen₁
      have hst : choice.2.length ≤ maxBlocks n := by omega
      have hK_len : K.length = (n + 1) * (rompelCompression G).keyLen n :=
        BitString.length_of_mem_support_uniformList hK
      have hlen₂ := hB₂.length_le (n, choice.2, K) hm₁
      simp only [length_encProd, encBits, Function.Embedding.refl_apply, encUnary_apply,
        List.length_replicate, hK_len] at hlen₂
      have hinp :
          2 * n + 1 + (2 * choice.2.length + 1 + (n + 1) * (rompelCompression G).keyLen n) ≤
            2 * n + 2 * maxBlocks n + (n + 1) * (rompelCompression G).keyLen n + 4 := by
        omega
      exact (hlen₂.trans (le_stepEnvelope B.2.profile hinp)).trans_lt hprof2
    have htree := succProbability_targetCollisionGame_uowhfTreeHash_le
      (h := (rompelCompression G).eval) (keyLen := (rompelCompression G).keyLen)
      (blockLen := (rompelCompression G).blockLen) (maxBlocks := maxBlocks)
      A n hM_ge hB_pos (fun k x hk hx => (rompelCompression G).length_eq n k x hk hx)
      hm₀_bound hm₁_bound
    have hcomp := hComp n _ _ (hmap n B A ⟨hB₁, hB₂⟩)
    exact htree.trans (mul_le_mul_of_nonneg_left hcomp zero_le)
  · exact Game.succProbability_le_one _

end FiniteControlTransfers

section OperatingRegimes

/-! ### `< 1` operating-regime criteria -/

/-- Sufficient `< 1` operating-regime threshold for the additive concentration and universal-hash
error terms in `succProbability_repShrunkHash_randomCollision_le`: when each of the four error
components stays strictly below `1 / 4`, the total additive error is strictly less than `1`. -/
theorem repShrunkHash_err_lt_one_of_quarters
    {s : ℕ} {tailAcc tailEnt hashIn hashOut : ℝ}
    (h1 : tailAcc < 1 / 4) (h2 : hashIn < 1 / 4)
    (h3 : (2 : ℝ) ^ s * tailEnt < 1 / 4) (h4 : (2 : ℝ) ^ s * hashOut < 1 / 4) :
    tailAcc + hashIn + (2 : ℝ) ^ s * (tailEnt + hashOut) < 1 := by
  linarith [show (2 : ℝ) ^ s * (tailEnt + hashOut) = (2 : ℝ) ^ s * tailEnt + (2 : ℝ) ^ s * hashOut
    by ring]

/-- Explicit `< 1` operating threshold for the HHRVW amplification additive error:
`((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n < 1` for every security parameter `5 ≤ n`. -/
theorem ampShrunkHash_err_lt_one_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n < 1 := by
  have hpow : 4 * n + 6 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Nat.pow_succ]
      omega
  have hreal : (((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) < 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact_mod_cast hpow
  exact hreal

/-- `< 1` operating-regime criterion for `rompelCompression G`: whenever `gridErr` lies strictly
below the reciprocal cascade loss `((dyadicSize (G.gridCount n) *
dyadicSize (rompelCascadeSteps G n) : ℝ≥0))⁻¹`, the transferred concrete bound on
`rompelCompression G` is strictly less than `1`. -/
theorem succWithin_targetCollisionGame_rompelCompression_lt_one
    (G : ShrinkingCollisionGrid) {n : ℕ} {gridErr : ℝ≥0}
    (hlt : gridErr <
      ((dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n) : ℝ≥0))⁻¹) :
    (dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n) : ℝ≥0) * gridErr < 1 := by
  have hpos : (0 : ℝ≥0) <
      (dyadicSize (G.gridCount n) * dyadicSize (rompelCascadeSteps G n) : ℝ≥0) := by
    exact_mod_cast mul_pos (dyadicSize_pos _) (dyadicSize_pos _)
  exact (mul_lt_mul_of_pos_left hlt hpos).trans_eq (mul_inv_cancel₀ hpos.ne')

/-- `< 1` operating-regime criterion for `rompelHash G`: whenever `gridErr` lies strictly below the
reciprocal tree+grid+cascade loss, the transferred concrete bound on `rompelHash G` is strictly less
than `1`. -/
theorem succWithin_targetCollisionGame_rompelHash_lt_one
    (G : ShrinkingCollisionGrid) {maxBlocks : ℕ → ℕ} {n : ℕ} {gridErr : ℝ≥0}
    (hlt : gridErr <
      ((dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
        dyadicSize (rompelCascadeSteps G n) : ℝ≥0))⁻¹) :
    (dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
      dyadicSize (rompelCascadeSteps G n) : ℝ≥0) * gridErr < 1 := by
  have hpos : (0 : ℝ≥0) <
      (dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (G.gridCount n) *
        dyadicSize (rompelCascadeSteps G n) : ℝ≥0) := by
    exact_mod_cast mul_pos (mul_pos (dyadicSize_pos _) (dyadicSize_pos _)) (dyadicSize_pos _)
  exact (mul_lt_mul_of_pos_left hlt hpos).trans_eq (mul_inv_cancel₀ hpos.ne')

end OperatingRegimes

section SharpnessAndRefutations

/-! ### Sharpness witnesses and unconditional lower/upper bounds -/

/-- Shared uniform adversary flipping the leading bit of every input word (`flipHeadBit`). -/
@[expose]
def flipHeadWordAdversary : ℕ → List Bool → ProbComp (List Bool) :=
  fun _ z => pure (flipHeadBit z)

/-- `flipHeadWordAdversary` is uniform strict PPT on `encBits`. -/
theorem isPPT_flipHeadWordAdversary : IsPPT encBits flipHeadWordAdversary := by
  realize_ppt [flipHeadWordAdversary]

/-- Whenever `1 ≤ inLen n` and every `z : BitString (inLen n)` has `flipHeadBit (List.ofFn z)`
colliding outside `accSet n z`, `flipHeadWordAdversary` escapes with exact probability `1`.
Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_accessibleEscapeGame_flipHead_eq_one
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ)
    (accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)))
    {n : ℕ} (hin : 1 ≤ inLen n)
    (hcol : ∀ z : BitString (inLen n),
      evalWord n (flipHeadBit (List.ofFn z)) = evalWord n (List.ofFn z))
    (hnotMem : ∀ z : BitString (inLen n),
      BitString.ofList (inLen n) (flipHeadBit (List.ofFn z)) ∉ accSet n z) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame evalWord inLen accSet flipHeadWordAdversary n)) = 1 := by
  simp only [accessibleEscapeGame, flipHeadWordAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun zWord hz => ?_
  have hzLen : zWord.length = inLen n := BitString.length_of_mem_support_uniformList hz
  have hne : zWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hof : List.ofFn (BitString.ofList (inLen n) zWord) = zWord := BitString.ofFn_ofList hzLen
  have hlen' : (flipHeadBit zWord).length = inLen n :=
    (length_flipHeadBit_of_ne_nil hne).trans hzLen
  have hcol' : evalWord n (flipHeadBit zWord) = evalWord n zWord := by
    simpa only [hof] using hcol (BitString.ofList (inLen n) zWord)
  have hnotMem' :
      BitString.ofList (inLen n) (flipHeadBit zWord) ∉
        accSet n (BitString.ofList (inLen n) zWord) := by
    simpa only [hof] using hnotMem (BitString.ofList (inLen n) zWord)
  exact Game.succProbability_eq_one_iff.mpr
    (congrArg PMF.pure (decide_eq_true ⟨hlen', hcol', hnotMem'⟩))

/-- Unconditional singleton-set sharpness: when `1 ≤ inLen n`, `accSet n z = {z}`, and `evalWord n`
merely preserves collisions under flipping the leading bit, `flipHeadWordAdversary` escapes
`accSet` with probability `1`. -/
theorem succProbability_accessibleEscapeGame_singleton_const_eq_one
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ)
    {n : ℕ} (hin : 1 ≤ inLen n)
    (hcol : ∀ w : List Bool, w.length = inLen n → evalWord n (flipHeadBit w) = evalWord n w) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame evalWord inLen (fun _ z => ({z} : Finset (BitString (inLen _))))
        flipHeadWordAdversary n)) = 1 := by
  refine succProbability_accessibleEscapeGame_flipHead_eq_one evalWord inLen _ hin
    (fun z => hcol (List.ofFn z) List.length_ofFn) fun z => ?_
  rw [mem_singleton]
  intro heq
  have hlist : List.ofFn (BitString.ofList (inLen n) (flipHeadBit (List.ofFn z))) =
      List.ofFn z := congrArg List.ofFn heq
  have hne : (List.ofFn z : List Bool) ≠ [] :=
    List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (by simp; omega))
  rw [BitString.ofFn_ofList ((length_flipHeadBit_of_ne_nil hne).trans List.length_ofFn)] at hlist
  exact (flipHeadBit_ne_self (List.ofFn z)) hlist

/-- Full-fiber accessible sets `L x = fiberSet F (F x)` make escaping impossible
(`succProbability = 0`) for every adversary `A` (tight converse to minimal-accessible sharpness). -/
theorem succProbability_accessibleEscapeGame_fullFiber_eq_zero
    (evalWord : ℕ → List Bool → List Bool) (inLen outLen : ℕ → ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (accessibleEscapeGame evalWord inLen
        (fun k z =>
          fiberSet (wordToFinMap (inLen k) (outLen k) (evalWord k))
            (wordToFinMap (inLen k) (outLen k) (evalWord k) z))
        A n)) = 0 := by
  refine Game.succProbability_eq_zero_iff.mpr ?_
  simp only [accessibleEscapeGame, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun zWord hz => ?_).trans
    (PMF.bind_const _ _)
  have hzLen : zWord.length = inLen n := BitString.length_of_mem_support_uniformList hz
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun raw _ => ?_).trans
    (PMF.bind_const _ _)
  refine congrArg PMF.pure (Bool.eq_false_iff.mpr fun hdec => ?_)
  obtain ⟨hraw, heval, hnot⟩ := of_decide_eq_true hdec
  refine hnot ((mem_fiberSet _ _ _).mpr ?_)
  have hf1 : wordToFinMap (inLen n) (outLen n) (evalWord n) (BitString.ofList (inLen n) raw) =
      BitString.ofList (outLen n) (evalWord n raw) := by
    simp only [wordToFinMap, BitString.ofFn_ofList hraw]
  have hf2 : wordToFinMap (inLen n) (outLen n) (evalWord n) (BitString.ofList (inLen n) zWord) =
      BitString.ofList (outLen n) (evalWord n zWord) := by
    simp only [wordToFinMap, BitString.ofFn_ofList hzLen]
  rw [hf1, hf2, heval]

/-- Pair-swapping uniform adversary for `randomCollisionGame`: maps `z₀` to `z₁` and every other
word to `z₀`. -/
@[expose]
def pairCollisionInverter (z₀ z₁ : List Bool) : ℕ → List Bool → ProbComp (List Bool) :=
  fun _ z => pure (if z == z₀ then z₁ else z₀)

/-- `pairCollisionInverter z₀ z₁` is uniform strict PPT on `encBits`. -/
theorem isPPT_pairCollisionInverter (z₀ z₁ : List Bool) :
    IsPPT encBits (pairCollisionInverter z₀ z₁) := by
  realize_ppt [pairCollisionInverter]

/-- Whenever `z₀ ≠ z₁` are `(inLen n)`-bit words colliding under `evalWord n`,
`pairCollisionInverter z₀ z₁` wins `randomCollisionGame` with probability at least `2 / 2 ^ inLen n`
(on both `z = z₀` and `z = z₁`). -/
theorem succProbability_randomCollisionGame_pair_ge
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ) (n : ℕ)
    {z₀ z₁ : List Bool} (hne : z₀ ≠ z₁) (hz₀ : z₀.length = inLen n) (hz₁ : z₁.length = inLen n)
    (hcol : evalWord n z₀ = evalWord n z₁) :
    (2 : ℝ≥0) / (2 : ℝ≥0) ^ (inLen n) ≤
      Game.succProbability (ProbComp.eval
        (randomCollisionGame evalWord inLen (pairCollisionInverter z₀ z₁) n)) := by
  let S := BitString (inLen n)
  let x₀ : S := BitString.ofList (inLen n) z₀
  let x₁ : S := BitString.ofList (inLen n) z₁
  have hxne : x₀ ≠ x₁ := fun h => hne <| by
    have h2 := congrArg (List.ofFn : S → List Bool) h
    simpa only [x₀, x₁, BitString.ofFn_ofList hz₀, BitString.ofFn_ofList hz₁] using h2
  have heval_eq :
      ProbComp.eval (randomCollisionGame evalWord inLen (pairCollisionInverter z₀ z₁) n) =
        (PMF.uniformOfFintype S).bind fun x =>
          PMF.pure (decide ((if (List.ofFn x == z₀) then z₁ else z₀).length = inLen n ∧
            (if (List.ofFn x == z₀) then z₁ else z₀) ≠ List.ofFn x ∧
            evalWord n (if (List.ofFn x == z₀) then z₁ else z₀) =
              evalWord n (List.ofFn x))) := by
    have hmap : BitString.uniformList (inLen n) =
        (PMF.uniformOfFintype S).map (List.ofFn : S → List Bool) := rfl
    simp only [randomCollisionGame, pairCollisionInverter, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList, hmap, PMF.bind_map, Function.comp_def]
    rfl
  rw [heval_eq, Game.succProbability_uniform]
  have hx₀_true :
      decide ((if List.ofFn x₀ == z₀ then z₁ else z₀).length = inLen n ∧
        (if List.ofFn x₀ == z₀ then z₁ else z₀) ≠ List.ofFn x₀ ∧
        evalWord n (if List.ofFn x₀ == z₀ then z₁ else z₀) = evalWord n (List.ofFn x₀)) = true := by
    have hof₀ : List.ofFn x₀ = z₀ := BitString.ofFn_ofList hz₀
    simp only [hof₀, beq_self_eq_true, ↓reduceIte, hz₁, hcol.symm]
    exact decide_eq_true ⟨trivial, hne.symm, trivial⟩
  have hx₁_true :
      decide ((if List.ofFn x₁ == z₀ then z₁ else z₀).length = inLen n ∧
        (if List.ofFn x₁ == z₀ then z₁ else z₀) ≠ List.ofFn x₁ ∧
        evalWord n (if List.ofFn x₁ == z₀ then z₁ else z₀) = evalWord n (List.ofFn x₁)) = true := by
    have hof₁ : List.ofFn x₁ = z₁ := BitString.ofFn_ofList hz₁
    simp only [hof₁, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte, hz₀, hcol]
    exact decide_eq_true ⟨trivial, hne, trivial⟩
  have hsum :
      (2 : ℝ≥0) ≤ ∑ a : S,
        if decide ((if List.ofFn a == z₀ then z₁ else z₀).length = inLen n ∧
            (if List.ofFn a == z₀ then z₁ else z₀) ≠ List.ofFn a ∧
            evalWord n (if List.ofFn a == z₀ then z₁ else z₀) =
              evalWord n (List.ofFn a)) = true
          then (1 : ℝ≥0) else 0 := by
    have hpair := Finset.add_le_sum (s := Finset.univ)
      (f := fun a : S =>
        if decide ((if List.ofFn a == z₀ then z₁ else z₀).length = inLen n ∧
            (if List.ofFn a == z₀ then z₁ else z₀) ≠ List.ofFn a ∧
            evalWord n (if List.ofFn a == z₀ then z₁ else z₀) =
              evalWord n (List.ofFn a)) = true
          then (1 : ℝ≥0) else 0)
      (fun _ _ => zero_le) (Finset.mem_univ x₀) (Finset.mem_univ x₁) hxne
    rw [hx₀_true, hx₁_true] at hpair
    simpa only [↓reduceIte, one_add_one_eq_two] using hpair
  have hpure (b : Bool) : Game.succProbability (PMF.pure b) = if b then (1 : ℝ≥0) else 0 := by
    cases b <;> simp [Game.succProbability]
  simp_rw [hpure]
  have hcard : (Fintype.card S : ℝ≥0) = (2 : ℝ≥0) ^ (inLen n) := by
    simp [S]
  rw [hcard]
  exact div_le_div_of_nonneg_right hsum zero_le

/-- Concrete pigeonhole collision existence for any length-shrinking map (`outLen < inLen`):
every candidate `q` of a `ShrinkingCollisionGrid` (or any shrinking evaluator) admits distinct
`(inLen n)`-bit inputs `z₀ ≠ z₁` colliding under `wordToFinMap`. -/
theorem exists_colliding_pair_of_lt_inLen
    {inLen outLen : ℕ} (hlt : outLen < inLen) (f : BitString inLen → BitString outLen) :
    ∃ z₀ z₁ : BitString inLen, z₀ ≠ z₁ ∧ f z₀ = f z₁ := by
  have hcard : Fintype.card (BitString outLen) < Fintype.card (BitString inLen) := by
    simpa [BitString.card] using Nat.pow_lt_pow_right Nat.one_lt_two hlt
  obtain ⟨z₀, z₁, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact ⟨z₀, z₁, hne, heq⟩

/-- Whenever `1 ≤ inLen n` and `evalWord n` is invariant under flipping the leading bit on
`(inLen n)`-bit words, `flipHeadWordAdversary` wins `randomCollisionGame` with exact
probability `1`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)` with
`ε n r < 1`. -/
theorem succProbability_randomCollisionGame_flipHead_eq_one
    (evalWord : ℕ → List Bool → List Bool) (inLen : ℕ → ℕ)
    {n : ℕ} (hin : 1 ≤ inLen n)
    (hcol : ∀ w : List Bool, w.length = inLen n → evalWord n (flipHeadBit w) = evalWord n w) :
    Game.succProbability (ProbComp.eval
      (randomCollisionGame evalWord inLen flipHeadWordAdversary n)) = 1 := by
  simp only [randomCollisionGame, flipHeadWordAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    pure_bind, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun xWord hx => ?_
  have hxLen : xWord.length = inLen n := BitString.length_of_mem_support_uniformList hx
  have hneNil : xWord ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen' : (flipHeadBit xWord).length = inLen n :=
    (length_flipHeadBit_of_ne_nil hneNil).trans hxLen
  exact Game.succProbability_eq_one_iff.mpr
    (congrArg PMF.pure (decide_eq_true ⟨hlen', flipHeadBit_ne_self xWord, hcol xWord hxLen⟩))

/-- **Tree-capacity overflow sharpness on `rompelHash G`**: `treeOverflowFinder` breaks
`rompelHash G` with probability `1` at every security parameter `n : ℕ` (beyond the `< 2 ^ n`
tree-leaf capacity). Combine with `Game.SuccWithin.not_of_lt` to refute any admitting `(Within, ε)`
with `ε n r < 1`. -/
theorem succProbability_targetCollisionGame_rompelHash_overflow_eq_one
    (G : ShrinkingCollisionGrid) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true)
        treeOverflowFinder n)) = 1 :=
  succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one
    (rompelCompression G).eval (rompelCompression G).keyLen (rompelCompression G).blockLen n

/-- **Fixed-parameter uniform strict-PPT overflow sharpness on `rompelHash G`**: for any fixed
`n₀ : ℕ`, the uniform strict-PPT `fixedTreeOverflowFinder n₀` breaks `rompelHash G` at `n = n₀`
with probability `1`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n₀ r < 1`. -/
theorem succProbability_targetCollisionGame_rompelHash_fixedOverflow_eq_one
    (G : ShrinkingCollisionGrid) (n₀ : ℕ) :
    Game.succProbability (ProbComp.eval
      (targetCollisionGame (rompelHash G).keyLen (rompelHash G).eval (fun _ _ => true)
        (fixedTreeOverflowFinder n₀) n₀)) = 1 :=
  succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one
    (rompelCompression G).eval (rompelCompression G).keyLen (rompelCompression G).blockLen n₀

end SharpnessAndRefutations

end Cslib.Crypto
