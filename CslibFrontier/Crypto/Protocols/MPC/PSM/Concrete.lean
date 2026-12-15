/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CDS
public import CslibFrontier.Crypto.Protocols.MPC.PSM
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Concrete
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Statistical Security, Randomness-Perturbation Stability, and Lower Bounds for `MPC.PSM`

This module develops concrete-security, statistical-relaxation, and lower-bound theory for
Private Simultaneous Messages (`PSMScheme` in `CslibFrontier/Crypto/Protocols/MPC/PSM.lean`,
`#11047`):

1. **Statistical `(δ, ε)` PSM, `withRandDist` perturbation, and games (`Game.SuccWithin`,
   `Game.IndistinguishableWithin`):**
   * `PSMScheme.IsApproxCorrect` and `PSMScheme.IsStatisticallyPrivate`: `CloseTo` statistical
     correctness (`δ`) and simulation privacy (`ε`), coinciding with `IsCorrect` and
     `IsPerfectlyPrivate` at `0` and satisfying the `ε`-to-`2 * ε` pairwise closeness sandwich.
   * `PSMScheme.withRandDist`: replacing shared randomness by a `ρ`-close law `P` preserves
     statistical correctness within `δ + ρ` (`isApproxCorrect_withRandDist`) and privacy within
     `ε + ρ` (`isStatisticallyPrivate_withRandDist`), lifting to concrete `Game.SuccWithin` and
     `2 * ε n + 2 * ρ n` `Game.IndistinguishableWithin` bounds (`psmCorrectError_succWithin`,
     `psmMsg_indistinguishableWithin_withRandDist`), a `CloseTo` variational characterization
     (`psmMsg_indistinguishableWithin_iff_closeTo`), and a uniform fiber-guessing bound
     `(K : ℝ≥0)⁻¹ + ε` (`psmFiberGuess_succWithin`).
   * `cdsOfPSM_isApproxCorrect`, `cdsOfPSM_msgDist_closeTo`,
     `cdsOfPSMBool_isApproxCorrect`, `cdsOfPSMBool_msgDist_closeTo`: extend the GIKM
     `PSMScheme → CDSScheme` reductions (`CDS.lean`) to statistical `(δ, ε)` security.
   * `barrington_nc1_psm_withRandDist`: statistical perturbation corollary for polynomial-length
     `NC 1` permutation branching-program PSM under `ρ`-close shared randomness.
2. **2-party PSM fooling-set randomness, communication, and concentration lower bounds
   (`IsFoolingSet`):**
   * `foolingSet_sum_msgDist_le_one`: for any `IsCorrect` 2-party PSM `P` and any
     `Cslib.Communication.IsFoolingSet` `S`, `∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m ≤ 1`.
   * `foolingSet_card_msg_le`: correctness alone forces `S.card ≤ Fintype.card (∀ i : Fin 2, M i)`.
   * `foolingSet_card_rand_le`: correctness and perfect privacy force `S.card ≤ Fintype.card R`.
   * Instantiations proving exact `|G|` shared-randomness optimality for `fknAddPSM G`
     (`add_card_rand_ge`), `|G| ≤ |∀ i, M i|` (`add_card_msg_ge`), `|α|` for equality
     (`equality_card_rand_ge`), `2 ^ n` for disjointness (`disjointness_card_rand_ge`),
     `2 ≤ |R|` for Boolean `AND` (`and_card_rand_ge`), and `S.card ≤ |G| ^ (Q.toList.length - 1)`
     for `kilianMonoidPSM` (`kilianMonoidPSM_card_rand_ge`).
   * Quantitative randomness-shortage advantage `(S.card - |R|) / (S.card - 1)` when
     `|R| < S.card` (`exists_foolingSet_advantage_ge_of_card_rand_lt`), exact advantage `1` for
     deterministic 2-party PSM (`advantage_psmPoint_subsingleton_eq_one`), and concentrated-coin
     advantage `≥ 2 * w₀ - 1` (`foolingSet_advantage_ge_of_rand_ge`).
3. **Randomness-bias tightness on `fknAddPSM` and `psmOfEncScheme` key shortage:**
   * `convexRand` and `advantage_fknAddPSM_convexRand`: convex mixing `(1 - p) * uniform + p * r₀`
     lies within `CloseTo` distance `p` of uniform and yields exact distinguishing advantage `p` on
     `fknAddPSM G` (`g ≠ 0`), while omitting one outcome (`uniformOfFinset (univ.erase r₀)`)
     within `CloseTo` distance `|G|⁻¹` yields exact advantage `((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹`.
   * `exists_psmOfEncScheme_advantage_ge`: lifts the quantitative `|K|⁻¹` key-shortage extension
     of Shannon's key-count argument (`CslibFrontier/Crypto/Protocols/PerfectSecrecy/Concrete.lean`)
     to 1-party `psmOfEncScheme`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.PSMScheme.withRandDist`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.IsApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.IsStatisticallyPrivate`: statistical relaxation and
  shared-randomness replacement for `PSMScheme`.
* `Cslib.Crypto.Protocols.MPC.psmCorrectErrorGame`,
  `Cslib.Crypto.Protocols.MPC.psmMsgGame`,
  `Cslib.Crypto.Protocols.MPC.psmFiberGuessGame`: concrete decoding-error, message-distinguishing,
  and fiber-guessing games.
* `Cslib.Crypto.Protocols.MPC.psmPointDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.psmImageDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.convexRand`,
  `Cslib.Crypto.Protocols.MPC.fknAddFstDistinguisher`: explicit distinguishers and biased-randomness
  construction.

## Main results

* `Cslib.Crypto.Protocols.MPC.PSMScheme.isCorrect_iff_isApproxCorrect_zero`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isApproxCorrect_mono`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isStatisticallyPrivate_mono`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.closeTo_msgDist_of_isStatisticallyPrivate`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isStatisticallyPrivate_of_closeTo_eq`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.closeTo_withRandDist_msgDist`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.closeTo_withRandDist_outDist`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isApproxCorrect_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isStatisticallyPrivate_withRandDist`: statistical
  correctness, privacy sandwich, and randomness-perturbation stability.
* `Cslib.Crypto.Protocols.MPC.psmCorrectError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.psmCorrectError_succWithin_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.psmMsg_indistinguishableWithin_iff_closeTo`,
  `Cslib.Crypto.Protocols.MPC.psmMsg_indistinguishableWithin_of_isStatisticallyPrivate`,
  `Cslib.Crypto.Protocols.MPC.psmMsg_indistinguishableWithin_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.psmFiberGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSM_isApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSM_msgDist_closeTo`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSMBool_isApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSMBool_msgDist_closeTo`,
  `Cslib.Crypto.Protocols.MPC.barrington_nc1_psm_withRandDist`: concrete game bounds, GIKM CDS
  transfers, and statistical `NC 1` corollary.
* `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_msg_injOn`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_card_msg_le`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_sum_msgDist_le_one`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_card_rand_le`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.advantage_psmPoint_subsingleton_eq_one`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.exists_foolingSet_advantage_ge_of_card_rand_lt`,
  `Cslib.Crypto.Protocols.MPC.not_foolingSet_indistinguishableWithin_of_card_rand_lt`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_advantage_ge_of_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.isFoolingSet_add`,
  `Cslib.Crypto.Protocols.MPC.add_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.add_card_msg_ge`,
  `Cslib.Crypto.Protocols.MPC.equality_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.disjointness_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.isFoolingSet_boolAnd`,
  `Cslib.Crypto.Protocols.MPC.and_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.kilianMonoidPSM_card_rand_ge`: fooling-set lower bounds,
  protocol instantiations, and randomness-shortage breaks.
* `Cslib.Crypto.Protocols.MPC.convexRand_apply`,
  `Cslib.Crypto.Protocols.MPC.closeTo_convexRand`,
  `Cslib.Crypto.Protocols.MPC.advantage_fknAddPSM_convexRand`,
  `Cslib.Crypto.Protocols.MPC.not_fknAddPSM_convexRand_indistinguishableWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.closeTo_uniformOfFinset_erase`,
  `Cslib.Crypto.Protocols.MPC.advantage_fknAddPSM_erase_uniform`,
  `Cslib.Crypto.Protocols.MPC.exists_psmOfEncScheme_advantage_ge`: bias tightness and key shortage.

## Scope and gaps

* Positive and negative concrete game bounds are information-theoretic and quantify over
  arbitrary `{Resource}` and `Within` without machine-time certificates (matching
  `CslibFrontier/Crypto/Protocols/PerfectSecrecy/Concrete.lean` and
  `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Concrete.lean`).
* Internal `[FeigeKilianNaor1994]` theorem/page locators are omitted because the primary PDF was
  not inspected locally (`manual/sources.md`).

## References

* [U. Feige, J. Kilian, M. Naor, *A minimal model for secure computation (extended
  abstract)*][FeigeKilianNaor1994], STOC 1994, pp. 554–563.
* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private
  Information Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3),
  pp. 592–629, 2000.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Communication
open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Statistical Security, Imperfect-Randomness Perturbation, and Games -/

section StatisticalPSM

variable {ι : Type*} {X M : ι → Type*} {R Y : Type*}

/-- Replace a `PSMScheme`'s shared randomness law `S.randDist` by `P` while keeping `S.enc` and
`S.dec` unchanged. -/
@[expose] def PSMScheme.withRandDist (S : PSMScheme ι X M R Y) (P : PMF R) :
    PSMScheme ι X M R Y where
  randDist := P
  enc := S.enc
  dec := S.dec

/-- Statistical correctness of a PSM scheme for `f` within total-variation distance `δ`: for every
input tuple `x`, `S.outDist x` is within `CloseTo` distance `δ` of `PMF.pure (f x)`. -/
@[expose] def PSMScheme.IsApproxCorrect (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (δ : ℝ≥0∞) : Prop :=
  ∀ x, CloseTo (S.outDist x) (PMF.pure (f x)) δ

/-- Statistical simulation privacy of a PSM scheme for `f` within distance `ε`: there exists a
simulator `Sim` depending only on `f x` whose output lies within `CloseTo` distance `ε` of
`S.msgDist x` for every `x`. -/
@[expose] def PSMScheme.IsStatisticallyPrivate (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (ε : ℝ≥0∞) : Prop :=
  ∃ Sim : Y → PMF (∀ i, M i), ∀ x, CloseTo (S.msgDist x) (Sim (f x)) ε

/-- Pointwise `CloseTo` at distance `0` is PMF equality. -/
private theorem eq_of_closeTo_zero {α : Type*} {μ ν : PMF α} (h : CloseTo μ ν 0) : μ = ν := by
  refine PMF.toOuterMeasure_injective (MeasureTheory.OuterMeasure.ext fun E => ?_)
  exact le_antisymm (by simpa using h E) (by simpa using h.symm E)

/-- Exact correctness coincides with `0`-approximate correctness. -/
theorem PSMScheme.isCorrect_iff_isApproxCorrect_zero (S : PSMScheme ι X M R Y)
    (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ S.IsApproxCorrect f 0 := by
  rw [S.isCorrect_iff_outDist_eq_pure f]
  exact ⟨fun h x => by rw [h x]; exact CloseTo.refl _, fun h x => eq_of_closeTo_zero (h x)⟩

/-- Monotonicity of `IsApproxCorrect` in the error tolerance. -/
theorem PSMScheme.isApproxCorrect_mono {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    {δ₁ δ₂ : ℝ≥0∞} (h : S.IsApproxCorrect f δ₁) (hle : δ₁ ≤ δ₂) :
    S.IsApproxCorrect f δ₂ :=
  fun x => (h x).mono hle

/-- Exact perfect privacy coincides with `0`-statistical privacy. -/
theorem PSMScheme.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ S.IsStatisticallyPrivate f 0 := by
  constructor
  · rintro ⟨Sim, hSim⟩
    exact ⟨Sim, fun x => by rw [hSim x]; exact CloseTo.refl _⟩
  · rintro ⟨Sim, hSim⟩
    exact ⟨Sim, fun x => eq_of_closeTo_zero (hSim x)⟩

/-- Monotonicity of `IsStatisticallyPrivate` in the distance tolerance. -/
theorem PSMScheme.isStatisticallyPrivate_mono {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    {ε₁ ε₂ : ℝ≥0∞} (h : S.IsStatisticallyPrivate f ε₁) (hle : ε₁ ≤ ε₂) :
    S.IsStatisticallyPrivate f ε₂ := by
  obtain ⟨Sim, hSim⟩ := h
  exact ⟨Sim, fun x => (hSim x).mono hle⟩

/-- `ε`-statistical privacy implies `2 * ε` pairwise `CloseTo` closeness on every pair of inputs
having the same function output. -/
theorem PSMScheme.closeTo_msgDist_of_isStatisticallyPrivate
    {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y} {ε : ℝ≥0∞}
    (hpriv : S.IsStatisticallyPrivate f ε) {x x' : ∀ i, X i} (hfx : f x = f x') :
    CloseTo (S.msgDist x) (S.msgDist x') (2 * ε) := by
  obtain ⟨Sim, hSim⟩ := hpriv
  have h1 := hSim x
  have h2 := (hSim x').symm
  rw [← hfx] at h2
  simpa only [two_mul] using h1.trans h2

/-- Conversely, pairwise `ε`-closeness of `msgDist` on equal-output input pairs gives
`ε`-statistical simulation privacy whenever the message space is nonempty. -/
theorem PSMScheme.isStatisticallyPrivate_of_closeTo_eq [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) {ε : ℝ≥0∞}
    (h : ∀ x x', f x = f x' → CloseTo (S.msgDist x) (S.msgDist x') ε) :
    S.IsStatisticallyPrivate f ε := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty (∀ i, M i)›
  refine ⟨Function.extend f S.msgDist (fun _ => PMF.pure m₀), fun x => ?_⟩
  have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
  rw [Function.extend_def, dite_eq_left hex]
  exact h x hex.choose hex.choose_spec.symm

/-- Replacing `S.randDist` by a `ρ`-close distribution `P` perturbs `msgDist` by at most `ρ`. -/
theorem PSMScheme.closeTo_withRandDist_msgDist (S : PSMScheme ι X M R Y) {P : PMF R}
    {ρ : ℝ≥0∞} (hP : CloseTo P S.randDist ρ) (x : ∀ i, X i) :
    CloseTo ((S.withRandDist P).msgDist x) (S.msgDist x) ρ :=
  hP.map (S.msg x)

/-- Replacing `S.randDist` by a `ρ`-close distribution `P` perturbs `outDist` by at most `ρ`. -/
theorem PSMScheme.closeTo_withRandDist_outDist (S : PSMScheme ι X M R Y) {P : PMF R}
    {ρ : ℝ≥0∞} (hP : CloseTo P S.randDist ρ) (x : ∀ i, X i) :
    CloseTo ((S.withRandDist P).outDist x) (S.outDist x) ρ :=
  (S.closeTo_withRandDist_msgDist hP x).map S.dec

/-- Replacing `S.randDist` by a `ρ`-close law `P` preserves `δ`-approximate correctness within
error `δ + ρ`. -/
theorem PSMScheme.isApproxCorrect_withRandDist {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    {δ ρ : ℝ≥0∞} (hcorr : S.IsApproxCorrect f δ) {P : PMF R} (hP : CloseTo P S.randDist ρ) :
    (S.withRandDist P).IsApproxCorrect f (δ + ρ) := fun x => by
  rw [add_comm]
  exact (S.closeTo_withRandDist_outDist hP x).trans (hcorr x)

/-- Replacing `S.randDist` by a `ρ`-close law `P` preserves `ε`-statistical privacy within error
`ε + ρ`. -/
theorem PSMScheme.isStatisticallyPrivate_withRandDist {S : PSMScheme ι X M R Y}
    {f : (∀ i, X i) → Y} {ε ρ : ℝ≥0∞} (hpriv : S.IsStatisticallyPrivate f ε) {P : PMF R}
    (hP : CloseTo P S.randDist ρ) :
    (S.withRandDist P).IsStatisticallyPrivate f (ε + ρ) := by
  obtain ⟨Sim, hSim⟩ := hpriv
  refine ⟨Sim, fun x => ?_⟩
  rw [add_comm]
  exact (S.closeTo_withRandDist_msgDist hP x).trans (hSim x)

end StatisticalPSM

section ConcreteGames

/-- Concrete decoding-error game for a family of PSM schemes `S` computing `f`: an adversary
samples an input tuple `x` via `A n`, runs `(S n).outDist x`, and wins (`true`) when the decoded
output differs from `f n x`. -/
@[expose] noncomputable def psmCorrectErrorGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {R Y : ℕ → Type} (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) [∀ n, DecidableEq (Y n)]
    (A : ∀ n, ProbComp (∀ i, X n i)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun x => ((S n).outDist x).map fun y => decide (y ≠ f n x)

/-- Statistical `δ n`-approximate correctness gives concrete `Game.SuccWithin` error bound `δ n`
over arbitrary `{Resource}` and `Within`. -/
theorem psmCorrectError_succWithin {Resource : Type*} {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {R Y : ℕ → Type} (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) [∀ n, DecidableEq (Y n)] {δ : ℕ → ℝ≥0}
    (hcorr : ∀ n, (S n).IsApproxCorrect (f n) (δ n))
    (Within : ℕ → Resource → (∀ n, ProbComp (∀ i, X n i)) → Prop) :
    Game.SuccWithin (psmCorrectErrorGame S f) Within (fun n _ => δ n) := by
  intro n _ A _
  refine Game.succProbability_bind_le_of_support _ _ fun x _ => ?_
  rw [Game.succProbability_map_le_iff_toOuterMeasure_le]
  have hpure := closeTo_pure_iff.mp (hcorr n x)
  simpa [Set.compl_def, ne_eq] using hpure

/-- Perturbed randomness `P n` within `CloseTo` distance `ρ n` of `(S n).randDist` bounds
decoding failure in `Game.SuccWithin` by `δ n + ρ n`. -/
theorem psmCorrectError_succWithin_withRandDist {Resource : Type*} {ι : ℕ → Type}
    {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) [∀ n, DecidableEq (Y n)]
    (P : ∀ n, PMF (R n)) {δ ρ : ℕ → ℝ≥0}
    (hcorr : ∀ n, (S n).IsApproxCorrect (f n) (δ n))
    (hP : ∀ n, CloseTo (P n) (S n).randDist (ρ n))
    (Within : ℕ → Resource → (∀ n, ProbComp (∀ i, X n i)) → Prop) :
    Game.SuccWithin (psmCorrectErrorGame (fun n => (S n).withRandDist (P n)) f)
      Within (fun n _ => δ n + ρ n) :=
  psmCorrectError_succWithin _ f
    (fun n => by
      simpa only [ENNReal.coe_add] using (S n).isApproxCorrect_withRandDist (hcorr n) (hP n))
    Within

/-- Concrete referee message-distinguishing experiment for a family of PSM schemes `S` on
challenge inputs `(x₀, x₁)` and challenge bit `b`. -/
@[expose] noncomputable def psmMsgGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {R Y : ℕ → Type} (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (x₀ x₁ : ∀ n, ∀ i, X n i) (b : Bool)
    (D : ∀ n, (∀ i, M n i) → Game) (n : ℕ) : Game :=
  ((S n).msgDist (if b then x₁ n else x₀ n)).bind (D n)

/-- Variational equivalence: unrestricted `Game.IndistinguishableWithin` for `psmMsgGame` is
equivalent to pointwise `CloseTo` closeness of `(S n).msgDist (x₀ n)` and
`(S n).msgDist (x₁ n)`. -/
theorem psmMsg_indistinguishableWithin_iff_closeTo {Resource : Type*} [Nonempty Resource]
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (x₀ x₁ : ∀ n, ∀ i, X n i) (ε : ℕ → ℝ≥0) :
    Game.IndistinguishableWithin
        (psmMsgGame S x₀ x₁ false) (psmMsgGame S x₀ x₁ true)
        (fun (_ : ℕ) (_ : Resource) (_ : ∀ n, (∀ i, M n i) → Game) => True) (fun n _ => ε n) ↔
      ∀ n, CloseTo ((S n).msgDist (x₀ n)) ((S n).msgDist (x₁ n)) (ε n) := by
  classical
  constructor
  · intro hind n
    rw [Game.closeTo_iff_forall_advantage_bind_le]
    intro test
    let r₀ : Resource := Classical.arbitrary Resource
    let D : ∀ k, (∀ i, M k i) → Game :=
      fun k m => if h : k = n then test (h ▸ m) else PMF.pure false
    have hadv := hind n r₀ D trivial
    have hDn : D n = test := by
      funext m
      simp [D]
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte, hDn] using hadv
  · intro hclose n _ D _
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_bind_le_of_closeTo (hclose n) (D n)

/-- `ε n`-statistical privacy yields concrete `2 * ε n` `Game.IndistinguishableWithin` message
indistinguishability across equal-output inputs `(x₀, x₁)` over arbitrary `{Resource}` and
`Within`. -/
theorem psmMsg_indistinguishableWithin_of_isStatisticallyPrivate {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) {ε : ℕ → ℝ≥0}
    (hpriv : ∀ n, (S n).IsStatisticallyPrivate (f n) (ε n))
    {x₀ x₁ : ∀ n, ∀ i, X n i} (hfx : ∀ n, f n (x₀ n) = f n (x₁ n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → Game) → Prop) :
    Game.IndistinguishableWithin
      (psmMsgGame S x₀ x₁ false) (psmMsgGame S x₀ x₁ true) Within (fun n _ => 2 * ε n) :=
  fun n _ D _ => by
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_bind_le_of_closeTo
        (by simpa [ENNReal.coe_mul] using
          (S n).closeTo_msgDist_of_isStatisticallyPrivate (hpriv n) (hfx n))
        (D n)

/-- Imperfect-randomness stability in `Game.IndistinguishableWithin`: replacing `(S n).randDist`
by a `ρ n`-close law `P n` preserves message privacy on equal-output pairs within
`2 * ε n + 2 * ρ n` (hence `2 * ρ n` when `S n` is perfectly private). -/
theorem psmMsg_indistinguishableWithin_withRandDist {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) (P : ∀ n, PMF (R n)) {ε ρ : ℕ → ℝ≥0}
    (hpriv : ∀ n, (S n).IsStatisticallyPrivate (f n) (ε n))
    (hP : ∀ n, CloseTo (P n) (S n).randDist (ρ n))
    {x₀ x₁ : ∀ n, ∀ i, X n i} (hfx : ∀ n, f n (x₀ n) = f n (x₁ n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → Game) → Prop) :
    Game.IndistinguishableWithin
      (psmMsgGame (fun n => (S n).withRandDist (P n)) x₀ x₁ false)
      (psmMsgGame (fun n => (S n).withRandDist (P n)) x₀ x₁ true)
      Within (fun n _ => 2 * ε n + 2 * ρ n) := by
  have hpriv' : ∀ n, ((S n).withRandDist (P n)).IsStatisticallyPrivate (f n) (ε n + ρ n : ℝ≥0) :=
    fun n => by
      simpa only [ENNReal.coe_add] using
        (S n).isStatisticallyPrivate_withRandDist (hpriv n) (hP n)
  simpa only [mul_add] using
    psmMsg_indistinguishableWithin_of_isStatisticallyPrivate
      (fun n => (S n).withRandDist (P n)) f hpriv' hfx Within

/-- Concrete uniform fiber-index prediction game: draw `k ← uniformOfFintype (Fin K)`, sample a
referee message tuple `m ← (S n).msgDist (p n k)`, and pass `m` to guesser `A n`. -/
@[expose] noncomputable def psmFiberGuessGame {K : ℕ} [NeZero K] {ι : ℕ → Type}
    {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (p : ∀ n, Fin K → ∀ i, X n i)
    (A : ∀ n, (∀ i, M n i) → PMF (Fin K)) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin K)).bind fun k =>
    ((S n).msgDist (p n k)).bind fun m => (A n m).map fun k' => decide (k' = k)

/-- Under `ε n`-statistical privacy on a constant-output tuple family `p n : Fin K → ...`, any
unbounded guesser predicts the hidden input index with probability at most `(K : ℝ≥0)⁻¹ + ε n`. -/
theorem psmFiberGuess_succWithin {K : ℕ} [NeZero K] {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) (p : ∀ n, Fin K → ∀ i, X n i) (c : ∀ n, Y n)
    (hc : ∀ n k, f n (p n k) = c n) {ε : ℕ → ℝ≥0}
    (hpriv : ∀ n, (S n).IsStatisticallyPrivate (f n) (ε n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → PMF (Fin K)) → Prop) :
    Game.SuccWithin (psmFiberGuessGame S p) Within (fun n _ => (K : ℝ≥0)⁻¹ + ε n) := by
  intro n _ A _
  obtain ⟨Sim, hSim⟩ := hpriv n
  simpa only [psmFiberGuessGame, Fintype.card_fin] using
    Game.succProbability_uniform_bind_le_of_closeTo
      (fun k => (S n).msgDist (p n k)) (Sim (c n))
      (fun k => by simpa [hc n k] using hSim (p n k)) (A n)

/-- **Statistical Barrington–Kilian `NC¹` PSM Corollary**: every `L ∈ NC 1` admits a
polynomial-length `S₅` permutation branching-program family whose `kilianMonoidPSM` preserves
correctness within `ρ` and statistical privacy within `ρ` under any `ρ`-close shared randomness
distribution `Q`. -/
theorem barrington_nc1_psm_withRandDist {L : Language Bool} (hL : L ∈ NC 1) :
    ∃ s : ℕ → ℕ, Cslib.PolynomiallyBounded s ∧
      ∀ (n : ℕ) [NeZero n],
        ∃ P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5)),
          ∃ σ : Equiv.Perm (Fin 5),
            P.toList.length ≤ s n ∧
            ∀ (Q : PMF (Fin (P.toList.length - 1) → Equiv.Perm (Fin 5))) (ρ : ℝ≥0∞),
              CloseTo Q (kilianMonoidPSM P σ).randDist ρ →
              ((kilianMonoidPSM P σ).withRandDist Q).IsApproxCorrect (L.slice n) ρ ∧
              ((kilianMonoidPSM P σ).withRandDist Q).IsStatisticallyPrivate (L.slice n) ρ := by
  obtain ⟨s, hs, hbar⟩ := barrington_nc1_psm hL
  refine ⟨s, hs, fun n _ => ?_⟩
  obtain ⟨P, σ, hlen, hcorr, hpriv⟩ := hbar n
  refine ⟨P, σ, hlen, fun Q ρ hQ => ⟨?_, ?_⟩⟩
  · simpa only [zero_add] using (kilianMonoidPSM P σ).isApproxCorrect_withRandDist
      ((kilianMonoidPSM P σ).isCorrect_iff_isApproxCorrect_zero (L.slice n) |>.mp hcorr) hQ
  · simpa only [zero_add] using (kilianMonoidPSM P σ).isStatisticallyPrivate_withRandDist
      ((kilianMonoidPSM P σ).isPerfectlyPrivate_iff_isStatisticallyPrivate_zero (L.slice n) |>.mp
        hpriv) hQ

end ConcreteGames

/-! ### 2. Statistical GIKM PSM → CDS Reductions (`cdsOfPSM`, `cdsOfPSMBool`) -/

section StatisticalCDS

/-- Conditional-release statistical correctness of `cdsOfPSM` under `δ`-approximate PSM
correctness. -/
theorem cdsOfPSM_isApproxCorrect {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S) {δ : ℝ≥0∞}
    (hcorr : psm.IsApproxCorrect
      (fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) δ)
    (x : ∀ i, X i) (hPx : P x = true) (s : S) :
    CloseTo (((cdsOfPSM psm s₀).msgDist x s).map ((cdsOfPSM psm s₀).dec x)) (PMF.pure s) δ := by
  have hmap : CloseTo ((psm.outDist fun i => (x i, s)).map fun o => o.getD s₀)
      ((PMF.pure (if P x then some s else none)).map fun o => o.getD s₀) δ :=
    (hcorr fun i => (x i, s)).map fun o => o.getD s₀
  have hlhs : ((cdsOfPSM psm s₀).msgDist x s).map ((cdsOfPSM psm s₀).dec x) =
      (psm.outDist fun i => (x i, s)).map fun o => o.getD s₀ := by
    simp only [cdsOfPSM, CDSScheme.msgDist, PSMScheme.outDist, PSMScheme.msgDist, PMF.map_comp]
    rfl
  have hrhs : (PMF.pure (if P x then some s else none)).map (fun o => o.getD s₀) =
      PMF.pure s := by
    simp [hPx]
  rw [hlhs, ← hrhs]
  exact hmap

/-- Statistical secret-hiding privacy of `cdsOfPSM` within `2 * ε` when `¬ P x = true`. -/
theorem cdsOfPSM_msgDist_closeTo {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S) {ε : ℝ≥0∞}
    (hpriv : psm.IsStatisticallyPrivate
      (fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) ε)
    (x : ∀ i, X i) (hPx : ¬ P x = true) (s s' : S) :
    CloseTo ((cdsOfPSM psm s₀).msgDist x s) ((cdsOfPSM psm s₀).msgDist x s') (2 * ε) := by
  have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
  exact psm.closeTo_msgDist_of_isStatisticallyPrivate hpriv (by simp [hfalse])

/-- Conditional-release statistical correctness of `cdsOfPSMBool` under `δ`-approximate 1-bit PSM
correctness. -/
theorem cdsOfPSMBool_isApproxCorrect {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι) {δ : ℝ≥0∞}
    (hcorr : psm.IsApproxCorrect (fun xs => P (fun i => (xs i).1) && (xs i₀).2) δ)
    (x : ∀ i, X i) (hPx : P x = true) (s : Bool) :
    CloseTo (((cdsOfPSMBool psm).msgDist x s).map ((cdsOfPSMBool psm).dec x)) (PMF.pure s) δ := by
  have hmap := hcorr fun i => (x i, s)
  have hlhs : ((cdsOfPSMBool psm).msgDist x s).map ((cdsOfPSMBool psm).dec x) =
      psm.outDist fun i => (x i, s) := rfl
  have hrhs : PMF.pure (P (fun i => ((fun i => (x i, s)) i).1) && (x i₀, s).2) =
      PMF.pure s := by
    simp [hPx]
  rw [hlhs, ← hrhs]
  exact hmap

/-- Statistical secret-hiding privacy of `cdsOfPSMBool` within `2 * ε` when `¬ P x = true`. -/
theorem cdsOfPSMBool_msgDist_closeTo {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι) {ε : ℝ≥0∞}
    (hpriv : psm.IsStatisticallyPrivate (fun xs => P (fun i => (xs i).1) && (xs i₀).2) ε)
    (x : ∀ i, X i) (hPx : ¬ P x = true) (s s' : Bool) :
    CloseTo ((cdsOfPSMBool psm).msgDist x s) ((cdsOfPSMBool psm).msgDist x s') (2 * ε) := by
  have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
  exact psm.closeTo_msgDist_of_isStatisticallyPrivate hpriv (by simp [hfalse])

end StatisticalCDS

/-! ### 3. Fooling-Set Randomness, Communication, and Concentration Lower Bounds -/

section FoolingLowerBounds

/-- For any supported randomness outcome `r`, the message map
`q ↦ P.msg ((piFinTwoEquiv X).symm q) r` of an `IsCorrect` 2-party PSM is injective on every
fooling set `S`. -/
theorem PSMScheme.foolingSet_msg_injOn {X M : Fin 2 → Type*} {R Y : Type*}
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {r : R} (hr : r ∈ P.randDist.support) :
    Set.InjOn (fun q : X 0 × X 1 => P.msg ((piFinTwoEquiv X).symm q) r) S := by
  intro q hq q' hq' heq
  have h1 : P.enc 1 q.2 r = P.enc 1 q'.2 r := congrFun heq 1
  have hc (x : ∀ i : Fin 2, X i) : P.dec (P.msg x r) = f x :=
    (P.isCorrect_iff_forall_support f).mp hcorr x r hr
  have hm₁ : P.msg ((piFinTwoEquiv X).symm (q.1, q'.2)) r =
      P.msg ((piFinTwoEquiv X).symm q) r := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact h1.symm
  have hm₂ : P.msg ((piFinTwoEquiv X).symm (q'.1, q.2)) r =
      P.msg ((piFinTwoEquiv X).symm q') r := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact h1
  refine hF.2 q hq q' hq' ?_ ?_
  · calc f ((piFinTwoEquiv X).symm (q.1, q'.2)) =
          P.dec (P.msg ((piFinTwoEquiv X).symm (q.1, q'.2)) r) := (hc _).symm
      _ = P.dec (P.msg ((piFinTwoEquiv X).symm q) r) := by rw [hm₁]
      _ = f ((piFinTwoEquiv X).symm q) := hc _
      _ = c := hF.1 q hq
  · calc f ((piFinTwoEquiv X).symm (q'.1, q.2)) =
          P.dec (P.msg ((piFinTwoEquiv X).symm (q'.1, q.2)) r) := (hc _).symm
      _ = P.dec (P.msg ((piFinTwoEquiv X).symm q') r) := by rw [hm₂]
      _ = f ((piFinTwoEquiv X).symm q') := hc _
      _ = c := hF.1 q' hq'

/-- **Message-Space Lower Bound (Correctness Only)**: any `IsCorrect` 2-party PSM for a function
admitting a fooling set `S` requires at least `S.card` distinct message tuples. -/
theorem PSMScheme.foolingSet_card_msg_le {X M : Fin 2 → Type*} {R Y : Type*}
    [Fintype (∀ i : Fin 2, M i)] (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y}
    (hcorr : P.IsCorrect f) {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S) :
    S.card ≤ Fintype.card (∀ i : Fin 2, M i) := by
  classical
  obtain ⟨r, hr⟩ := P.randDist.support_nonempty
  simpa using Finset.card_le_card_of_injOn (fun q : X 0 × X 1 => P.msg ((piFinTwoEquiv X).symm q) r)
    (fun _ _ => Finset.mem_univ _) (P.foolingSet_msg_injOn hcorr hF hr)

/-- **Fundamental Fooling-Set Disjointness Inequality**: across any fooling set `S` of an
`IsCorrect` 2-party PSM `P`, every message tuple `m` satisfies
`∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m ≤ 1`. -/
theorem PSMScheme.foolingSet_sum_msgDist_le_one {X M : Fin 2 → Type*} {R Y : Type*}
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    (m : ∀ i : Fin 2, M i) :
    ∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m ≤ 1 := by
  classical
  simp_rw [PSMScheme.msgDist, PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine (tsum_le_tsum fun r => ?_).trans_eq P.randDist.tsum_coe
  by_cases hr : r ∈ P.randDist.support
  · by_cases hex : ∃ q ∈ S, m = P.msg ((piFinTwoEquiv X).symm q) r
    · obtain ⟨q₀, hq₀, hm⟩ := hex
      rw [Finset.sum_eq_single q₀]
      · simp [hm]
      · intro q hq hne
        simp only [ite_eq_right_iff]
        intro hm'
        exact absurd (P.foolingSet_msg_injOn hcorr hF hr hq₀ hq (hm.symm.trans hm')) hne.symm
      · intro hq₀'
        exact absurd hq₀ hq₀'
    · push Not at hex
      rw [Finset.sum_eq_zero fun q hq => by rw [ite_eq_right (hex q hq)]]
      exact zero_le
  · have hr0 : P.randDist r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
    simp [hr0]

/-- **Fooling-Set Randomness Lower Bound**: any `IsCorrect` and `IsPerfectlyPrivate` 2-party PSM
over a finite randomness space `R` computing a function with a fooling set `S` requires
`S.card ≤ Fintype.card R`. -/
theorem PSMScheme.foolingSet_card_rand_le {X M : Fin 2 → Type*} {R Y : Type*} [Fintype R]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y}
    (hcorr : P.IsCorrect f) (hpriv : P.IsPerfectlyPrivate f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S) :
    S.card ≤ Fintype.card R := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  let img : Finset (∀ i : Fin 2, M i) := Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))
  have heq : ∀ q ∈ S,
      P.msgDist ((piFinTwoEquiv X).symm q) = P.msgDist ((piFinTwoEquiv X).symm q₀) :=
    fun q hq => P.msgDist_eq_of_isPerfectlyPrivate hpriv
      ((hF.1 q hq).trans (hF.1 q₀ hq₀).symm)
  have hpt (m : ∀ i : Fin 2, M i) :
      (S.card : ℝ≥0∞) * P.msgDist ((piFinTwoEquiv X).symm q₀) m ≤ 1 := by
    have hsum := P.foolingSet_sum_msgDist_le_one hcorr hF m
    rw [Finset.sum_congr rfl fun q hq => by rw [heq q hq], Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum
  have hzero (m : ∀ i : Fin 2, M i) (hm : m ∉ img) :
      P.msgDist ((piFinTwoEquiv X).symm q₀) m = 0 := by
    rw [PMF.apply_eq_zero_iff, PSMScheme.msgDist, PMF.mem_support_map_iff]
    rintro ⟨r, -, hr⟩
    exact hm (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  have hsum1 : ∑ m ∈ img, P.msgDist ((piFinTwoEquiv X).symm q₀) m = 1 :=
    (tsum_eq_sum hzero).symm.trans (P.msgDist ((piFinTwoEquiv X).symm q₀)).tsum_coe
  have hle : (S.card : ℝ≥0∞) ≤ (Fintype.card R : ℝ≥0∞) := by
    calc (S.card : ℝ≥0∞) =
          (S.card : ℝ≥0∞) * ∑ m ∈ img, P.msgDist ((piFinTwoEquiv X).symm q₀) m := by
          rw [hsum1, mul_one]
      _ = ∑ m ∈ img, (S.card : ℝ≥0∞) * P.msgDist ((piFinTwoEquiv X).symm q₀) m := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _m ∈ img, (1 : ℝ≥0∞) := Finset.sum_le_sum fun m _ => hpt m
      _ = (img.card : ℝ≥0∞) := by simp
      _ ≤ (Fintype.card R : ℝ≥0∞) :=
          Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)
  exact Nat.cast_le.mp hle

/-- Computable point-equality referee distinguisher `m ↦ pure (decide (m = m*))`. -/
@[expose] def psmPointDistinguisher {M : Type*} [DecidableEq M] (mStar : M) (m : M) :
    ProbComp Bool :=
  pure (decide (m = mStar))

/-- Computable finite-support indicator distinguisher `m ↦ pure (decide (m ∈ img))`. -/
@[expose] def psmImageDistinguisher {M : Type*} [DecidableEq M] (img : Finset M) (m : M) :
    ProbComp Bool :=
  pure (decide (m ∈ img))

/-- **Deterministic 2-Party PSM Break**: if `R` is subsingleton (zero shared randomness) and `P`
is `IsCorrect` for a function with a 2-point fooling set `q₀ ≠ q₁`, then `psmPointDistinguisher`
attains exact distinguishing advantage `1`. -/
theorem PSMScheme.advantage_psmPoint_subsingleton_eq_one {X M : Fin 2 → Type*} {R Y : Type*}
    [Subsingleton R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ q₁ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hq₁ : q₁ ∈ S) (hne : q₀ ≠ q₁) (r₀ : R) :
    Game.advantage
      ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
        (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)))
      ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
        (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m))) =
      1 := by
  have hr₀ : P.randDist = PMF.pure r₀ := eq_of_subsingleton P.randDist (PMF.pure r₀)
  have hmsg : P.msg ((piFinTwoEquiv X).symm q₀) r₀ ≠ P.msg ((piFinTwoEquiv X).symm q₁) r₀ :=
    fun heq => hne (P.foolingSet_msg_injOn hcorr hF (by simp [hr₀]) hq₀ hq₁ heq)
  have h0 : (P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
      (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)) =
      PMF.pure true := by
    simp [PSMScheme.msgDist, hr₀, psmPointDistinguisher]
  have h1 : (P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
      (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)) =
      PMF.pure false := by
    simp only [PSMScheme.msgDist, hr₀, psmPointDistinguisher, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_bind]
    rw [decide_eq_false hmsg.symm]
  rw [h0, h1]
  exact Game.advantage_pure_of_ne (by decide)

private theorem nnreal_one_sub_div_eq_sub_div {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hs : 1 < s) :
    ((s : ℝ≥0) - r) / ((s : ℝ≥0) - 1) =
      1 - ((r - 1 : ℕ) : ℝ≥0) / ((s - 1 : ℕ) : ℝ≥0) := by
  rw [← NNReal.coe_inj]
  have hrs' : (r : ℝ≥0) ≤ s := Nat.cast_le.mpr hrs
  have hs1' : (1 : ℝ≥0) ≤ s := Nat.one_le_cast.mpr hs.le
  have hs1 : (s : ℝ) > 1 := by exact_mod_cast hs
  rw [NNReal.coe_sub (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le_sub_right hrs 1)
    (by positivity))]
  simp only [NNReal.coe_div, NNReal.coe_sub hrs', NNReal.coe_sub hs1', NNReal.coe_one,
    NNReal.coe_natCast, Nat.cast_sub hr, Nat.cast_sub hs.le, Nat.cast_one]
  field_simp [show (s : ℝ) - 1 ≠ 0 by linarith]
  ring

private theorem sum_succ_img_le_card_rand {X M : Fin 2 → Type*} {R Y : Type*}
    [Fintype R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S) (q₀ : X 0 × X 1) :
    let img := Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))
    let D : (∀ i : Fin 2, M i) → Game := fun m => ProbComp.eval (psmImageDistinguisher img m)
    ∑ q ∈ S, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) ≤
      (Fintype.card R : ℝ≥0) := by
  classical
  intro img D
  have hhit (q : X 0 × X 1) :
      ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) true =
        ∑ m ∈ img, P.msgDist ((piFinTwoEquiv X).symm q) m := by
    simp only [D, psmImageDistinguisher, ProbComp.eval_pure, PMF.bind_apply]
    rw [tsum_eq_sum (s := img)]
    · exact Finset.sum_congr rfl fun m hm => by simp [hm]
    · intro m hm
      simp [hm]
  have henn : ∑ q ∈ S, ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) true ≤
      (Fintype.card R : ℝ≥0∞) := by
    simp_rw [hhit]
    rw [Finset.sum_comm]
    calc ∑ m ∈ img, ∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m
        ≤ ∑ _m ∈ img, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun m _ => P.foolingSet_sum_msgDist_le_one hcorr hF m
      _ = (img.card : ℝ≥0∞) := by simp
      _ ≤ (Fintype.card R : ℝ≥0∞) :=
          Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)
  ennreal_to_nnreal [Game.succProbability] at henn
  exact henn

/-- **Quantitative Randomness-Shortage Advantage Bound**: when `Fintype.card R < S.card` on a
fooling set `S` (`q₀ ∈ S`) of an `IsCorrect` 2-party PSM `P`, `psmImageDistinguisher` on the
`R`-image (message image, size at most `Fintype.card R`) of `q₀` separates `q₀` from some `q₁ ∈ S`
(`q₁ ≠ q₀`) with advantage at least `(S.card - Fintype.card R : ℝ≥0) / (S.card - 1 : ℝ≥0)`. -/
theorem PSMScheme.exists_foolingSet_advantage_ge_of_card_rand_lt
    {X M : Fin 2 → Type*} {R Y : Type*} [Fintype R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hR : Fintype.card R < S.card) :
    ∃ q₁ ∈ S, q₁ ≠ q₀ ∧
      ((S.card - Fintype.card R : ℝ≥0) / (S.card - 1 : ℝ≥0)) ≤
        Game.advantage
          ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
            (fun m => ProbComp.eval
              (psmImageDistinguisher (Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))) m)))
          ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
            (fun m => ProbComp.eval
              (psmImageDistinguisher (Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀)))
                m))) := by
  classical
  let img : Finset (∀ i : Fin 2, M i) := Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))
  let D : (∀ i : Fin 2, M i) → Game := fun m => ProbComp.eval (psmImageDistinguisher img m)
  obtain ⟨r₀, _⟩ := P.randDist.support_nonempty
  have h1R : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨r₀⟩
  have h1S : 1 < S.card := lt_of_le_of_lt h1R hR
  have h0_succ : Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) = 1 :=
    Game.succProbability_bind_eq_of_support _ fun m hm => by
      rw [PSMScheme.msgDist, PMF.mem_support_map_iff] at hm
      obtain ⟨r, -, rfl⟩ := hm
      simp [D, psmImageDistinguisher, img, Finset.mem_image, Game.succProbability_eq_one_iff]
  let rest := S.erase q₀
  have hrcard : rest.card = S.card - 1 := Finset.card_erase_of_mem hq₀
  have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_rest :
      ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) ≤
      (rest.card : ℝ≥0) * (((Fintype.card R - 1 : ℕ) : ℝ≥0) / ((S.card - 1 : ℕ) : ℝ≥0)) := by
    have hsplit : Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) +
        ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) =
        ∑ q ∈ S, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) :=
      Finset.add_sum_erase S
        (fun q => Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D)) hq₀
    rw [h0_succ] at hsplit
    have hle1 := hsplit.trans_le (sum_succ_img_le_card_rand P hcorr hF q₀)
    have hsub : ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) ≤
        ((Fintype.card R - 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Nat.cast_sub h1R, Nat.cast_one]
      have hle1' : (1 : ℝ) + ((∑ q ∈ rest,
          Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) : ℝ≥0) : ℝ) ≤
          Fintype.card R := by
        simpa using NNReal.coe_le_coe.mpr hle1
      linarith
    have hsne : ((S.card - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D)
        ≤ ((Fintype.card R - 1 : ℕ) : ℝ≥0) := hsub
      _ = (rest.card : ℝ≥0) * (((Fintype.card R - 1 : ℕ) : ℝ≥0) / ((S.card - 1 : ℕ) : ℝ≥0)) := by
          rw [hrcard, mul_div_cancel₀ _ hsne]
  obtain ⟨q₁, hq₁_rest, hq₁_le⟩ := Finset.exists_le_of_sum_le_card_mul hrest_ne hsum_rest
  refine ⟨q₁, Finset.mem_of_mem_erase hq₁_rest, Finset.ne_of_mem_erase hq₁_rest, ?_⟩
  rw [Game.advantage, h0_succ, NNReal.nnDist_eq,
    tsub_eq_zero_of_le (Game.succProbability_le_one _), max_eq_left zero_le,
    nnreal_one_sub_div_eq_sub_div h1R hR.le h1S]
  exact tsub_le_tsub_left hq₁_le 1

/-- Concrete `Game.IndistinguishableWithin` refutation below `(S.card - |R|) / (S.card - 1)` for
any `Within` admitting the explicit `psmImageDistinguisher` (`hw`), without requiring an encoded
machine-time certificate. -/
theorem not_foolingSet_indistinguishableWithin_of_card_rand_lt {Resource : Type*}
    {X M : Fin 2 → Type} {R Y : Type} [Fintype R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : ℕ → PSMScheme (Fin 2) X M R Y) (f : (∀ i, X i) → Y) (n : ℕ)
    (hcorr : (P n).IsCorrect f) {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hR : Fintype.card R < S.card)
    (Within : ℕ → Resource → (∀ _k, (∀ i, M i) → Game) → Prop) (r : Resource)
    (hw : Within n r fun _ m =>
      ProbComp.eval (psmImageDistinguisher
        (Finset.univ.image ((P n).msg ((piFinTwoEquiv X).symm q₀))) m))
    (ε : ℕ → Resource → ℝ≥0)
    (hε : ε n r < (S.card - Fintype.card R : ℝ≥0) / (S.card - 1 : ℝ≥0)) :
    ∃ q₁ ∈ S, q₁ ≠ q₀ ∧
      ¬ Game.IndistinguishableWithin
        (psmMsgGame P (fun _ => (piFinTwoEquiv X).symm q₀)
          (fun _ => (piFinTwoEquiv X).symm q₁) false)
        (psmMsgGame P (fun _ => (piFinTwoEquiv X).symm q₀)
          (fun _ => (piFinTwoEquiv X).symm q₁) true)
        Within ε := by
  obtain ⟨q₁, hq₁, hne, hadv⟩ :=
    (P n).exists_foolingSet_advantage_ge_of_card_rand_lt hcorr hF hq₀ hR
  refine ⟨q₁, hq₁, hne, Game.IndistinguishableWithin.not_of_lt n r _ hw ?_⟩
  simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte] using hε.trans_le hadv

/-- **Concentrated-Randomness Lower Bound**: if a single randomness outcome `r₀` carries mass
`w := (P.randDist r₀).toNNReal ≥ 1 / 2` on an `IsCorrect` 2-party PSM with two fooling points
`q₀ ≠ q₁`, `psmPointDistinguisher` achieves distinguishing advantage at least `2 * w - 1`. -/
theorem PSMScheme.foolingSet_advantage_ge_of_rand_ge {X M : Fin 2 → Type*} {R Y : Type*}
    [DecidableEq (∀ i : Fin 2, M i)] (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y}
    (hcorr : P.IsCorrect f) {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ q₁ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hq₁ : q₁ ∈ S) (hne : q₀ ≠ q₁) (r₀ : R)
    (hw : (1 / 2 : ℝ≥0) ≤ (P.randDist r₀).toNNReal) :
    2 * (P.randDist r₀).toNNReal - 1 ≤
      Game.advantage
        ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
          (fun m => ProbComp.eval
            (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)))
        ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
          (fun m => ProbComp.eval
            (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m))) := by
  classical
  let mStar := P.msg ((piFinTwoEquiv X).symm q₀) r₀
  let D : (∀ i : Fin 2, M i) → Game := fun m => ProbComp.eval (psmPointDistinguisher mStar m)
  have hw_real : (1 / 2 : ℝ) ≤ ((P.randDist r₀).toNNReal : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr hw
  have hr₀_pos : r₀ ∈ P.randDist.support := by
    rw [PMF.mem_support_iff]; intro h0
    rw [h0, ENNReal.toNNReal_zero, NNReal.coe_zero] at hw_real; norm_num at hw_real
  have hp0 : (P.randDist r₀).toNNReal ≤
      Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) := by
    have hle : P.randDist r₀ ≤ ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) true := by
      rw [PSMScheme.msgDist, PMF.bind_map, PMF.bind_apply]
      calc P.randDist r₀
          = P.randDist r₀ * (D mStar) true := by simp [D, psmPointDistinguisher]
        _ ≤ ∑' r, P.randDist r * (D (P.msg ((piFinTwoEquiv X).symm q₀) r)) true :=
            le_tsum (fun r => P.randDist r * (D (P.msg ((piFinTwoEquiv X).symm q₀) r)) true) r₀
    ennreal_to_nnreal [Game.succProbability] using hle
  have hp1 : Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind D) ≤
      1 - (P.randDist r₀).toNNReal := by
    have hle : ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind D) true ≤ 1 - P.randDist r₀ := by
      rw [PSMScheme.msgDist, PMF.bind_map, PMF.bind_apply]
      have hterm (r : R) :
          P.randDist r * (D (P.msg ((piFinTwoEquiv X).symm q₁) r)) true ≤
            if r = r₀ then 0 else P.randDist r := by
        by_cases hr : r = r₀
        · subst hr
          have hneq : P.msg ((piFinTwoEquiv X).symm q₁) r ≠ mStar := fun heq =>
            hne (P.foolingSet_msg_injOn hcorr hF hr₀_pos hq₀ hq₁ heq.symm)
          simp only [D, psmPointDistinguisher, ProbComp.eval_pure]
          rw [decide_eq_false hneq, PMF.pure_apply]; simp
        · simp only [hr, ↓reduceIte]
          exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      have htot := P.randDist.tsum_coe
      rw [tsum_eq_add_tsum_ite r₀, add_comm] at htot
      exact (tsum_le_tsum hterm).trans_eq
        (ENNReal.eq_sub_of_add_eq (P.randDist.apply_ne_top r₀) htot)
    have hle' := ENNReal.toNNReal_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) hle
    rw [ENNReal.toNNReal_sub (P.randDist.apply_ne_top r₀), ENNReal.toNNReal_one] at hle'
    exact hle'
  rw [Game.advantage, NNReal.nnDist_eq]
  refine le_trans ?_ (le_max_left _ _)
  have hdiff : (P.randDist r₀).toNNReal - (1 - (P.randDist r₀).toNNReal) ≤
      Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) -
        Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind D) :=
    tsub_le_tsub hp0 hp1
  refine le_trans ?_ hdiff
  have hw1 : (P.randDist r₀).toNNReal ≤ 1 := by
    ennreal_to_nnreal using (PMF.coe_le_one P.randDist r₀)
  have h1w : 1 - (P.randDist r₀).toNNReal ≤ (P.randDist r₀).toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hw1, NNReal.coe_one]; linarith
  have h1le2w : (1 : ℝ≥0) ≤ 2 * (P.randDist r₀).toNNReal := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat]; linarith
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1le2w, NNReal.coe_sub h1w, NNReal.coe_sub hw1,
    NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  linarith

end FoolingLowerBounds

/-! ### 4. Protocol Randomness-Optimality Instantiations and Bias Tightness -/

section ProtocolLowerBounds

/-- The anti-diagonal `{ (g, -g) | g ∈ G }` is a fooling set of size `Fintype.card G` for
addition in any finite additive group `G`. -/
theorem isFoolingSet_add (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] :
    IsFoolingSet (fun a b : G => a + b) 0 (Finset.univ.image fun g : G => (g, -g)) := by
  simp only [IsFoolingSet, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact add_neg_cancel g
  · rintro _ ⟨g, -, rfl⟩ _ ⟨g', -, rfl⟩ h _
    have hg : g = g' := by simpa [add_eq_zero_iff_eq_neg, neg_neg] using h
    rw [hg]

private theorem card_image_add_neg (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ.image fun g : G => (g, -g)).card = Fintype.card G :=
  (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).trans Finset.card_univ

/-- **Randomness Optimality of `fknAddPSM`**: any correct and perfectly private 2-party PSM for
group addition on `G` uses at least `Fintype.card G` randomness outcomes, matching `fknAddPSM G`
with `R = G`. -/
theorem add_card_rand_ge {G : Type*} [AddGroup G] [Fintype G] {M : Fin 2 → Type*} {R : Type*}
    [Fintype R] (P : PSMScheme (Fin 2) (fun _ => G) M R G)
    (hcorr : P.IsCorrect (fun x => x 0 + x 1))
    (hpriv : P.IsPerfectlyPrivate (fun x => x 0 + x 1)) :
    Fintype.card G ≤ Fintype.card R := by
  classical
  have hle := P.foolingSet_card_rand_le hcorr hpriv (isFoolingSet_add G)
  simpa only [card_image_add_neg] using hle

/-- **Message-Space Lower Bound for Group Addition**: any `IsCorrect` 2-party PSM for addition on
`G` requires at least `Fintype.card G` distinct message tuples. -/
theorem add_card_msg_ge {G : Type*} [AddGroup G] [Fintype G] {M : Fin 2 → Type*} {R : Type*}
    [Fintype (∀ i : Fin 2, M i)] (P : PSMScheme (Fin 2) (fun _ => G) M R G)
    (hcorr : P.IsCorrect (fun x => x 0 + x 1)) :
    Fintype.card G ≤ Fintype.card (∀ i : Fin 2, M i) := by
  classical
  have hle := P.foolingSet_card_msg_le hcorr (isFoolingSet_add G)
  simpa only [card_image_add_neg] using hle

/-- **Randomness Lower Bound for Equality**: any correct and perfectly private 2-party PSM for
`equality` on `α` requires `Fintype.card α ≤ Fintype.card R`. -/
theorem equality_card_rand_ge {α : Type*} [Fintype α] [DecidableEq α] {M : Fin 2 → Type*}
    {R : Type*} [Fintype R] (P : PSMScheme (Fin 2) (fun _ => α) M R Bool)
    (hcorr : P.IsCorrect (fun x => equality (x 0) (x 1)))
    (hpriv : P.IsPerfectlyPrivate (fun x => equality (x 0) (x 1))) :
    Fintype.card α ≤ Fintype.card R := by
  have hF : IsFoolingSet (fun a b => equality (((piFinTwoEquiv (fun _ => α)).symm (a, b)) 0)
      (((piFinTwoEquiv (fun _ => α)).symm (a, b)) 1)) true
      (Finset.univ.image fun a : α => (a, a)) :=
    isFoolingSet_equality Finset.univ
  have hle := P.foolingSet_card_rand_le hcorr hpriv hF
  have hcard : (Finset.univ.image fun a : α => (a, a)).card = Fintype.card α :=
    (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).trans Finset.card_univ
  rwa [hcard] at hle

/-- **Exponential Randomness Lower Bound for Disjointness**: any correct and perfectly private
2-party PSM for `n`-bit set disjointness requires at least `2 ^ n` shared randomness outcomes. -/
theorem disjointness_card_rand_ge {n : ℕ} {M : Fin 2 → Type*} {R : Type*} [Fintype R]
    (P : PSMScheme (Fin 2) (fun _ => BitString n) M R Bool)
    (hcorr : P.IsCorrect (fun x => disjointness (x 0) (x 1)))
    (hpriv : P.IsPerfectlyPrivate (fun x => disjointness (x 0) (x 1))) :
    2 ^ n ≤ Fintype.card R := by
  have hF : IsFoolingSet (fun a b => disjointness
      (((piFinTwoEquiv (fun _ => BitString n)).symm (a, b)) 0)
      (((piFinTwoEquiv (fun _ => BitString n)).symm (a, b)) 1)) true
      (Finset.univ.image fun x : BitString n => (x, fun i => !x i)) :=
    isFoolingSet_disjointness Finset.univ
  have hle := P.foolingSet_card_rand_le hcorr hpriv hF
  have hcard : (Finset.univ.image fun x : BitString n => (x, fun i => !x i)).card = 2 ^ n :=
    (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).trans
      (Finset.card_univ.trans BitString.card)
  rwa [hcard] at hle

/-- The pair `{(false, true), (true, false)}` is a 2-element fooling set for 2-party Boolean
`AND` with value `false`. -/
theorem isFoolingSet_boolAnd :
    IsFoolingSet (fun a b : Bool => a && b) false {(false, true), (true, false)} := by
  simp only [IsFoolingSet, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  decide

/-- Any correct and perfectly private 2-party PSM for Boolean `AND` requires at least `2`
shared randomness outcomes. -/
theorem and_card_rand_ge {M : Fin 2 → Type*} {R : Type*} [Fintype R]
    (P : PSMScheme (Fin 2) (fun _ => Bool) M R Bool)
    (hcorr : P.IsCorrect (fun x => x 0 && x 1))
    (hpriv : P.IsPerfectlyPrivate (fun x => x 0 && x 1)) :
    2 ≤ Fintype.card R :=
  P.foolingSet_card_rand_le hcorr hpriv isFoolingSet_boolAnd

/-- **Kilian Monoid-Program Randomness Lower Bound**: any correct and perfectly private
`kilianMonoidPSM Q σ` for a 2-party function with fooling set `S` satisfies
`S.card ≤ (Fintype.card G) ^ (Q.toList.length - 1)`. -/
theorem kilianMonoidPSM_card_rand_ge {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Q : MonoidProgram (Fin 2) α G) (σ : G) {f : (Fin 2 → α) → Bool}
    (hcorr : (kilianMonoidPSM Q σ).IsCorrect f)
    (hpriv : (kilianMonoidPSM Q σ).IsPerfectlyPrivate f)
    {c : Bool} {S : Finset (α × α)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv (fun _ => α)).symm (a, b))) c S) :
    S.card ≤ Fintype.card G ^ (Q.toList.length - 1) := by
  simpa [kilianMonoidPSM, Fintype.card_fun, Fintype.card_fin] using
    (kilianMonoidPSM Q σ).foolingSet_card_rand_le hcorr hpriv hF

end ProtocolLowerBounds

section BiasTightnessAndKeyShortage

/-- Convex mixture `(1 - p) * μ + p * PMF.pure r₀` built from `PMF.coin`. -/
@[expose] noncomputable def convexRand {R : Type*} (r₀ : R) (p : ℝ≥0) (hp : p ≤ 1)
    (μ : PMF R) : PMF R :=
  (PMF.coin ⟨p, p.coe_nonneg, hp⟩).bind fun hit => if hit then PMF.pure r₀ else μ

/-- Explicit point probability formula for `convexRand`. -/
theorem convexRand_apply {R : Type*} [DecidableEq R] (r₀ : R) (p : ℝ≥0) (hp : p ≤ 1)
    (μ : PMF R) (r : R) :
    convexRand r₀ p hp μ r =
      (p : ℝ≥0∞) * (if r = r₀ then 1 else 0) + (1 - (p : ℝ≥0∞)) * μ r := by
  rw [convexRand, PMF.bind_apply, tsum_bool]
  have htrue : PMF.coin ⟨p, p.coe_nonneg, hp⟩ true = (p : ℝ≥0∞) := by
    rw [PMF.coin_apply, ite_eq_left rfl, ENNReal.ofReal_coe_nnreal]
  have hfalse : PMF.coin ⟨p, p.coe_nonneg, hp⟩ false = 1 - (p : ℝ≥0∞) := by
    rw [PMF.coin_apply, ite_eq_right Bool.false_ne_true,
      ENNReal.ofReal_sub 1 p.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  simp only [Bool.false_eq_true, ↓reduceIte, hfalse, htrue, PMF.pure_apply]
  split_ifs with h
  · simp [add_comm]
  · simp [add_comm]

/-- Mixing probability mass `p` on `r₀` into `μ` stays within `CloseTo` distance `p` of `μ`. -/
theorem closeTo_convexRand {R : Type*} (r₀ : R) (p : ℝ≥0) (hp : p ≤ 1) (μ : PMF R) :
    CloseTo (convexRand r₀ p hp μ) μ p := by
  classical
  refine CloseTo.of_one_sub_mul_le fun r => ?_
  rw [convexRand_apply]
  exact le_add_self

/-- First-coordinate referee distinguisher for two-party `fknAddPSM G`. -/
@[expose] def fknAddFstDistinguisher {G : Type*} [DecidableEq G] (r₀ : G)
    (m : Fin 2 → G) : ProbComp Bool :=
  pure (decide (m 0 = r₀))

private theorem fknAddPSM_withRandDist_fst_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (μ : PMF G) (r₀ a : G) :
    ((((fknAddPSM G).withRandDist μ).msgDist ![a, -a]).bind fun m =>
      ProbComp.eval (fknAddFstDistinguisher r₀ m)) true = μ (r₀ - a) := by
  change ((μ.map ((fknAddPSM G).msg ![a, -a])).bind
    fun m => ProbComp.eval (fknAddFstDistinguisher r₀ m)) true = μ (r₀ - a)
  rw [PMF.bind_map, PMF.bind_apply, tsum_eq_single (r₀ - a)]
  · simp [PSMScheme.msg, fknAddPSM, fknAddFstDistinguisher, add_sub_cancel]
  · intro r hr
    have hneq : a + r ≠ r₀ := fun h => hr (eq_sub_of_add_eq' h)
    simp [PSMScheme.msg, fknAddPSM, fknAddFstDistinguisher, hneq]

/-- **Exact Linear Bias Tightness on `fknAddPSM`**: biasing `PMF.uniformOfFintype G` via
`convexRand r₀ p hp` (within `CloseTo` distance `p`) gives exact distinguishing advantage `p`
between `![0, 0]` and `![g, -g]` whenever `g ≠ 0` (tight within factor `2` of the `2 * ρ` upper
bound of `psmMsg_indistinguishableWithin_withRandDist`). -/
theorem advantage_fknAddPSM_convexRand {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r₀ g : G) (hg : g ≠ 0) (p : ℝ≥0) (hp : p ≤ 1) :
    let S := (fknAddPSM G).withRandDist (convexRand r₀ p hp (PMF.uniformOfFintype G))
    let D : (Fin 2 → G) → Game := fun m => ProbComp.eval (fknAddFstDistinguisher r₀ m)
    Game.advantage ((S.msgDist ![0, 0]).bind D) ((S.msgDist ![g, -g]).bind D) = p := by
  intro S D
  have hne : r₀ - g ≠ r₀ := fun h =>
    hg (by simpa using congrArg (fun z => r₀ - z) h)
  have hp0 : Game.succProbability ((S.msgDist ![0, 0]).bind D) =
      p + (1 - p) * (Fintype.card G : ℝ≥0)⁻¹ := by
    have heval := fknAddPSM_withRandDist_fst_eq (convexRand r₀ p hp (PMF.uniformOfFintype G)) r₀ 0
    rw [neg_zero, sub_zero, convexRand_apply, ite_eq_left rfl, mul_one,
      PMF.uniformOfFintype_apply] at heval
    ennreal_to_nnreal [Game.succProbability] using heval
  have hp1 : Game.succProbability ((S.msgDist ![g, -g]).bind D) =
      (1 - p) * (Fintype.card G : ℝ≥0)⁻¹ := by
    have heval := fknAddPSM_withRandDist_fst_eq (convexRand r₀ p hp (PMF.uniformOfFintype G)) r₀ g
    rw [convexRand_apply, ite_eq_right hne, mul_zero, zero_add, PMF.uniformOfFintype_apply] at heval
    ennreal_to_nnreal [Game.succProbability] using heval
  rw [Game.advantage, hp0, hp1, NNReal.nnDist_eq]
  have hle : (1 - p) * (Fintype.card G : ℝ≥0)⁻¹ ≤ p + (1 - p) * (Fintype.card G : ℝ≥0)⁻¹ :=
    le_add_self
  rw [tsub_eq_zero_of_le hle, max_eq_left zero_le, add_tsub_cancel_right]

/-- Concrete `Game.IndistinguishableWithin` refutation below `p` for `convexRand` on
`fknAddPSM G`, holding for any `Within` admitting `fknAddFstDistinguisher r₀` (`hw`) without
requiring an encoded machine-time certificate. -/
theorem not_fknAddPSM_convexRand_indistinguishableWithin_lt {Resource : Type*}
    (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r₀ g : G) (hg : g ≠ 0) (p : ℝ≥0) (hp : p ≤ 1)
    (Within : ℕ → Resource → (∀ _n, (Fin 2 → G) → Game) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource)
    (hw : Within n r fun _ m => ProbComp.eval (fknAddFstDistinguisher r₀ m))
    (hε : ε n r < p) :
    ¬ Game.IndistinguishableWithin
      (psmMsgGame (fun _ => (fknAddPSM G).withRandDist
        (convexRand r₀ p hp (PMF.uniformOfFintype G)))
        (fun _ => ![0, 0]) (fun _ => ![g, -g]) false)
      (psmMsgGame (fun _ => (fknAddPSM G).withRandDist
        (convexRand r₀ p hp (PMF.uniformOfFintype G)))
        (fun _ => ![0, 0]) (fun _ => ![g, -g]) true)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte,
      advantage_fknAddPSM_convexRand r₀ g hg p hp] using hε)

/-- Dropping a single outcome `r₀` from `PMF.uniformOfFintype G` (`2 ≤ Fintype.card G`) shifts the
shared-randomness distribution by at most `(Fintype.card G : ℝ≥0)⁻¹` in `CloseTo` (cf. exact
TV distance via `PMF.dist_uniformOfFinset_of_card_le`). -/
theorem closeTo_uniformOfFinset_erase {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (r₀ : G) :
    have hne : (Finset.univ.erase r₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ]
      omega
    CloseTo (PMF.uniformOfFinset (Finset.univ.erase r₀) hne) (PMF.uniformOfFintype G)
      (Fintype.card G : ℝ≥0)⁻¹ := by
  intro hne
  refine CloseTo.symm ?_
  have hle_out : ∀ r ∉ ({r₀} : Set G),
      PMF.uniformOfFintype G r ≤ PMF.uniformOfFinset (Finset.univ.erase r₀) hne r := by
    intro r hr
    have hrne : r ≠ r₀ := hr
    simp only [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, Finset.mem_erase,
      Finset.mem_univ, and_true, ite_eq_left hrne]
    refine ENNReal.inv_le_inv.mpr ?_
    exact_mod_cast (Finset.card_erase_lt_of_mem (Finset.mem_univ r₀)).le.trans_eq
      Finset.card_univ
  have hbad := CloseTo.of_le_off_event ({r₀} : Set G) hle_out
  simpa [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega : Fintype.card G ≠ 0))] using hbad

/-- Punctured uniform randomness (omitting `r₀` from `G`, `g ≠ 0`) gives exact distinguishing
advantage `((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹` on `fknAddPSM G` between `![0, 0]` and `![g, -g]`,
attaining the factor-`2` bound `2 * |G|⁻¹ = 1` at `|G| = 2`. -/
theorem advantage_fknAddPSM_erase_uniform {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r₀ g : G) (hg : g ≠ 0) :
    have hne : (Finset.univ.erase r₀).Nonempty :=
      ⟨r₀ - g, Finset.mem_erase.mpr
        ⟨fun h => hg (by simpa using congrArg (fun z => r₀ - z) h), Finset.mem_univ _⟩⟩
    let S := (fknAddPSM G).withRandDist (PMF.uniformOfFinset (Finset.univ.erase r₀) hne)
    let D : (Fin 2 → G) → Game := fun m => ProbComp.eval (fknAddFstDistinguisher r₀ m)
    Game.advantage ((S.msgDist ![0, 0]).bind D) ((S.msgDist ![g, -g]).bind D) =
      ((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹ := by
  intro hne S D
  have hne_rg : r₀ - g ≠ r₀ := fun h =>
    hg (by simpa using congrArg (fun z => r₀ - z) h)
  have h0 : ((S.msgDist ![0, 0]).bind D) true = 0 := by
    have heval :=
      fknAddPSM_withRandDist_fst_eq (PMF.uniformOfFinset (Finset.univ.erase r₀) hne) r₀ 0
    simpa [S, D, PMF.uniformOfFinset_apply] using heval
  have h1 : ((S.msgDist ![g, -g]).bind D) true = ((Fintype.card G - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have heval :=
      fknAddPSM_withRandDist_fst_eq (PMF.uniformOfFinset (Finset.univ.erase r₀) hne) r₀ g
    have hmem : r₀ - g ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hne_rg, Finset.mem_univ _⟩
    simpa [S, D, PMF.uniformOfFinset_apply, hmem,
      Finset.card_erase_of_mem (Finset.mem_univ r₀)] using heval
  have h1' : Game.succProbability ((S.msgDist ![g, -g]).bind D) =
      ((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using h1
  have h0' : Game.succProbability ((S.msgDist ![0, 0]).bind D) = 0 := by
    ennreal_to_nnreal [Game.succProbability] using h0
  rw [Game.advantage, h0', h1', NNReal.nnDist_eq, tsub_eq_zero_of_le zero_le, tsub_zero,
    max_eq_right zero_le]

/-- **Shannon Key-Shortage Lift to 1-Party PSM**: whenever `|K| < |M|` for a deterministic
Shannon cipher `(enc, dec)` (`∀ k, LeftInverse (dec k) (enc k)`), any starting message `m₀`
determines `m₁ ≠ m₀` and `c₀` such that `psmPointDistinguisher (fun _ => c₀)` separates
`m₀` from `m₁` in `psmOfEncScheme (ProbComp.eval sampleKey) enc` with advantage at least
`(Fintype.card K : ℝ≥0)⁻¹` (reusing
`PerfectSecrecy.exists_keyShortageDistinguisher_advantage_ge`). -/
theorem exists_psmOfEncScheme_advantage_ge {K M C : Type}
    [Fintype K] [Nonempty K] [Fintype M] [DecidableEq C]
    (enc : K → M → C) (dec : K → C → M) (hdec : ∀ k, Function.LeftInverse (dec k) (enc k))
    (hcard : Fintype.card K < Fintype.card M) (sampleKey : ProbComp K) (m₀ : M) :
    ∃ m₁ : M, ∃ c₀ : C, m₁ ≠ m₀ ∧
      (Fintype.card K : ℝ≥0)⁻¹ ≤
        Game.advantage
          (((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist (fun _ => m₀)).bind
            (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m)))
          (((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist (fun _ => m₁)).bind
            (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m))) := by
  obtain ⟨m₁, c₀, hm₁, _, hadv⟩ :=
    PerfectSecrecy.exists_keyShortageDistinguisher_advantage_ge
      enc dec hdec hcard sampleKey (fun _ _ => true) m₀
  refine ⟨m₁, c₀, hm₁, ?_⟩
  have hbit (b : Bool) :
      ((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist
          (fun _ => if b then m₁ else m₀)).bind
          (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m)) =
        ProbComp.eval ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey (fun _ _ => true)
          (PerfectSecrecy.keyShortageDistinguisher m₀ m₁ c₀) b) := by
    cases b <;>
    · simp only [PSMScheme.msgDist, psmOfEncScheme, psmPointDistinguisher, ProbComp.eval_pure,
        Cipher.oneTimeExperiment, Cipher.ofPure, PerfectSecrecy.keyShortageDistinguisher,
        lrExperiment, ProbComp.eval_bind, MessagePair.select_false, MessagePair.select_true,
        Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_map]
      refine congrArg (ProbComp.eval sampleKey).bind (funext fun k => ?_)
      exact congrArg PMF.pure (decide_eq_decide.mpr (by simp [PSMScheme.msg, _root_.funext_iff]))
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    (hbit false).symm ▸ (hbit true).symm ▸ hadv rfl

end BiasTightnessAndKeyShortage

end Cslib.Crypto.Protocols.MPC
