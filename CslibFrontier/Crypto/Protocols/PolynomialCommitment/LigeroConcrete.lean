/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroBatchIOP
-- Unfolds unexposed `ligeroProximityReduction` for `ligeroZeroProver` sharpness evaluation:
import all CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Ligero proximity, round-by-round, and BCS/ROM `SuccWithin` bounds and sharpness

Packages the Ligero interleaved proximity and two-channel BCS random-oracle soundness theorems from
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity` and
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroBatchIOP` as concrete
`Game.SuccWithin` bounds, and constructs an explicit `(e + 1)`-corrupted Reed–Solomon instance and
zero-combination cheating prover demonstrating tightness of both the `1 / |F|` row-combination
floor and the `((n - (e + 1)) / n) ^ q` column-query decay.

## Main definitions

* `Cslib.Crypto.Protocols.LigeroProverInstance`, `Cslib.Crypto.Protocols.ligeroProximityGame`:
  plain-model Ligero proximity acceptance game parameterized by column-query count `q`.
* `Cslib.Crypto.Protocols.ligeroRowEscapeGame`, `Cslib.Crypto.Protocols.ligeroColEscapeGame`,
  `Cslib.Crypto.Protocols.LigeroColEscapeConfig`: round-by-round row-combination and `q`-column
  query escape games.
* `Cslib.Crypto.Protocols.LigeroBCSBudget`, `Cslib.Crypto.Protocols.LigeroBCSWithin`:
  three-coordinate `(proverMT, proverFS, verifierMT)` query budget for two-channel BCS/ROM provers
  and verifier openings.
* `Cslib.Crypto.Protocols.reedSolomonBadColsMatrix`, `Cslib.Crypto.Protocols.ligeroZeroProver`:
  1-row `(e + 1)`-corrupted matrix and constant-zero cheating prover for sharpness witnesses.

## Main results

* `Cslib.Crypto.Protocols.ligeroProximity_succWithin_of_three_mul_lt_minDist`: concrete
  `Game.SuccWithin` soundness for general linear codes with `3 * e < minDist`.
* `Cslib.Crypto.Protocols.ligeroProximity_reedSolomon_succWithin`: concrete `Game.SuccWithin`
  soundness for Reed–Solomon codes across the full unique-decoding radius `2 * e + k ≤ n`.
* `Cslib.Crypto.Protocols.ligeroRowEscape_succWithin_of_three_mul_lt_minDist`,
  `Cslib.Crypto.Protocols.ligeroRowEscape_reedSolomon_succWithin`,
  `Cslib.Crypto.Protocols.ligeroColEscape_succWithin`: round-by-round `Game.SuccWithin` escape
  bounds.
* `Cslib.Crypto.Protocols.rsAffineBatchProximityBCS_succWithin_unique`,
  `Cslib.Crypto.Protocols.rsCurveBatchProximityBCS_succWithin_unique`: concrete
  `Game.SuccWithin` bounds over `(t_MT, t_FS, q_V)` for two-channel BCS/ROM Reed–Solomon tests.
* `Cslib.Crypto.Protocols.reedSolomonBadColsMatrix_not_mem_lang`,
  `Cslib.Crypto.Protocols.succProbability_ligeroProximityGame_zeroProver`,
  `Cslib.Crypto.Protocols.not_ligeroProximity_succWithin_lt`: exact acceptance probability
  `1 / |F| + (1 - 1 / |F|) * ((n - (e + 1)) / n) ^ q` on a genuine distance-`(e + 1)` matrix,
  refuting any tighter `Game.SuccWithin` bound.

This module uses `import all` on `LigeroProximity` solely to unfold `ligeroProximityReduction`
(declared in `public section` without `@[expose]`) when computing the exact acceptance probability
of `ligeroZeroProver`.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols

open Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Interactive Cslib.Interactive.Spec
  Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-- Cheating-prover instance for the plain-model Ligero proximity test: a candidate `m × n`
matrix together with a `q`-indexed prover strategy. -/
structure LigeroProverInstance (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m l n : ℕ) where
  /-- Purported codeword matrix `M : m × n`. -/
  matrix : Matrix (Fin m) (Fin n) F
  /-- Prover strategy for the `q`-column proximity reduction. -/
  strategy : (q : ℕ) →
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (ligeroProximitySpec m l n q F) Unit)

/-- Plain-model Ligero proximity acceptance game at column-query count `q`. -/
noncomputable def ligeroProximityGame {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {l n : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F)
    (adv : LigeroProverInstance F m l n) (q : ℕ) : Game :=
  (World.plain.eval ((ligeroProximityReduction m G q).verifier.execute adv.matrix
    (adv.strategy q))).map (fun r => r.output.isSome)

private theorem succProbability_ligeroProximityGame_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) {l n : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F)
    (adv : LigeroProverInstance F m l n) (q : ℕ) :
    (Game.succProbability (ligeroProximityGame m G adv q) : ℝ≥0∞) =
      (World.plain.eval ((ligeroProximityReduction m G q).verifier.execute adv.matrix
        (adv.strategy q))).toOuterMeasure
        {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
  rw [Game.succProbability, ligeroProximityGame,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext r
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Option.isSome_iff_exists]

/-- **Concrete `Game.SuccWithin` soundness for general linear codes within `d / 3`**: against any
matrix outside `ligeroProximityLang m G e` and any prover strategy, `q` column checks accept with
probability at most `(e + 1) / |F| + ((n - (e + 1)) / n) ^ q`. -/
theorem ligeroProximity_succWithin_of_three_mul_lt_minDist {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) {l n e : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F)
    (hmin : 3 * (e : ℕ∞) < minDist (codeOfGenerator G : Set (Fin n → F))) :
    Game.SuccWithin (ligeroProximityGame m G)
      (fun _ (_ : Unit) adv => adv.matrix ∉ ligeroProximityLang m G e)
      (fun q _ => ((e + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) +
        (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q) := by
  intro q _ adv hnot
  have hsound := ligeroProximityReduction_sound_of_three_mul_lt_minDist m (q := q) hmin
    adv.matrix hnot Unit (adv.strategy q)
  rw [← succProbability_ligeroProximityGame_eq m G adv q] at hsound
  have hcast : ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
      (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q =
      (((((e + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) +
        (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q : ℝ≥0)) : ℝ≥0∞) := by
    simp only [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne n)), ENNReal.coe_pow, ENNReal.coe_natCast]
  rw [hcast] at hsound
  exact ENNReal.coe_le_coe.mp hsound

/-- **Concrete `Game.SuccWithin` soundness for Reed–Solomon codes within `2 * e + k ≤ n`**:
against any matrix outside `ligeroProximityLang m (reedSolomonGenerator α k) e` and any prover
strategy, `q` column checks accept with probability at most `n / |F| + ((n - (e + 1)) / n) ^ q`. -/
theorem ligeroProximity_reedSolomon_succWithin {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {k n e : ℕ} [NeZero n] {α : Fin n → F} (hα : Function.Injective α)
    (hunique : 2 * e + k ≤ n) :
    Game.SuccWithin (ligeroProximityGame m (reedSolomonGenerator α k))
      (fun _ (_ : Unit) adv => adv.matrix ∉ ligeroProximityLang m (reedSolomonGenerator α k) e)
      (fun q _ => (n : ℝ≥0) / (Fintype.card F : ℝ≥0) +
        (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q) := by
  intro q _ adv hnot
  have hsound := ligeroProximityReduction_reedSolomon_sound m (q := q) hα hunique
    adv.matrix hnot Unit (adv.strategy q)
  rw [← succProbability_ligeroProximityGame_eq m (reedSolomonGenerator α k) adv q] at hsound
  have hcast : (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
      (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q =
      ((((n : ℝ≥0) / (Fintype.card F : ℝ≥0) +
        (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q : ℝ≥0)) : ℝ≥0∞) := by
    simp only [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne n)), ENNReal.coe_pow, ENNReal.coe_natCast]
  rw [hcast] at hsound
  exact ENNReal.coe_le_coe.mp hsound

/-- Round-1 row-combination escape game: draws uniform `r : Fin m → F` and tests whether
`r ᵥ* M` lands within Hamming distance `e` of `codeOfGenerator G`. -/
noncomputable def ligeroRowEscapeGame {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m l n : ℕ} (G : Matrix (Fin l) (Fin n) F) (e : ℕ) (M : Matrix (Fin m) (Fin n) F) : Game :=
  (PMF.uniformOfFintype (Fin m → F)).map fun r =>
    open Classical in decide (∃ c ∈ codeOfGenerator G, hammingDist (r ᵥ* M) c ≤ e)

/-- Round-2 column-query escape game: draws `q` uniform column indices `Q : Fin q → Fin n` and
tests whether all `q` column checks `ligeroColumnCheck G M r v (Q t)` pass. -/
noncomputable def ligeroColEscapeGame {F : Type} [Semiring F] [DecidableEq F]
    {m l n : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F) (M : Matrix (Fin m) (Fin n) F)
    (r : Fin m → F) (v : Fin l → F) (q : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin q → Fin n)).map fun Q =>
    decide (∀ t : Fin q, ligeroColumnCheck G M r v (Q t) = true)

private theorem succProbability_ligeroRowEscapeGame_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m l n : ℕ} (G : Matrix (Fin l) (Fin n) F) (e : ℕ)
    (M : Matrix (Fin m) (Fin n) F) :
    (Game.succProbability (ligeroRowEscapeGame G e M) : ℝ≥0∞) =
      open Classical in
      (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {r | ∃ c ∈ codeOfGenerator G, hammingDist (r ᵥ* M) c ≤ e} := by
  classical
  rw [Game.succProbability, ligeroRowEscapeGame,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext r
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]

/-- Concrete round-1 `Game.SuccWithin` escape bound for linear codes with `3 * e < minDist`. -/
theorem ligeroRowEscape_succWithin_of_three_mul_lt_minDist {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) {l n e : ℕ} (G : Matrix (Fin l) (Fin n) F)
    (hmin : 3 * (e : ℕ∞) < minDist (codeOfGenerator G : Set (Fin n → F))) :
    Game.SuccWithin (fun (M : Matrix (Fin m) (Fin n) F) _ => ligeroRowEscapeGame G e M)
      (fun _ (_ : Unit) M => M ∉ ligeroProximityLang m G e)
      (fun _ _ => ((e + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0)) := by
  intro _ _ M hM
  have hfar : ∀ V ∈ interleavedLinear (Fin m) (codeOfGenerator G),
      e < hammingDist (Function.swap M) V := fun V hV => by
    by_contra hle
    exact hM ⟨V, hV, Nat.le_of_not_lt hle⟩
  have hb := toOuterMeasure_sum_smul_close_le_of_three_mul_lt_minDist hmin hfar
  simp only [← Matrix.vecMul_eq_sum_smul_swap] at hb
  rw [← succProbability_ligeroRowEscapeGame_eq G e M,
    show ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
      ((((e + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) by
      simp only [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        ENNReal.coe_natCast]] at hb
  exact ENNReal.coe_le_coe.mp hb

/-- Concrete round-1 `Game.SuccWithin` escape bound for Reed–Solomon codes across
`2 * e + k ≤ n`. -/
theorem ligeroRowEscape_reedSolomon_succWithin {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {k n e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (hunique : 2 * e + k ≤ n) :
    Game.SuccWithin (fun (M : Matrix (Fin m) (Fin n) F) _ =>
        ligeroRowEscapeGame (reedSolomonGenerator α k) e M)
      (fun _ (_ : Unit) M => M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e)
      (fun _ _ => (n : ℝ≥0) / (Fintype.card F : ℝ≥0)) := by
  intro _ _ M hM
  have hfar : ∀ V ∈ interleavedLinear (Fin m) (reedSolomon α k),
      e < hammingDist (Function.swap M) V := fun V hV => by
    by_contra hle
    exact hM ⟨V, by rwa [codeOfGenerator_reedSolomonGenerator], Nat.le_of_not_lt hle⟩
  have hb := toOuterMeasure_sum_smul_reedSolomon_close_le hα
    (by simpa only [Fintype.card_fin] using hunique) hfar
  simp only [← codeOfGenerator_reedSolomonGenerator, ← Matrix.vecMul_eq_sum_smul_swap,
    Fintype.card_fin] at hb
  rw [← succProbability_ligeroRowEscapeGame_eq (reedSolomonGenerator α k) e M,
    show (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
      (((n : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) by
      simp only [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        ENNReal.coe_natCast]] at hb
  exact ENNReal.coe_le_coe.mp hb

/-- Row-combination challenge and purported matrix-codeword pair for the round-2 column check. -/
structure LigeroColEscapeConfig (F : Type) (m l n : ℕ) where
  /-- Purported `m × n` codeword matrix. -/
  matrix : Matrix (Fin m) (Fin n) F
  /-- Verifier row-combination vector `r : Fin m → F`. -/
  rowChal : Fin m → F
  /-- Prover-claimed combined vector `v : Fin l → F`. -/
  claimVec : Fin l → F

/-- Concrete round-2 `Game.SuccWithin` column-query escape bound: when `r ᵥ* M` is at Hamming
distance `> e` from `v ᵥ* G`, `q` uniform column checks accept with probability at most
`((n - (e + 1)) / n) ^ q`. -/
theorem ligeroColEscape_succWithin {F : Type} [Semiring F] [DecidableEq F]
    {m l n : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F) (e : ℕ) :
    Game.SuccWithin
      (fun (cfg : LigeroColEscapeConfig F m l n) q =>
        ligeroColEscapeGame G cfg.matrix cfg.rowChal cfg.claimVec q)
      (fun _ (_ : Unit) cfg => e < hammingDist (cfg.rowChal ᵥ* cfg.matrix) (cfg.claimVec ᵥ* G))
      (fun q _ => (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q) := by
  intro q _ ⟨M, r, v⟩ hfar
  have hb := toOuterMeasure_ligeroColumnCheck_all_le G M r v hfar (q := q)
  have hcast : (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q =
      (((((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q : ℝ≥0) : ℝ≥0∞) := by
    simp only [ENNReal.coe_pow, ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne n)),
      ENNReal.coe_natCast]
  rw [hcast] at hb
  have hprob : (Game.succProbability (ligeroColEscapeGame G M r v q) : ℝ≥0∞) =
      (PMF.uniformOfFintype (Fin q → Fin n)).toOuterMeasure
        {Q | ∀ t : Fin q, ligeroColumnCheck G M r v (Q t) = true} := by
    rw [Game.succProbability, ligeroColEscapeGame,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    congr 1
    ext Q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
  exact ENNReal.coe_le_coe.mp (le_of_eq_of_le hprob hb)

/-- Three-coordinate `(proverMT, proverFS, verifierMT)` query budget for two-channel BCS/ROM
provers and verifier proof openings against `rsBatchProximityIOP`. -/
structure LigeroBCSBudget where
  /-- Prover Merkle-tree oracle queries. -/
  proverMT : ℕ
  /-- Prover Fiat–Shamir oracle queries. -/
  proverFS : ℕ
  /-- Verifier Merkle-tree opening queries. -/
  verifierMT : ℕ

/-- Query-budget admissibility predicate for two-channel BCS/ROM provers and verifier proof
openings against `rsBatchProximityIOP`. -/
def LigeroBCSWithin {F BatchChal : Type} [Field F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) (encSym : F → List Bool)
    (_ : ℕ) (r : LigeroBCSBudget)
    (P : OracleComp
      (BCSROMSpec (Matrix (Fin m) (Fin (2 ^ d)) F) (LigeroIOPChal BatchChal d q))
      (Matrix (Fin m) (Fin (2 ^ d)) F × BCSProof 2 F)) : Prop :=
  IsCostBounded bcsMTCost P r.proverMT ∧
    IsCostBounded bcsFSCost P r.proverFS ∧
    ∀ M prf, (M, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM (rsBatchProximityIOP m hk α q weights) encSym M prf)
        r.verifierMT

/-- **Two-channel BCS/ROM `Game.SuccWithin` soundness for affine-batched Reed–Solomon proximity**
across `2 * e + k ≤ 2 ^ d`, parameterized by Merkle digest length `σ` and `LigeroBCSBudget`. -/
theorem rsAffineBatchProximityBCS_succWithin_unique {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) {d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F}
    (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : F) :
    Game.SuccWithin
      (fun P σ => bcsSoundnessGame (rsAffineBatchProximityIOP m hk α q) encSym
        (ligeroProximityLang m (reedSolomonGenerator α k) e) P σ)
      (LigeroBCSWithin m hk α q id encSym)
      (fun σ r =>
        ((r.proverFS + 2 : ℕ) : ℝ≥0) *
            (max (((2 : ℝ≥0) ^ d) / (Fintype.card F : ℝ≥0))
                ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ d)) ^ q) +
              ((r.proverFS + 2 : ℕ) : ℝ≥0) *
                ((1 : ℝ≥0) / (Fintype.card F ^ m * (2 ^ d) ^ q : ℕ))) +
          ((r.proverMT + r.verifierMT : ℕ) : ℝ≥0) *
            (((3 * (r.proverMT + r.verifierMT) + 2 * (r.proverFS + 2) : ℕ) : ℝ≥0) *
              ((1 : ℝ≥0) / (2 : ℝ≥0) ^ σ))) := by
  intro σ ⟨t_MT, t_FS, q_V⟩ P ⟨hMT, hFS, hV⟩
  have hb := rsAffineBatchProximityBCS_romSoundness_unique m hk hα hunique hdec defaultSym σ
    hMT hFS hV
  rw [Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
  refine hb.trans_eq ?_
  have h2d : ((2 : ℝ≥0) ^ d) ≠ 0 := by positivity
  have hcard : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : ((Fintype.card F ^ m * (2 ^ d) ^ q : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have h2s : ((2 : ℝ≥0) ^ σ) ≠ 0 := by positivity
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_max,
    ENNReal.coe_div hcard, ENNReal.coe_div h2d, ENNReal.coe_div hden, ENNReal.coe_div h2s,
    ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_natCast, ENNReal.coe_ofNat]

/-- **Two-channel BCS/ROM `Game.SuccWithin` soundness for curve-batched Reed–Solomon proximity**
across `2 * e + k ≤ 2 ^ d`. -/
theorem rsCurveBatchProximityBCS_succWithin_unique {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) {d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F}
    (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : F) :
    Game.SuccWithin
      (fun P σ => bcsSoundnessGame (rsCurveBatchProximityIOP m hk α q) encSym
        (ligeroProximityLang m (reedSolomonGenerator α k) e) P σ)
      (LigeroBCSWithin m hk α q (ligeroPowWeights m) encSym)
      (fun σ r =>
        ((r.proverFS + 2 : ℕ) : ℝ≥0) *
            (max ((((m - 1) * 2 ^ d : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0))
                ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ d)) ^ q) +
              ((r.proverFS + 2 : ℕ) : ℝ≥0) *
                ((1 : ℝ≥0) / (Fintype.card F * (2 ^ d) ^ q : ℕ))) +
          ((r.proverMT + r.verifierMT : ℕ) : ℝ≥0) *
            (((3 * (r.proverMT + r.verifierMT) + 2 * (r.proverFS + 2) : ℕ) : ℝ≥0) *
              ((1 : ℝ≥0) / (2 : ℝ≥0) ^ σ))) := by
  intro σ ⟨t_MT, t_FS, q_V⟩ P ⟨hMT, hFS, hV⟩
  have hb := rsCurveBatchProximityBCS_romSoundness_unique m hk hα hunique hdec defaultSym σ
    hMT hFS hV
  rw [Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
  refine hb.trans_eq ?_
  have h2d : ((2 : ℝ≥0) ^ d) ≠ 0 := by positivity
  have hcard : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : ((Fintype.card F * (2 ^ d) ^ q : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have h2s : ((2 : ℝ≥0) ^ σ) ≠ 0 := by positivity
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_max,
    ENNReal.coe_div hcard, ENNReal.coe_div h2d, ENNReal.coe_div hden, ENNReal.coe_div h2s,
    ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_natCast, ENNReal.coe_ofNat]

/-- Explicit 1-row matrix with `1` in the first `e + 1` columns and `0` elsewhere, used to witness
sharpness of both the `1 / |F|` row-combination floor and the `((n - (e + 1)) / n) ^ q`
column-query decay. -/
def reedSolomonBadColsMatrix (F : Type) [Zero F] [One F] (n e : ℕ) : Matrix (Fin 1) (Fin n) F :=
  Matrix.of fun _ j => if j.val < e + 1 then 1 else 0

/-- Deterministic cheating prover that always sends the zero vector `0 : Fin l → F`. -/
noncomputable def ligeroZeroProver (m l n q : ℕ) (F : Type) [Zero F] :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (ligeroProximitySpec m l n q F) Unit) :=
  pure (show (Fin m → F) → ProbOracleComp OracleSpec.empty
      (ProbOracleComp OracleSpec.empty
        ((Fin l → F) × ((Fin q → Fin n) → ProbOracleComp OracleSpec.empty Unit))) from
    fun _ => pure (pure (0, fun _ => pure ())))

/-- When `1 ≤ k` and `2 * e + k < n`, `reedSolomonBadColsMatrix F n e` lies at distance `e + 1`
from `reedSolomon α k` and hence outside `ligeroProximityLang 1 (reedSolomonGenerator α k) e`. -/
theorem reedSolomonBadColsMatrix_not_mem_lang {F : Type} [Field F] [DecidableEq F]
    {k n e : ℕ} (hk : 1 ≤ k) {α : Fin n → F} (hα : Function.Injective α)
    (hlt : 2 * e + k < n) :
    reedSolomonBadColsMatrix F n e ∉ ligeroProximityLang 1 (reedSolomonGenerator α k) e := by
  classical
  rintro ⟨V, hV, hdist⟩
  have hc_mem : (fun j => V j 0) ∈ reedSolomon α k := by
    rw [mem_interleavedLinear, codeOfGenerator_reedSolomonGenerator] at hV
    exact hV 0
  have hrow_dist : hammingDist (reedSolomonBadColsMatrix F n e 0) (fun j => V j 0) ≤ e := by
    refine le_trans (Finset.card_le_card fun j hj => ?_) hdist
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj ⊢
    exact fun h => hj (congrFun h 0)
  have hnorm_row : hammingDist (reedSolomonBadColsMatrix F n e 0) 0 = e + 1 := by
    have hset : (Finset.univ.filter fun j : Fin n =>
        reedSolomonBadColsMatrix F n e 0 j ≠ (0 : F)) =
        Finset.univ.filter fun j : Fin n => j.val < e + 1 := by
      ext j
      simp [reedSolomonBadColsMatrix]
    have hbij : Fin (e + 1) ≃
        {j : Fin n // j ∈ Finset.univ.filter fun j : Fin n => j.val < e + 1} :=
      { toFun := fun i => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        invFun := fun j => ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hammingDist]
    simp_rw [Pi.zero_apply]
    rw [hset, ← Fintype.card_coe, Fintype.card_congr hbij.symm, Fintype.card_fin]
  rcases eq_or_ne (fun j => V j 0) 0 with hc0 | hcne
  · rw [hc0, hnorm_row] at hrow_dist; omega
  · have hmin : n - k + 1 ≤ hammingDist (fun j => V j 0) 0 := by
      simpa only [hammingDist_zero_right, Fintype.card_fin] using
        le_hammingNorm_of_mem_reedSolomon hα hc_mem hcne
    have htri := hammingDist_triangle (fun j => V j 0) (reedSolomonBadColsMatrix F n e 0) 0
    rw [hammingDist_comm (fun j => V j 0) (reedSolomonBadColsMatrix F n e 0)] at htri
    omega

private theorem ligeroProximityGame_zeroProver_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {l n : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F) (e q : ℕ) :
    ligeroProximityGame 1 G
        ⟨reedSolomonBadColsMatrix F n e, fun q' => ligeroZeroProver 1 l n q' F⟩ q =
      (PMF.uniformOfFintype F).bind fun r =>
        (PMF.uniformOfFintype (Fin q → Fin n)).map fun Q =>
          decide (r = 0 ∨ ∀ t : Fin q, e + 1 ≤ (Q t).val) := by
  let e1 : (Fin 1 → F) ≃ F := ⟨fun r => r 0, fun c _ => c, fun r => funext fun i => by
    fin_cases i; rfl, fun _ => rfl⟩
  have heval : ligeroProximityGame 1 G
      ⟨reedSolomonBadColsMatrix F n e, fun q' => ligeroZeroProver 1 l n q' F⟩ q =
      (PMF.uniformOfFintype (Fin 1 → F)).bind fun r =>
        (PMF.uniformOfFintype (Fin q → Fin n)).map fun Q =>
          decide (∀ t : Fin q, ligeroColumnCheck G (reedSolomonBadColsMatrix F n e) r 0 (Q t) =
            true) := by
    have hsam : (ligeroProximityReduction 1 G q).verifier.samplers =
        (ProbComp.uniform (Fin 1 → F), ProbComp.uniform (Fin q → Fin n), ()) := rfl
    rw [ligeroProximityGame, World.plain_eval_execute, hsam]
    simp only [ligeroZeroProver, plainLaw_bind, plainLaw_pure, PMF.pure_bind, runStrategy,
      plainLaw_sample, ProbComp.eval_uniform, PMF.bind_bind, PMF.map_bind, PMF.pure_map,
      Execution.output]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin 1 → F))) (funext fun r => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin q → Fin n))) (funext fun Q => ?_)
    rw [Function.comp_def, ligeroProximityReduction_outputOn]
    split_ifs with hchk <;> simp [hchk]
  rw [heval, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e1.symm, PMF.bind_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype F)) (funext fun r => ?_)
  refine congrArg (fun f => PMF.map f (PMF.uniformOfFintype (Fin q → Fin n))) (funext fun Q => ?_)
  have hiff : (∀ t : Fin q, ligeroColumnCheck G (reedSolomonBadColsMatrix F n e) (e1.symm r) 0
      (Q t) = true) ↔ (r = 0 ∨ ∀ t : Fin q, e + 1 ≤ (Q t).val) := by
    have hcol (t : Fin q) :
        ligeroColumnCheck G (reedSolomonBadColsMatrix F n e) (e1.symm r) 0 (Q t) = true ↔
          r = 0 ∨ e + 1 ≤ (Q t).val := by
      simp only [ligeroColumnCheck, Pi.zero_apply, Matrix.vecMul_apply_eq_sum,
        Fin.sum_univ_one, Fin.isValue, e1, Equiv.coe_fn_symm_mk, reedSolomonBadColsMatrix,
        Matrix.of_apply, decide_eq_true_eq, mul_ite, mul_one, mul_zero]
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr, Ne.symm hr, not_le]
    simp_rw [hcol]
    constructor
    · intro h
      by_cases hr : r = 0
      · exact Or.inl hr
      · exact Or.inr fun t => (h t).resolve_left hr
    · rintro (hr | h) t
      · exact Or.inl hr
      · exact Or.inr (h t)
  exact decide_eq_decide.mpr hiff

private theorem ligeroZeroProver_colCheck_prob {F : Type} [Zero F] [DecidableEq F] {n : ℕ}
    [NeZero n] (e q : ℕ) (he : e + 1 ≤ n) (r : F) :
    ((PMF.uniformOfFintype (Fin q → Fin n)).map fun Q =>
        decide (r = 0 ∨ ∀ t : Fin q, e + 1 ≤ (Q t).val)) true =
      if r = 0 then (1 : ℝ≥0∞) else (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q := by
  classical
  by_cases hr : r = 0
  · simp [hr, PMF.map_apply, ENNReal.mul_inv_cancel, NeZero.ne n]
  · simp only [hr, false_or, ↓reduceIte, PMF.map_apply, PMF.uniformOfFintype_apply,
      eq_comm (a := true), decide_eq_true_eq]
    let S : Finset (Fin n) := Finset.univ.filter fun j => e + 1 ≤ j.val
    have hcardS : S.card = n - (e + 1) := by
      let bij : Fin (n - (e + 1)) ≃ S :=
        { toFun := fun i => ⟨⟨e + 1 + i.val, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩⟩
          invFun := fun j => ⟨j.val.val - (e + 1), by
            have hj := (Finset.mem_filter.mp j.property).2; omega⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun j => Subtype.ext (Fin.ext (by
            have hj := (Finset.mem_filter.mp j.property).2; dsimp; omega)) }
      rw [← Fintype.card_coe S, Fintype.card_congr bij.symm, Fintype.card_fin]
    let piS : Finset (Fin q → Fin n) := Fintype.piFinset fun _ => S
    have hpi : piS = Finset.univ.filter fun Q : Fin q → Fin n => ∀ t, e + 1 ≤ (Q t).val := by
      ext Q; simp [piS, S]
    rw [tsum_eq_sum (s := piS) (fun Q hQ => by rw [hpi] at hQ; simp_all)]
    have hones : ∑ Q ∈ piS, (if ∀ t : Fin q, e + 1 ≤ (Q t).val then
        ((Fintype.card (Fin q → Fin n) : ℝ≥0∞))⁻¹ else 0) =
        ∑ _Q ∈ piS, ((Fintype.card (Fin q → Fin n) : ℝ≥0∞))⁻¹ :=
      Finset.sum_congr rfl fun Q hQ => by
        have hQt : ∀ t : Fin q, e + 1 ≤ (Q t).val := by
          rw [hpi] at hQ
          exact (Finset.mem_filter.mp hQ).2
        simp [hQt]
    rw [hones, Finset.sum_const, Fintype.card_piFinset_const, hcardS, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
      div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_comm]

/-- **Sharpness acceptance probability**: against `reedSolomonBadColsMatrix F n e` (`e + 1 ≤ n`),
`ligeroZeroProver` passes `q` uniform column checks with exact probability
`1 / |F| + (1 - 1 / |F|) * ((n - (e + 1)) / n) ^ q`. -/
theorem succProbability_ligeroProximityGame_zeroProver {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {l n : ℕ} [NeZero n] (G : Matrix (Fin l) (Fin n) F) (e q : ℕ)
    (he : e + 1 ≤ n) :
    Game.succProbability (ligeroProximityGame 1 G
        ⟨reedSolomonBadColsMatrix F n e, fun q' => ligeroZeroProver 1 l n q' F⟩ q) =
      (1 : ℝ≥0) / (Fintype.card F : ℝ≥0) +
        (1 - (1 : ℝ≥0) / (Fintype.card F : ℝ≥0)) *
          (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q := by
  classical
  rw [ligeroProximityGame_zeroProver_eq G e q, Game.succProbability, PMF.bind_apply]
  simp_rw [ligeroZeroProver_colCheck_prob e q he]
  have hsum : (∑' r : F, (PMF.uniformOfFintype F r) *
      if r = 0 then (1 : ℝ≥0∞) else (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q) =
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ *
          (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q := by
    rw [tsum_fintype, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    have h0 : (PMF.uniformOfFintype F (0 : F)) *
        (if (0 : F) = 0 then (1 : ℝ≥0∞) else (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q) =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    have hrest : ∑ r ∈ Finset.univ.erase (0 : F), (PMF.uniformOfFintype F r) *
        (if r = 0 then (1 : ℝ≥0∞) else (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q) =
        ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ *
          (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q := by
      have hc : ∑ r ∈ Finset.univ.erase (0 : F), (PMF.uniformOfFintype F r) *
          (if r = 0 then (1 : ℝ≥0∞) else (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q) =
          ∑ _r ∈ Finset.univ.erase (0 : F), (Fintype.card F : ℝ≥0∞)⁻¹ *
            (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q :=
        Finset.sum_congr rfl fun r hr => by
          have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
          simp [PMF.uniformOfFintype_apply, hr0]
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
        Finset.card_univ, nsmul_eq_mul, mul_assoc]
    rw [h0, hrest]
  rw [hsum]
  have hcard1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcoe : (Fintype.card F : ℝ≥0∞)⁻¹ +
      ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ *
        (((n - (e + 1) : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q =
      (((1 : ℝ≥0) / (Fintype.card F : ℝ≥0) +
        (1 - (1 : ℝ≥0) / (Fintype.card F : ℝ≥0)) *
          (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q : ℝ≥0) : ℝ≥0∞) := by
    have hrhs : (1 : ℝ≥0) - (1 : ℝ≥0) / (Fintype.card F : ℝ≥0) =
        ((Fintype.card F - 1 : ℕ) : ℝ≥0) * (Fintype.card F : ℝ≥0)⁻¹ := by
      have hinv1 : (1 : ℝ≥0) / (Fintype.card F : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (Nat.one_le_cast.mpr hcard1) zero_le
      apply NNReal.eq
      rw [NNReal.coe_sub hinv1, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hcard1,
        NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_natCast]
      have hner : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      simp only [Nat.cast_one]
    rw [hrhs]
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv hne, ENNReal.coe_pow,
      ENNReal.coe_div hn, ENNReal.coe_natCast, one_div]
  rw [hcoe, ENNReal.toNNReal_coe]

/-- **Concrete `Game.SuccWithin` sharpness refutation**: for `1 ≤ k`, `2 * e + k < n`, and
any injective `α : Fin n → F`, `ligeroProximityGame 1 (reedSolomonGenerator α k)` refutes
`Game.SuccWithin` for every error surface `ε` strictly below
`1 / |F| + (1 - 1 / |F|) * ((n - (e + 1)) / n) ^ q`. -/
theorem not_ligeroProximity_succWithin_lt {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k n e : ℕ} [NeZero n] (hk : 1 ≤ k) {α : Fin n → F} (hα : Function.Injective α)
    (hlt : 2 * e + k < n) {ε : ℕ → Unit → ℝ≥0}
    (hstrict : ∃ q, ε q () < (1 : ℝ≥0) / (Fintype.card F : ℝ≥0) +
      (1 - (1 : ℝ≥0) / (Fintype.card F : ℝ≥0)) *
        (((n - (e + 1) : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ q) :
    ¬ Game.SuccWithin (ligeroProximityGame 1 (reedSolomonGenerator α k))
      (fun _ (_ : Unit) adv => adv.matrix ∉ ligeroProximityLang 1 (reedSolomonGenerator α k) e)
      ε := by
  obtain ⟨q, hq⟩ := hstrict
  intro hsucc
  let adv : LigeroProverInstance F 1 k n :=
    ⟨reedSolomonBadColsMatrix F n e, fun q' => ligeroZeroProver 1 k n q' F⟩
  have hbound := hsucc q () adv (reedSolomonBadColsMatrix_not_mem_lang hk hα hlt)
  rw [succProbability_ligeroProximityGame_zeroProver
    (reedSolomonGenerator α k) e q (by omega)] at hbound
  exact not_lt_of_ge hbound hq

end Cslib.Crypto.Protocols
