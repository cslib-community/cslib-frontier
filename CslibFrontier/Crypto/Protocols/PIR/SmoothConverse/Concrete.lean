/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete Privacy, Smooth-Converse Bounds, and Threshold Attacks for PIR

This module lifts the PIR-to-smooth-code converse of
`CslibFrontier/Crypto/Protocols/PIR/SmoothConverse.lean` into concrete
`Game.IndistinguishableWithin` statements, bidirectional `IsSmoothDecoder` transfers, and concrete
server-distinguishing attacks when query smoothness or answer-alphabet size drops below the
converse threshold:

* **Concrete PIR server-query privacy (`pirServerQueryGame`,
  `indistinguishableWithin_pirServerQuery_of_isStatPrivate`,
  `indistinguishableWithin_pirServerQuery_of_isPrivate`, `isStatPrivate_of_indistinguishableWithin`,
  `isSmoothDecoder_of_indistinguishableWithin`):** `P.IsStatPrivate δ` (`0 ≤ δ`) yields concrete
  `(Within, fun _ _ => Real.toNNReal δ)`-indistinguishability over arbitrary `{Within}` (`0` error
  under `P.IsPrivate`). Conversely, concrete `Game.IndistinguishableWithin` against `Finset Q`
  event indicators (`finsetQueryDistinguisher`) implies `P.IsStatPrivate δ` and constructs the
  `Code.IsSmoothDecoder (smoothCode P i₀)`.
* **Concrete smooth-decoder correctness and output indistinguishability (`pirRunDistGame`,
  `smoothDecodeDistGame`, `pirIdealBitGame`, `indistinguishableWithin_pirRun_vs_smoothDecoder`,
  `indistinguishableWithin_smoothDecoder_vs_ideal_of_isCorrect`,
  `indistinguishableWithin_smoothDecoder_vs_ideal`):** under perfect privacy, `smoothDecoder P i₀ i`
  is `0`-indistinguishable from `P.run x i` (and from `PMF.pure (x i)` when `P.IsCorrect`). Under
  `δ`-statistical privacy and `ε`-recovery (`0 ≤ δ`), distinguishing `smoothDecoder` from `x i` is
  bounded by `Real.toNNReal (1 / 2 - (ε - |S| * δ / 2))`.
* **Converse threshold refutations (`not_pirServerQuery_indistinguishableWithin_of_card_lt`,
  `echoQueryPIR`, `not_echoQueryPIR_indistinguishableWithin_lt`):**
  - Whenever a single-server PIR scheme recovers with `ε` (`δ / 2 ≤ ε`, `0 ≤ δ`) over parameters
    below the GKST converse threshold `|A| - 1 < |ι| * (ε - δ / 2)^2`, `pirServerQueryGame`
    refutes `Game.IndistinguishableWithin` at `Real.toNNReal δ` over any `{Within}` admitting
    `Finset Q` event tests.
  - Explicitly, `echoQueryPIR ι` (whose query equals `i : ι`) achieves advantage `1` for
    `queryEqDistinguisher`, refuting `< 1` bounds over arbitrary `{Within}`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto Cslib.Code Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete PIR server-query privacy and bidirectional smooth-code converse -/

section ConcreteBounds

variable {ι S R Q A β : Type}

/-- Concrete server-query distinguishing game for server `s : S`, queried index `i : ι`, and
distinguisher `D : Q → ProbComp Bool`. -/
noncomputable def pirServerQueryGame (P : Scheme ι S R Q A β) (s : S) (i : ι)
    (D : Q → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (P.serverQuery s i >>= D)

/-- `δ`-statistical privacy of `P` (`0 ≤ δ`) yields concrete `Game.IndistinguishableWithin` for
`pirServerQueryGame` with error `Real.toNNReal δ` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_pirServerQuery_of_isStatPrivate (P : Scheme ι S R Q A β)
    {δ : ℝ} (hpriv : P.IsStatPrivate δ) (s : S) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirServerQueryGame P s i₀) (pirServerQueryGame P s i₁)
      Within (fun _ _ => Real.toNNReal δ) := by
  intro _ _ D _
  have hclose : CloseTo (ProbComp.eval (P.serverQuery s i₀))
      (ProbComp.eval (P.serverQuery s i₁)) ((Real.toNNReal δ : ℝ≥0) : ℝ≥0∞) :=
    hpriv s i₀ i₁
  simpa only [pirServerQueryGame, ProbComp.eval_bind] using
    Game.closeTo_iff_forall_advantage_bind_le.mp hclose (fun q => ProbComp.eval (D q))

/-- Perfect privacy of `P` yields `0`-error concrete `Game.IndistinguishableWithin` for
`pirServerQueryGame` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_pirServerQuery_of_isPrivate (P : Scheme ι S R Q A β)
    (hpriv : P.IsPrivate) (s : S) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirServerQueryGame P s i₀) (pirServerQueryGame P s i₁)
      Within (fun _ _ => 0) := by
  simpa using indistinguishableWithin_pirServerQuery_of_isStatPrivate P hpriv.isStatPrivate_zero
    s i₀ i₁ Within

/-- Deterministic indicator distinguisher testing membership in `E : Finset Q`. -/
def finsetQueryDistinguisher [DecidableEq Q] (E : Finset Q) (q : Q) : ProbComp Bool :=
  pure (decide (q ∈ E))

/-- Concrete `Game.IndistinguishableWithin` for `pirServerQueryGame` at bound `Real.toNNReal δ`
against `finsetQueryDistinguisher` implies `P.IsStatPrivate δ`. -/
theorem isStatPrivate_of_indistinguishableWithin [Finite Q] [DecidableEq Q]
    (P : Scheme ι S R Q A β) {δ : ℝ} (_hδ : 0 ≤ δ)
    {Resource : Type*} (Within : ℕ → Resource → (Q → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource)
    (hadm : ∀ E : Finset Q, Within n r (finsetQueryDistinguisher E))
    (hsec : ∀ s i₀ i₁, Game.IndistinguishableWithin (pirServerQueryGame P s i₀)
      (pirServerQueryGame P s i₁) Within (fun _ _ => Real.toNNReal δ)) :
    P.IsStatPrivate δ := by
  cases nonempty_fintype Q
  intro s i₀ i₁
  rw [ENNReal.ofReal]
  refine (Game.closeTo_iff_forall_advantage_map_le (ε := Real.toNNReal δ)).mpr fun f => ?_
  let E : Finset Q := Finset.univ.filter fun q => f q = true
  have hf : f = fun q => decide (q ∈ E) := funext fun q => by simp [E]
  rw [hf]
  have hadv : Game.advantage ((ProbComp.eval (P.serverQuery s i₀)).map fun q => decide (q ∈ E))
      ((ProbComp.eval (P.serverQuery s i₁)).map fun q => decide (q ∈ E)) ≤ Real.toNNReal δ := by
    have hraw := hsec s i₀ i₁ n r (finsetQueryDistinguisher E) (hadm E)
    simpa only [pirServerQueryGame, finsetQueryDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def] using hraw
  exact hadv

/-- From concrete `Game.IndistinguishableWithin` on `pirServerQueryGame` and `P.Recovers ε`,
`smoothDecoder P i₀` is a `(|S|, |S| + 1, ε - |S| * δ / 2)`-smooth decoder for `smoothCode P i₀`.
-/
theorem isSmoothDecoder_of_indistinguishableWithin [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (P : Scheme ι S R Q A) (i₀ : ι) {δ ε : ℝ} (hδ : 0 ≤ δ)
    {Resource : Type*} (Within : ℕ → Resource → (Q → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource)
    (hadm : ∀ E : Finset Q, Within n r (finsetQueryDistinguisher E))
    (hsec : ∀ s i₁ i₂, Game.IndistinguishableWithin (pirServerQueryGame P s i₁)
      (pirServerQueryGame P s i₂) Within (fun _ _ => Real.toNNReal δ))
    (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1)
      (ε - Fintype.card S * δ / 2) (smoothDecoder P i₀) :=
  isSmoothDecoder_smoothDecoder P i₀ hδ
    ((isStatPrivate_of_indistinguishableWithin P hδ Within n r hadm hsec).isStatPrivateAt i₀) hrec

/-- Concrete PIR execution output game (`Bool` database) tested by `D : Bool → ProbComp Bool`. -/
noncomputable def pirRunDistGame (P : Scheme ι S R Q A) (x : ι → Bool) (i : ι)
    (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (P.run x i >>= D)

/-- Concrete smooth-decoder execution game on `smoothCode P i₀ x` tested by `D`. -/
noncomputable def smoothDecodeDistGame (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ : ι) (x : ι → Bool) (i : ι)
    (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x)).bind fun b => ProbComp.eval (D b)

/-- Concrete ideal target-bit game returning `x i` to distinguisher `D : Bool → ProbComp Bool`. -/
noncomputable def pirIdealBitGame (x : ι → Bool) (i : ι)
    (D : Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (D (x i))

/-- Under perfect privacy, `smoothDecoder P i₀ i` is `0`-indistinguishable from `P.run x i`
against any distinguisher over arbitrary `{Within}`. -/
theorem indistinguishableWithin_pirRun_vs_smoothDecoder (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (hpriv : P.IsPrivate)
    (i₀ : ι) (x : ι → Bool) (i : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirRunDistGame P x i)
      (smoothDecodeDistGame P i₀ x i) Within (fun _ _ => 0) := by
  intro _ _ D _
  simp [pirRunDistGame, smoothDecodeDistGame, ProbComp.eval_bind,
    decodeLaw_smoothDecoder_of_isPrivate P hpriv i₀ x i]

/-- Under perfect correctness and perfect privacy, `smoothDecoder P i₀ i` is `0`-indistinguishable
from the ideal bit `x i` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_smoothDecoder_vs_ideal_of_isCorrect (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (hcorrect : P.IsCorrect) (hpriv : P.IsPrivate)
    (i₀ : ι) (x : ι → Bool) (i : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (smoothDecodeDistGame P i₀ x i)
      (pirIdealBitGame x i) Within (fun _ _ => 0) := by
  intro _ _ D _
  have hrun : decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) = PMF.pure (x i) := by
    rw [decodeLaw_smoothDecoder_of_isPrivate P hpriv i₀ x i,
      P.isCorrect_iff_eval_run.mp hcorrect x i]
  simp [smoothDecodeDistGame, pirIdealBitGame, hrun, PMF.pure_bind]

private theorem closeTo_pmf_pure_of_sub_le (μ : PMF Bool) (b : Bool) {ε : ℝ≥0}
    (hle : 1 - (μ b).toReal ≤ ε) :
    CloseTo μ (PMF.pure b) ε := by
  intro E
  by_cases hb : b ∈ E
  · have huniv : μ.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ]
      exact μ.tsum_coe
    have h1 : μ.toOuterMeasure E ≤ 1 :=
      (μ.toOuterMeasure.mono (Set.subset_univ E)).trans_eq huniv
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hb, ↓reduceIte]
    exact h1.trans le_self_add
  · have hsub : E ⊆ {!b} := fun y hy => by
      cases y <;> cases b <;> simp_all
    have hnot : μ.toOuterMeasure E ≤ μ (!b) :=
      (μ.toOuterMeasure.mono hsub).trans_eq (PMF.toOuterMeasure_apply_singleton μ (!b))
    have hsum : μ b + μ (!b) = 1 := by
      have hts := μ.tsum_coe
      rw [tsum_bool] at hts
      cases b
      · exact hts
      · simpa [add_comm] using hts
    have hle' : μ (!b) ≤ ε := by
      have h1 : μ b ≠ ⊤ := μ.apply_ne_top b
      have hnot_top : (μ (!b)) ≠ ⊤ := μ.apply_ne_top (!b)
      have htoReal : (μ b).toReal + (μ (!b)).toReal = 1 := by
        rw [← ENNReal.toReal_add h1 hnot_top, hsum, ENNReal.toReal_one]
      have hr : (μ (!b)).toReal ≤ (ε : ℝ) := by linarith
      exact (ENNReal.ofReal_toReal hnot_top).symm ▸
        (ENNReal.ofReal_le_ofReal hr).trans (by simp)
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hb, ↓reduceIte, zero_add]
    exact hnot.trans hle'

/-- Statistical privacy `P.IsStatPrivateAt i₀ δ` (`0 ≤ δ`) and `P.Recovers ε` bound the concrete
distinguishing advantage between `smoothDecoder P i₀ i` and `PMF.pure (x i)` by
`Real.toNNReal (1 / 2 - (ε - |S| * δ / 2))` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_smoothDecoder_vs_ideal (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε)
    (x : ι → Bool) (i : ι)
    {Resource : Type*} (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (smoothDecodeDistGame P i₀ x i) (pirIdealBitGame x i)
      Within (fun _ _ => Real.toNNReal (1 / 2 - (ε - (Fintype.card S : ℝ) * δ / 2))) := by
  intro _ _ D _
  have hge : 1 / 2 + (ε - (Fintype.card S : ℝ) * δ / 2) ≤
      (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i)).toReal :=
    toReal_decodeLaw_smoothDecoder_ge P i₀ hδ hpriv hrec x i
  have hsub : 1 - (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i)).toReal ≤
      Real.toNNReal (1 / 2 - (ε - (Fintype.card S : ℝ) * δ / 2)) := by
    have : 1 - (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i)).toReal ≤
        1 / 2 - (ε - (Fintype.card S : ℝ) * δ / 2) := by linarith
    exact this.trans (Real.le_coe_toNNReal _)
  have hclose := closeTo_pmf_pure_of_sub_le (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x))
    (x i) hsub
  simpa only [smoothDecodeDistGame, pirIdealBitGame, PMF.pure_bind] using
    Game.closeTo_iff_forall_advantage_bind_le.mp hclose (fun b => ProbComp.eval (D b))

end ConcreteBounds

/-! ### 2. Converse threshold refutations and concrete `= 1` server attacks -/

section ThresholdAttacks

/-- **Converse threshold impossibility for concrete single-server PIR**: whenever parameters drop
below the GKST converse threshold `|A| - 1 < |ι| * (ε - δ / 2)^2` (with `0 ≤ δ` and `δ / 2 ≤ ε`),
any single-server PIR scheme satisfying `P.Recovers ε` refutes `Game.IndistinguishableWithin` at
error `Real.toNNReal δ` over any `{Within}` admitting `Finset Q` indicator tests. -/
theorem not_pirServerQuery_indistinguishableWithin_of_card_lt {ι S R Q A : Type}
    [Fintype ι] [Unique S] [Finite Q] [DecidableEq Q] [Fintype A] [Nonempty A]
    (P : Scheme ι S R Q A) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : δ / 2 ≤ ε) (hrec : P.Recovers ε)
    (hbelow : (Fintype.card A : ℝ) - 1 < (Fintype.card ι : ℝ) * (ε - δ / 2) ^ 2)
    {Resource : Type*} (Within : ℕ → Resource → (Q → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource)
    (hadm : ∀ E : Finset Q, Within n r (finsetQueryDistinguisher E)) :
    ¬ ∀ s i₀ i₁, Game.IndistinguishableWithin (pirServerQueryGame P s i₀)
        (pirServerQueryGame P s i₁) Within (fun _ _ => Real.toNNReal δ) := by
  intro hsec
  cases nonempty_fintype Q
  have hpriv := isStatPrivate_of_indistinguishableWithin P hδ Within n r hadm hsec
  have hle := card_mul_sq_le_card_answer_sub_one_of_statPrivate P hδ hε hpriv hrec
  linarith

/-- Trivial single-server PIR scheme whose query sends `i : ι` in the clear and returns `x q`. -/
def echoQueryPIR (ι : Type) : Scheme ι Unit PUnit ι Bool Bool where
  query i := pure (PUnit.unit, fun _ => i)
  answer _ x q := x q
  reconstruct _ _ ans := ans ()

/-- `echoQueryPIR ι` is perfectly correct (`IsCorrect`). -/
theorem isCorrect_echoQueryPIR (ι : Type) : (echoQueryPIR ι).IsCorrect :=
  (echoQueryPIR ι).isCorrect_iff_eval_run.mpr fun x i => by
    rw [Scheme.eval_run]
    simp [echoQueryPIR, ProbComp.eval_pure, PMF.map, PMF.pure_bind]

/-- Deterministic point-equality query distinguisher testing `q = q₀`. -/
def queryEqDistinguisher {Q : Type} [DecidableEq Q] (q₀ q : Q) : ProbComp Bool :=
  pure (decide (q = q₀))

/-- When a single-server scheme echoes the index (`echoQueryPIR ι`), `queryEqDistinguisher i₀`
achieves advantage `1` between `i₀` and `i₁ ≠ i₀`, refuting any `< 1` `Game.IndistinguishableWithin`
bound over arbitrary `{Within}` admitting `queryEqDistinguisher i₀`. -/
theorem not_echoQueryPIR_indistinguishableWithin_lt {ι : Type} [DecidableEq ι]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) {Resource : Type*}
    (Within : ℕ → Resource → (ι → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (queryEqDistinguisher i₀)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (pirServerQueryGame (echoQueryPIR ι) () i₀)
        (pirServerQueryGame (echoQueryPIR ι) () i₁) Within ε := by
  intro hsec
  have h0 : pirServerQueryGame (echoQueryPIR ι) () i₀ (queryEqDistinguisher i₀) n =
      PMF.pure true := by
    rw [pirServerQueryGame, ProbComp.eval_bind, Scheme.eval_serverQuery]
    simp [echoQueryPIR, queryEqDistinguisher, ProbComp.eval_pure, PMF.map]
  have h1 : pirServerQueryGame (echoQueryPIR ι) () i₁ (queryEqDistinguisher i₀) n =
      PMF.pure false := by
    rw [pirServerQueryGame, ProbComp.eval_bind, Scheme.eval_serverQuery]
    simp [echoQueryPIR, queryEqDistinguisher, ProbComp.eval_pure, PMF.map,
      decide_eq_false hne.symm]
  have hadv : Game.advantage
      (pirServerQueryGame (echoQueryPIR ι) () i₀ (queryEqDistinguisher i₀) n)
      (pirServerQueryGame (echoQueryPIR ι) () i₁ (queryEqDistinguisher i₀) n) = 1 := by
    rw [h0, h1]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

end ThresholdAttacks

end Cslib.Crypto.Protocols.PIR
