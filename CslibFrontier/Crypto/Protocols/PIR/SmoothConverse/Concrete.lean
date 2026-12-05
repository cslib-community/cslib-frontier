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
import CslibFrontier.Probability.PMF.Event

/-!
# Concrete Privacy, Smooth-Converse Bounds, and Threshold Attacks for PIR

This module lifts the PIR-to-smooth-code converse of
`CslibFrontier/Crypto/Protocols/PIR/SmoothConverse.lean` into concrete
`Game.IndistinguishableWithin` statements, bidirectional `IsSmoothDecoder` transfers, and concrete
server-query threshold refutations:

* **Concrete PIR server-query privacy (`serverPrivacyGame`,
  `indistinguishableWithin_serverPrivacyGame_of_isStatPrivate`,
  `indistinguishableWithin_serverPrivacyGame_of_isPrivate`,
  `isStatPrivate_of_indistinguishableWithin`, `isSmoothDecoder_of_indistinguishableWithin`):**
  `P.IsStatPrivate δ` (`0 ≤ δ`) yields concrete `(Within, fun _ _ => Real.toNNReal δ)`-
  indistinguishability for parameter-dependent query distinguishers `adv : ℕ → Q → ProbComp Bool`
  over arbitrary `{Within}` (`0` error under `P.IsPrivate`). Conversely, concrete
  `Game.IndistinguishableWithin` against `Finset Q` event indicators (`finsetQueryDistinguisher`)
  implies `P.IsStatPrivate δ` and constructs the `Code.IsSmoothDecoder (smoothCode P i₀)`.
* **Concrete smooth-decoder correctness and output indistinguishability (`pirRunDistGame`,
  `smoothDecodeDistGame`, `pirIdealBitGame`, `indistinguishableWithin_pirRun_vs_smoothDecoder`,
  `indistinguishableWithin_smoothDecoder_vs_ideal_of_isCorrect`,
  `indistinguishableWithin_smoothDecoder_vs_ideal`):** under perfect privacy, `smoothDecoder P i₀ i`
  is `0`-indistinguishable from `P.run x i` (and from `PMF.pure (x i)` when `P.IsCorrect`). Under
  `δ`-statistical privacy and `ε`-recovery (`0 ≤ δ`), distinguishing `smoothDecoder` from `x i` is
  bounded by `Real.toNNReal (1 / 2 - (ε - |S| * δ / 2))`.
* **Single-server converse threshold refutation
  (`not_serverPrivacyGame_indistinguishableWithin_of_card_lt`):** GKST Lemma 7.1 concerns
  two-server PIR and smooth-code conversion; combining the library's single-server specialization
  of that conversion with its separate single-query code lower bound gives the alphabet threshold
  `|A| - 1 < |ι| * (ε - δ / 2)^2`, below which `serverPrivacyGame` refutes
  `Game.IndistinguishableWithin` at `Real.toNNReal δ` over any `{Within}` admitting `Finset Q`
  indicator tests.
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto Cslib.Code Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete PIR server-query privacy and bidirectional smooth-code converse -/

section ConcreteBounds

variable {ι S R Q A β : Type}

/-- Concrete parameter-dependent server-query distinguishing game for server `s : S`, queried
index `i : ι`, and distinguisher `adv : ℕ → Q → ProbComp Bool`. -/
@[expose] noncomputable def serverPrivacyGame (P : Scheme ι S R Q A β) (s : S) (i : ι)
    (adv : ℕ → Q → ProbComp Bool) (n : ℕ) : Game :=
  (ProbComp.eval (P.serverQuery s i)).bind fun q => ProbComp.eval (adv n q)

/-- `δ`-statistical privacy of `P` (`0 ≤ δ`) yields concrete `Game.IndistinguishableWithin` for
`serverPrivacyGame` with error `Real.toNNReal δ` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_isStatPrivate (P : Scheme ι S R Q A β)
    {δ : ℝ} (hpriv : P.IsStatPrivate δ) (s : S) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i₀) (serverPrivacyGame P s i₁)
      Within (fun _ _ => Real.toNNReal δ) := by
  intro n _ adv _
  have hclose : CloseTo (ProbComp.eval (P.serverQuery s i₀))
      (ProbComp.eval (P.serverQuery s i₁)) ((Real.toNNReal δ : ℝ≥0) : ℝ≥0∞) :=
    hpriv s i₀ i₁
  simpa only [serverPrivacyGame] using
    Game.closeTo_iff_forall_advantage_bind_le.mp hclose (fun q => ProbComp.eval (adv n q))

/-- Perfect privacy of `P` yields `0`-error concrete `Game.IndistinguishableWithin` for
`serverPrivacyGame` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_serverPrivacyGame_of_isPrivate (P : Scheme ι S R Q A β)
    (hpriv : P.IsPrivate) (s : S) (i₀ i₁ : ι)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (serverPrivacyGame P s i₀) (serverPrivacyGame P s i₁)
      Within (fun _ _ => 0) := by
  simpa using indistinguishableWithin_serverPrivacyGame_of_isStatPrivate P
    hpriv.isStatPrivate_zero s i₀ i₁ Within

/-- Deterministic indicator distinguisher testing membership in `E : Finset Q`. -/
@[expose] def finsetQueryDistinguisher [DecidableEq Q] (E : Finset Q) (_n : ℕ) (q : Q) :
    ProbComp Bool :=
  pure (decide (q ∈ E))

/-- Concrete `Game.IndistinguishableWithin` for `serverPrivacyGame` at bound `Real.toNNReal δ`
against `finsetQueryDistinguisher` implies `P.IsStatPrivate δ`. -/
theorem isStatPrivate_of_indistinguishableWithin [Finite Q] [DecidableEq Q]
    (P : Scheme ι S R Q A β) {δ : ℝ}
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource)
    (hadm : ∀ E : Finset Q, Within n r (finsetQueryDistinguisher E))
    (hsec : ∀ s i₀ i₁, Game.IndistinguishableWithin (serverPrivacyGame P s i₀)
      (serverPrivacyGame P s i₁) Within (fun _ _ => Real.toNNReal δ)) :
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
    simpa only [serverPrivacyGame, finsetQueryDistinguisher, ProbComp.eval_pure, PMF.map,
      Function.comp_def] using hraw
  exact hadv

/-- From concrete `Game.IndistinguishableWithin` on `serverPrivacyGame` and `P.Recovers ε`,
`smoothDecoder P i₀` is a `(|S|, |S| + 1, ε - |S| * δ / 2)`-smooth decoder for `smoothCode P i₀`.
-/
theorem isSmoothDecoder_of_indistinguishableWithin [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (P : Scheme ι S R Q A) (i₀ : ι) {δ ε : ℝ} (hδ : 0 ≤ δ)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource)
    (hadm : ∀ E : Finset Q, Within n r (finsetQueryDistinguisher E))
    (hsec : ∀ s i₁ i₂, Game.IndistinguishableWithin (serverPrivacyGame P s i₁)
      (serverPrivacyGame P s i₂) Within (fun _ _ => Real.toNNReal δ))
    (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1)
      (ε - Fintype.card S * δ / 2) (smoothDecoder P i₀) :=
  isSmoothDecoder_smoothDecoder P i₀ hδ
    ((isStatPrivate_of_indistinguishableWithin P Within n r hadm hsec).isStatPrivateAt i₀) hrec

/-- Concrete PIR execution output game (`Bool` database) tested by
`adv : ℕ → Bool → ProbComp Bool`. -/
@[expose] noncomputable def pirRunDistGame (P : Scheme ι S R Q A) (x : ι → Bool) (i : ι)
    (adv : ℕ → Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (P.run x i >>= adv n)

/-- Concrete smooth-decoder execution game on `smoothCode P i₀ x` tested by
`adv : ℕ → Bool → ProbComp Bool`. -/
@[expose] noncomputable def smoothDecodeDistGame (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ : ι) (x : ι → Bool) (i : ι)
    (adv : ℕ → Bool → ProbComp Bool) (n : ℕ) : Game :=
  (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x)).bind fun b => ProbComp.eval (adv n b)

/-- Concrete ideal target-bit game returning `x i` to distinguisher
`adv : ℕ → Bool → ProbComp Bool`. -/
@[expose] noncomputable def pirIdealBitGame (x : ι → Bool) (i : ι)
    (adv : ℕ → Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (adv n (x i))

/-- Under perfect privacy, `smoothDecoder P i₀ i` is `0`-indistinguishable from `P.run x i`
against any distinguisher over arbitrary `{Within}`. -/
theorem indistinguishableWithin_pirRun_vs_smoothDecoder (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (hpriv : P.IsPrivate)
    (i₀ : ι) (x : ι → Bool) (i : ι)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (pirRunDistGame P x i)
      (smoothDecodeDistGame P i₀ x i) Within (fun _ _ => 0) := by
  intro n _ adv _
  simp [pirRunDistGame, smoothDecodeDistGame, ProbComp.eval_bind,
    decodeLaw_smoothDecoder_of_isPrivate P hpriv i₀ x i]

/-- Under perfect correctness and perfect privacy, `smoothDecoder P i₀ i` is `0`-indistinguishable
from the ideal bit `x i` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_smoothDecoder_vs_ideal_of_isCorrect (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (hcorrect : P.IsCorrect) (hpriv : P.IsPrivate)
    (i₀ : ι) (x : ι → Bool) (i : ι)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (smoothDecodeDistGame P i₀ x i)
      (pirIdealBitGame x i) Within (fun _ _ => 0) := by
  intro n _ adv _
  have hrun : decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) = PMF.pure (x i) := by
    rw [decodeLaw_smoothDecoder_of_isPrivate P hpriv i₀ x i,
      P.isCorrect_iff_eval_run.mp hcorrect x i]
  simp [smoothDecodeDistGame, pirIdealBitGame, hrun, PMF.pure_bind]

/-- Statistical privacy `P.IsStatPrivateAt i₀ δ` (`0 ≤ δ`) and `P.Recovers ε` bound the concrete
distinguishing advantage between `smoothDecoder P i₀ i` and `PMF.pure (x i)` by
`Real.toNNReal (1 / 2 - (ε - |S| * δ / 2))` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_smoothDecoder_vs_ideal (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε)
    (x : ι → Bool) (i : ι)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (smoothDecodeDistGame P i₀ x i) (pirIdealBitGame x i)
      Within (fun _ _ => Real.toNNReal (1 / 2 - (ε - (Fintype.card S : ℝ) * δ / 2))) := by
  intro n _ adv _
  have hge : 1 / 2 + (ε - (Fintype.card S : ℝ) * δ / 2) ≤
      (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i)).toReal :=
    toReal_decodeLaw_smoothDecoder_ge P i₀ hδ hpriv hrec x i
  have hclose : CloseTo (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x))
      (PMF.pure (x i))
      ((Real.toNNReal (1 / 2 - (ε - (Fintype.card S : ℝ) * δ / 2)) : ℝ≥0) : ℝ≥0∞) := by
    rw [closeTo_pure_iff, ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
    refine (ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.le_coe_toNNReal _))).trans_eq
      ENNReal.ofReal_coe_nnreal
    have hsum := PMF.toOuterMeasure_toReal_add_compl
      (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x)) {x i}
    rw [PMF.toOuterMeasure_apply_singleton] at hsum
    linarith
  simpa only [smoothDecodeDistGame, pirIdealBitGame, PMF.pure_bind] using
    Game.closeTo_iff_forall_advantage_bind_le.mp hclose (fun b => ProbComp.eval (adv n b))

end ConcreteBounds

/-! ### 2. Single-server converse threshold refutation -/

section ThresholdAttacks

/-- **Converse threshold impossibility for concrete single-server PIR**: combining the library's
single-server specialization of GKST Lemma 7.1 (which itself treats two-server PIR and smooth-code
conversion) with its separate single-query lower bound gives the threshold
`|A| - 1 < |ι| * (ε - δ / 2)^2` (with `0 ≤ δ` and `δ / 2 ≤ ε`), below which any single-server PIR
scheme satisfying `P.Recovers ε` refutes `Game.IndistinguishableWithin` on `serverPrivacyGame` at
error `Real.toNNReal δ` over any `{Within}` admitting `Finset Q` indicator tests. -/
theorem not_serverPrivacyGame_indistinguishableWithin_of_card_lt {ι S R Q A : Type}
    [Fintype ι] [Unique S] [Finite Q] [DecidableEq Q] [Fintype A] [Nonempty A]
    (P : Scheme ι S R Q A) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : δ / 2 ≤ ε) (hrec : P.Recovers ε)
    (hbelow : (Fintype.card A : ℝ) - 1 < (Fintype.card ι : ℝ) * (ε - δ / 2) ^ 2)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop)
    (n : ℕ) (r : Resource)
    (hadm : ∀ E : Finset Q, Within n r (finsetQueryDistinguisher E)) :
    ¬ ∀ s i₀ i₁, Game.IndistinguishableWithin (serverPrivacyGame P s i₀)
        (serverPrivacyGame P s i₁) Within (fun _ _ => Real.toNNReal δ) := by
  intro hsec
  cases nonempty_fintype Q
  have hpriv := isStatPrivate_of_indistinguishableWithin P Within n r hadm hsec
  have hle := card_mul_sq_le_card_answer_sub_one_of_statPrivate P hδ hε hpriv hrec
  linarith

end ThresholdAttacks

end Cslib.Crypto.Protocols.PIR
