/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Concrete Security Games and Attacks for Packed Shamir Secret Sharing

This module wraps the exact-`PMF` privacy and ramp-gap results from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed` in resource-indexed
`Game.IndistinguishableWithin` bounds over arbitrary `{Within}` predicates, paired with two sharp
exact `= 1` attacks beyond the privacy threshold:

1. **Concrete `t`-threshold privacy (`0` advantage):**
   - `packedPrivacy_indistinguishableWithin` proves `0`-error indistinguishability of `T n`'s packed
     shares across arbitrary `{Within}` whenever `(T n).card ≤ (params n).privacyThreshold`.
2. **Sharp `(d + 1)`-share SIMD reconstruction break (`= 1` advantage):**
   - `packedReconstructDistinguisher` recovers the entire secret vector whenever
     `(params n₀).degree + 1 ≤ (U n₀).card`, breaking `Game.IndistinguishableWithin` below `1` for
     any `s₀ n₀ ≠ s₁ n₀` (`not_packedPrivacy_degree_indistinguishableWithin_lt`).
3. **Sharp `(t + 1)`-share / ramp-gap linear-functional break (`= 1` advantage):**
   - Even below `degree + 1`, whenever `(params n₀).paddingDim < (U n₀).card` (which equals
     `privacyThreshold < (U n₀).card` when `t + ℓ = d + 1`), `rampGapSecretEval` is uniquely
     determined by `U n₀`'s shares via `eval_secretPoint_eq_sum_eval_basis_mixed`, giving an exact
     `= 1` distinguishing attack `packedRampGapDistinguisher` whenever `s₀ n₀` and `s₁ n₀` separate
     `rampGapSecretEval` (and in particular whenever they differ at a single coordinate `j₀`:
     `not_packedPrivacy_rampGap_indistinguishableWithin_lt`,
     `not_packedPrivacy_rampGap_singleCoord_lt`).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section PackedGames

variable {F SecretIdx Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)]
variable [∀ n, Fintype (SecretIdx n)] [∀ n, Fintype (Party n)]

/-- Distinguisher over the packed shares observed by coalition `T n`. -/
abbrev PackedViewAdversary (F Party : ℕ → Type*) (T : ∀ n, Finset (Party n)) :=
  ∀ n, (T n → F n) → ProbComp Bool

/-- Concrete packed Shamir view game for secret vector `s n : SecretIdx n → F n` on `T n`. -/
noncomputable def packedShareViewGame (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (T : ∀ n, Finset (Party n)) (s : ∀ n, SecretIdx n → F n)
    (D : PackedViewAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (PackedRandomness (params n))).bind fun r =>
    ProbComp.eval (D n fun i => packShare (params n) r (s n) i)

/-- **Concrete `t`-threshold packed privacy:** any coalition `T n` of size at most
`(params n).privacyThreshold` has `0` distinguishing advantage between `s₀` and `s₁` over arbitrary
`{Within}`. -/
theorem packedPrivacy_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (T : ∀ n, Finset (Party n))
    (hT : ∀ n, (T n).card ≤ (params n).privacyThreshold)
    (s₀ s₁ : ∀ n, SecretIdx n → F n)
    (Within : ℕ → Resource → PackedViewAdversary F Party T → Prop) :
    Game.IndistinguishableWithin (packedShareViewGame params T s₀)
      (packedShareViewGame params T s₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : packedShareViewGame params T s₀ D n = packedShareViewGame params T s₁ D n := by
    classical
    have hrewrite : ∀ s : ∀ n, SecretIdx n → F n,
        packedShareViewGame params T s D n =
          ((PMF.uniformOfFintype (PackedRandomness (params n))).map
            (fun r (i : T n) => packShare (params n) r (s n) i)).bind
            (fun v => ProbComp.eval (D n v)) := fun s =>
      (PMF.bind_map (PMF.uniformOfFintype (PackedRandomness (params n)))
        (fun r (i : T n) => packShare (params n) r (s n) i)
        (fun v => ProbComp.eval (D n v))).symm
    rw [hrewrite s₀, hrewrite s₁,
      uniformOfFintype_map_restrict_packShare (params n) (T n) (hT n) (s₀ n),
      uniformOfFintype_map_restrict_packShare (params n) (T n) (hT n) (s₁ n)]
  rw [hdist, Game.advantage_self]

/-- Deterministic `(d + 1)`-share distinguisher applying `packReconstruct` to `U n`'s shares. -/
noncomputable def packedReconstructDistinguisher [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (U : ∀ n, Finset (Party n)) (s₀ : ∀ n, SecretIdx n → F n) :
    PackedViewAdversary F Party U :=
  fun n v => pure (decide (packReconstruct (params n) (U n) v = s₀ n))

private theorem packedShareViewGame_reconstruct_eq_pure [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (U : ∀ n, Finset (Party n)) (s₀ s : ∀ n, SecretIdx n → F n)
    {n : ℕ} (hU : (params n).degree + 1 ≤ (U n).card) :
    packedShareViewGame params U s (packedReconstructDistinguisher params U s₀) n =
      PMF.pure (decide (s n = s₀ n)) := by
  simp only [packedShareViewGame, packedReconstructDistinguisher, ProbComp.eval_pure]
  have hfun :
      (fun r : PackedRandomness (params n) =>
        PMF.pure (decide (packReconstruct (params n) (U n)
          (fun i => packShare (params n) r (s n) i) = s₀ n))) =
        fun _ => PMF.pure (decide (s n = s₀ n)) := by
    funext r
    rw [packReconstruct_packShare_eq (params n) r (s n) hU]
  rw [hfun, PMF.bind_const]

/-- **Sharp `(d + 1)`-share full-vector break (`= 1` advantage):** whenever
`(params n₀).degree + 1 ≤ (U n₀).card` and `s₀ n₀ ≠ s₁ n₀`, `packedReconstructDistinguisher`
achieves advantage `1`. -/
theorem not_packedPrivacy_degree_indistinguishableWithin_lt {Resource : Type*}
    [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (U : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, SecretIdx n → F n)
    (Within : ℕ → Resource → PackedViewAdversary F Party U → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (packedReconstructDistinguisher params U s₀))
    (hU : (params n₀).degree + 1 ≤ (U n₀).card) (hne : s₀ n₀ ≠ s₁ n₀)
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (packedShareViewGame params U s₀)
      (packedShareViewGame params U s₁) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  rw [packedShareViewGame_reconstruct_eq_pure params U s₀ s₀ hU,
    packedShareViewGame_reconstruct_eq_pure params U s₀ s₁ hU,
    decide_eq_true rfl, decide_eq_false hne.symm] at hle
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one] at hle
  norm_num at hle
  exact hε.not_ge hle

/-- Secret-side linear functional determined by `U`'s shares at `secretPoint j₀` when
`params.paddingDim < U.card` (`t < U.card` for tight `t + ℓ = d + 1`). -/
noncomputable def rampGapSecretEval {F SecretIdx Party : Type*} [Field F]
    [Fintype SecretIdx] [Fintype Party] [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (j₀ : SecretIdx) (U : Finset Party)
    (s : SecretIdx → F) : F :=
  s j₀ -
    ∑ j ∈ Finset.univ.erase j₀,
      (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
        (Sum.inl j)).eval (params.secretPoint j₀) * s j

/-- Share-side linear combination of `U`'s shares equaling `rampGapSecretEval params j₀ U s`. -/
noncomputable def rampGapShareEval {F SecretIdx Party : Type*} [Field F]
    [Fintype SecretIdx] [Fintype Party] [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (j₀ : SecretIdx) (U : Finset Party)
    (v : U → F) : F :=
  ∑ i : U,
    (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
      (Sum.inr i.val)).eval (params.secretPoint j₀) * v i

private theorem rampGapShareEval_packShare {F SecretIdx Party : Type*} [Field F]
    [Fintype SecretIdx] [Fintype Party] [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (j₀ : SecretIdx) (U : Finset Party)
    (hU : params.paddingDim < U.card) (r : PackedRandomness params) (s : SecretIdx → F) :
    rampGapShareEval params j₀ U (fun i => packShare params r s i) =
      rampGapSecretEval params j₀ U s := by
  have hcard : params.degree + 1 ≤ (Finset.univ.erase j₀).card + U.card := by
    have herase : (Finset.univ.erase j₀).card + 1 = Fintype.card SecretIdx := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j₀, Finset.mem_univ j₀⟩)
    dsimp [PackedParams.paddingDim] at hU
    have hle : Fintype.card SecretIdx ≤ params.degree + 1 :=
      le_trans (Nat.le_add_left _ _) params.privacyThreshold_add_card_le
    omega
  have hmix := eval_secretPoint_eq_sum_eval_basis_mixed params j₀ U hcard r s
  have hsum :
      rampGapShareEval params j₀ U (fun i => packShare params r s i) =
        ∑ i ∈ U,
          (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
            (Sum.inr i)).eval (params.secretPoint j₀) * packShare params r s i := by
    exact Finset.sum_coe_sort U
      (fun i => (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
        (Sum.inr i)).eval (params.secretPoint j₀) * packShare params r s i)
  rw [hsum]
  exact eq_sub_of_add_eq' hmix.symm

/-- Deterministic `(t + 1)`-share / ramp-gap distinguisher evaluating `rampGapShareEval`. -/
noncomputable def packedRampGapDistinguisher
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ : ∀ n, SecretIdx n → F n) :
    PackedViewAdversary F Party U :=
  fun n v =>
    pure
      (decide (rampGapShareEval (params n) (j₀ n) (U n) v =
        rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n)))

private theorem packedShareViewGame_rampGap_eq_pure
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ s : ∀ n, SecretIdx n → F n)
    {n : ℕ} (hU : (params n).paddingDim < (U n).card) :
    packedShareViewGame params U s (packedRampGapDistinguisher params j₀ U s₀) n =
      PMF.pure
        (decide (rampGapSecretEval (params n) (j₀ n) (U n) (s n) =
          rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n))) := by
  simp only [packedShareViewGame, packedRampGapDistinguisher, ProbComp.eval_pure]
  have hfun :
      (fun r : PackedRandomness (params n) =>
        PMF.pure (decide (rampGapShareEval (params n) (j₀ n) (U n)
            (fun i => packShare (params n) r (s n) i) =
          rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n)))) =
        fun _ =>
          PMF.pure (decide (rampGapSecretEval (params n) (j₀ n) (U n) (s n) =
            rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n))) := by
    funext r
    rw [rampGapShareEval_packShare (params n) (j₀ n) (U n) hU r (s n)]
  rw [hfun, PMF.bind_const]

/-- **Sharp `(t + 1)`-share / ramp-gap break (`= 1` advantage):** whenever
`(params n₀).paddingDim < (U n₀).card` (in particular `(params n₀).privacyThreshold < (U n₀).card`
when `t + ℓ = d + 1`) and `rampGapSecretEval` separates `s₀ n₀` and `s₁ n₀`,
`packedRampGapDistinguisher` achieves advantage `1` without needing `degree + 1` shares. -/
theorem not_packedPrivacy_rampGap_indistinguishableWithin_lt {Resource : Type*}
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, SecretIdx n → F n)
    (Within : ℕ → Resource → PackedViewAdversary F Party U → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (packedRampGapDistinguisher params j₀ U s₀))
    (hU : (params n₀).paddingDim < (U n₀).card)
    (hne : rampGapSecretEval (params n₀) (j₀ n₀) (U n₀) (s₀ n₀) ≠
      rampGapSecretEval (params n₀) (j₀ n₀) (U n₀) (s₁ n₀))
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (packedShareViewGame params U s₀)
      (packedShareViewGame params U s₁) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  rw [packedShareViewGame_rampGap_eq_pure params j₀ U s₀ s₀ hU,
    packedShareViewGame_rampGap_eq_pure params j₀ U s₀ s₁ hU,
    decide_eq_true rfl, decide_eq_false hne.symm] at hle
  simp only [Game.advantage, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one] at hle
  norm_num at hle
  exact hε.not_ge hle

/-- Single-coordinate specialization of `not_packedPrivacy_rampGap_indistinguishableWithin_lt`:
for tight parameters (`t + ℓ = d + 1`) and `(params n₀).privacyThreshold < (U n₀).card`, any two
secret vectors differing only at `j₀ n₀` are separated with advantage `1`. -/
theorem not_packedPrivacy_rampGap_singleCoord_lt {Resource : Type*}
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, SecretIdx n → F n)
    (Within : ℕ → Resource → PackedViewAdversary F Party U → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (packedRampGapDistinguisher params j₀ U s₀))
    (htight : (params n₀).privacyThreshold + Fintype.card (SecretIdx n₀) =
      (params n₀).degree + 1)
    (hU : (params n₀).privacyThreshold < (U n₀).card)
    (hdiff : s₀ n₀ (j₀ n₀) ≠ s₁ n₀ (j₀ n₀))
    (hagree : ∀ j, j ≠ j₀ n₀ → s₀ n₀ j = s₁ n₀ j)
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (packedShareViewGame params U s₀)
      (packedShareViewGame params U s₁) Within ε := by
  have hpad : (params n₀).paddingDim < (U n₀).card := by
    dsimp [PackedParams.paddingDim]
    omega
  have hne : rampGapSecretEval (params n₀) (j₀ n₀) (U n₀) (s₀ n₀) ≠
      rampGapSecretEval (params n₀) (j₀ n₀) (U n₀) (s₁ n₀) := by
    have hsum :
        ∑ j ∈ Finset.univ.erase (j₀ n₀),
          (_root_.Lagrange.basis ((Finset.univ.erase (j₀ n₀)).disjSum (U n₀))
            (params n₀).allPoint (Sum.inl j)).eval ((params n₀).secretPoint (j₀ n₀)) * s₀ n₀ j =
        ∑ j ∈ Finset.univ.erase (j₀ n₀),
          (_root_.Lagrange.basis ((Finset.univ.erase (j₀ n₀)).disjSum (U n₀))
            (params n₀).allPoint (Sum.inl j)).eval ((params n₀).secretPoint (j₀ n₀)) * s₁ n₀ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hagree j (Finset.ne_of_mem_erase hj)]
    simp only [rampGapSecretEval, hsum]
    intro heq
    exact hdiff (sub_left_inj.mp heq)
  exact not_packedPrivacy_rampGap_indistinguishableWithin_lt params j₀ U s₀ s₁ Within ε n₀ res
    hw hpad hne hε

end PackedGames

end Cslib.Crypto.Protocols.SecretSharing.Shamir
