/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShoupComposition
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security of Shoup's XOR-masking target-collision-resistant composition

This module establishes concrete finite-control bounds and sharp structural refutations for
`shoupComposeEval` (`CslibFrontier/Crypto/Computational/ShoupComposition.lean`, `[Shoup2000]`;
`[HHRVW2020]`, Section 5.1.4, Lemma 5.7, p. 30):

* **Finite-control two-stage TCR (`TargetCollisionControlProfile`,
  `WithinTargetCollisionControl`):** bounds both `choose` and `find` stages of a
  `TargetCollisionFinder` by explicit tape, state, and polynomial-step `ControlProfile` budgets,
  embedding uniform strict PPT (`TargetCollisionFinder.IsPPT.exists_withinTargetCollisionControl`)
  and recovering asymptotic `TargetCollisionResistantOn` from any negligible-error `Game.SuccWithin`
  bound (`targetCollisionResistantOn_of_controlWithin`).
* **Concrete finite-control Lemma 5.7 transfer:** derives fixed reduction control parameters
  `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `n` and `adversary`
  (`exists_withinTargetCollisionControl_shoupComposeAdversary`,
  `succWithin_targetCollisionGame_shoupCompose_of_controlWithin`) with multiplicative concrete
  loss `dyadicSize (t n)`, together with unconditional `0`-error security when `L n = 0`
  (`succWithin_targetCollisionGame_len_zero`) and asymptotic recovery
  (`targetCollisionResistantOn_shoupCompose_of_controlWithin`).
* **Sharpness and parameter-boundary refutations (`bitFlipTargetFinder`):** constructs one uniform
  strict-PPT bit-flipping finder achieving exact collision probability `1` whenever
  1. the input domain overflows `outLen n + t n * s n < L n` (uniformly covering both zero cascade
     steps `t n = 0` and zero shrinkage `s n = 0` whenever `outLen n < L n`), or
  2. `1 ≤ t n`, `1 ≤ s n`, `outLen n < L n`, and `h n k` ignores its `s n`-bit chunk suffix.

## Main definitions

* `Cslib.Crypto.TargetCollisionControlProfile`: two-stage `ControlTime.ControlProfile` bundle for
  `TargetCollisionFinder`.
* `Cslib.Crypto.WithinTargetCollisionControl`: finite-control `Within` predicate for
  `targetCollisionGame`.
* `Cslib.Crypto.shoupComposeControlProfile`: concrete control-profile transformer for Shoup's
  reduction adversary.
* `Cslib.Crypto.bitFlipTargetFinder`: uniform strict-PPT two-stage adversary flipping bit `idx n`
  of the all-`false` `L n`-bit target.

## Main results

* `Cslib.Crypto.TargetCollisionFinder.IsPPT.exists_withinTargetCollisionControl`,
  `Cslib.Crypto.targetCollisionResistantOn_of_controlWithin`: finite-control embedding and
  asymptotic TCR recovery.
* `Cslib.Crypto.succWithin_targetCollisionGame_shoupCompose_of_controlWithin`,
  `Cslib.Crypto.targetCollisionResistantOn_shoupCompose_of_controlWithin`: concrete finite-control
  Lemma 5.7 transfer and recovery.
* `Cslib.Crypto.succWithin_targetCollisionGame_len_zero`: exact `0`-error bound on length-`0`
  inputs.
* `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_overflow_eq_one`,
  `Cslib.Crypto.not_succWithin_targetCollisionGame_shoupCompose_of_overflow`,
  `Cslib.Crypto.not_succWithin_targetCollisionGame_shoupCompose_of_zeroSteps`,
  `Cslib.Crypto.not_succWithin_targetCollisionGame_shoupCompose_of_zeroShrink`,
  `Cslib.Crypto.not_targetCollisionResistantOn_shoupCompose_of_overflow`: exact capacity,
  zero-step, and zero-shrinkage breaks.
* `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one`,
  `Cslib.Crypto.not_succWithin_targetCollisionGame_shoupCompose_of_chunkInsensitive`,
  `Cslib.Crypto.not_targetCollisionResistantOn_shoupCompose_of_chunkInsensitive`: necessity of
  non-trivial chunk dependence in the underlying compression function.

## References

* [Shoup2000]: V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*, EUROCRYPT
  2000.
* [HHRVW2020]: I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II:
  IE Functions and Universal One-Way Hash Functions*, Theory of Computing 16(8), Section 5.1.4,
  Lemma 5.7, p. 30.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite-control two-stage target collision resistance -/

/-- Two-stage finite-control resource profile bounding the `choose` and `find` machines of a
`TargetCollisionFinder`. -/
structure TargetCollisionControlProfile where
  /-- Finite-control profile for stage 1 (`choose : ℕ → ProbComp (List Bool × List Bool)`). -/
  choose : ControlTime.ControlProfile
  /-- Finite-control profile for stage 2
  (`find : ℕ → List Bool → List Bool → ProbComp (List Bool)`). -/
  find : ControlTime.ControlProfile

/-- Both stage step profiles in `B : TargetCollisionControlProfile` are polynomially bounded. -/
@[expose] def TargetCollisionControlProfile.IsPolynomial
    (B : TargetCollisionControlProfile) : Prop :=
  PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.find.profile

/-- Finite-control admissibility predicate for `TargetCollisionFinder` at security parameter `n`
under profile `B`. -/
@[expose] def WithinTargetCollisionControl (n : ℕ) (B : TargetCollisionControlProfile)
    (adversary : TargetCollisionFinder) : Prop :=
  ControlTime.WithinControlProfile encUnary (encProd encBits encBits) n B.choose
      adversary.choose ∧
    ControlTime.WithinControlProfile (encProd encUnary (encProd encBits encBits)) encBits n B.find
      fun ⟨m, savedState, key⟩ => adversary.find m savedState key

/-- Every uniform strict-PPT `TargetCollisionFinder` runs within a single polynomially bounded
`TargetCollisionControlProfile` across all security parameters `n`. -/
theorem TargetCollisionFinder.IsPPT.exists_withinTargetCollisionControl
    {adversary : TargetCollisionFinder} (ha : adversary.IsPPT) :
    ∃ B : TargetCollisionControlProfile,
      B.IsPolynomial ∧ ∀ n, WithinTargetCollisionControl n B adversary := by
  obtain ⟨Bc, hBc, hcw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn ha.choose
  obtain ⟨Bf, hBf, hfw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn ha.find
  exact ⟨⟨Bc, Bf⟩, ⟨hBc, hBf⟩, fun n => ⟨hcw n, hfw n⟩⟩

/-- Recover asymptotic `TargetCollisionResistantOn` from any finite-control
`WithinTargetCollisionControl` bound whose error surface is negligible for every polynomial
`TargetCollisionControlProfile`. -/
theorem targetCollisionResistantOn_of_controlWithin
    {keyLen : ℕ → ℕ} {h : ℕ → List Bool → List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} {ε : ℕ → TargetCollisionControlProfile → ℝ≥0}
    (hTCR : Game.SuccWithin (fun A n => ProbComp.eval (targetCollisionGame keyLen h valid A n))
      WithinTargetCollisionControl ε)
    (hneg : ∀ B : TargetCollisionControlProfile, B.IsPolynomial → Negligible fun n => ε n B) :
    TargetCollisionResistantOn keyLen h valid := by
  refine TargetCollisionResistantOn.of_negligible fun adversary ha => ?_
  obtain ⟨B, hB, hw⟩ := ha.exists_withinTargetCollisionControl
  exact negligible_of_le (hneg B hB) fun n => hTCR n B adversary (hw n)

/-! ### Concrete finite-control Shoup Lemma 5.7 transfer -/

/-- Transform a two-stage `TargetCollisionControlProfile` by fixed reduction overheads
`(k₁, s₁, c₁, d₁)` (for `choose`) and `(k₂, s₂, c₂, d₂)` (for `find`). -/
@[expose] def shoupComposeControlProfile
    (k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ) (B : TargetCollisionControlProfile) :
    TargetCollisionControlProfile where
  choose := shoupStageControlProfile k₁ s₁ c₁ d₁ B.choose
  find := shoupStageControlProfile k₂ s₂ c₂ d₂ B.find

/-- Transforming a polynomial `TargetCollisionControlProfile` by `shoupComposeControlProfile`
preserves polynomial boundedness of both stages. -/
theorem shoupComposeControlProfile_isPolynomial
    {k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ} {B : TargetCollisionControlProfile} (hB : B.IsPolynomial) :
    (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B).IsPolynomial :=
  ⟨polynomiallyBounded_shoupStageSteps hB.1, polynomiallyBounded_shoupStageSteps hB.2⟩

/-- Fixed reduction parameters `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `n` and
`adversary` embed `shoupComposeAdversary` into `WithinTargetCollisionControl` under
`shoupComposeControlProfile`. -/
theorem exists_withinTargetCollisionControl_shoupComposeAdversary
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      ∀ (n : ℕ) (B : TargetCollisionControlProfile) (adversary : TargetCollisionFinder),
        WithinTargetCollisionControl n B adversary →
        WithinTargetCollisionControl n (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
          (shoupComposeAdversary baseKeyLen outLen s t h adversary) := by
  obtain ⟨k₁, s₁, c₁, d₁, _, _, hch⟩ :=
    exists_withinControlProfile_shoupComposeChoose hout hs ht
  obtain ⟨k₂, s₂, c₂, d₂, _, _, hfd⟩ :=
    exists_withinControlProfile_shoupComposeFindWith hbase hout hs ht hh h_len
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, fun n B adversary hw =>
    ⟨hch n B.choose adversary hw.1, hfd n B.find adversary hw.2⟩⟩

/-- **Concrete finite-control `[Shoup2000]` / `[HHRVW2020]` Lemma 5.7 transfer**: any
`Game.SuccWithin` bound `(WithinTargetCollisionControl, ε)` on compression function `h` yields
fixed overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` and a concrete `Game.SuccWithin` bound on
`shoupComposeEval` with multiplicative loss `dyadicSize (t n)`. -/
theorem succWithin_targetCollisionGame_shoupCompose_of_controlWithin
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    {ε : ℕ → TargetCollisionControlProfile → ℝ≥0}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hs_pos : ∀ n, 1 ≤ s n) (hb_le : ∀ n, outLen n ≤ L n)
    (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (hTCR : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
      WithinTargetCollisionControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
            (shoupComposeEval baseKeyLen outLen s t h)
            (fun m x => x.length == L m) A n))
        WithinTargetCollisionControl
        (fun n B => (dyadicSize (t n) : ℝ≥0) *
          ε n (shoupComposeControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hwrap⟩ :=
    exists_withinTargetCollisionControl_shoupComposeAdversary hbase hout hs ht hh h_len
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, fun n B adversary hw => ?_⟩
  exact (succProbability_targetCollisionGame_shoupCompose_le adversary n
      (hs_pos n) (hb_le n) (hL_le n) (h_len n)).trans
    (mul_le_mul_of_nonneg_left
      (hTCR n _ (shoupComposeAdversary baseKeyLen outLen s t h adversary) (hwrap n B adversary hw))
      zero_le)

/-- Recover asymptotic `TargetCollisionResistantOn` for `shoupComposeEval` from a negligible-error
finite-control `WithinTargetCollisionControl` assumption on `h`. -/
theorem targetCollisionResistantOn_shoupCompose_of_controlWithin
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    {ε : ℕ → TargetCollisionControlProfile → ℝ≥0}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hs_pos : ∀ n, 1 ≤ s n) (hb_le : ∀ n, outLen n ≤ L n)
    (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hTCR : Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame baseKeyLen h (fun m w => w.length == outLen m + s m) A n))
      WithinTargetCollisionControl ε)
    (hneg : ∀ B : TargetCollisionControlProfile, B.IsPolynomial → Negligible fun n => ε n B) :
    TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) :=
  targetCollisionResistantOn_shoupCompose hbase hout hs ht hh hs_pos hb_le hL_le h_len
    (targetCollisionResistantOn_of_controlWithin hTCR hneg)

/-- Unconditional `0`-error target collision resistance for any keyed hash family restricted to
length-`0` inputs (where only `[]` is valid), covering `shoupComposeEval` at `L n = 0`. -/
theorem succWithin_targetCollisionGame_len_zero
    {Resource : Type*} (Within : ℕ → Resource → TargetCollisionFinder → Prop)
    (keyLen : ℕ → ℕ) (H : ℕ → List Bool → List Bool → List Bool) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame keyLen H (fun _ x => x.length == 0) A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  refine (Game.succProbability_eq_zero_iff.mpr ?_).le
  simp only [targetCollisionGame, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList]
  have hno : ∀ k m₀ m₁, isCollision (H n) (fun _ x => x.length == 0) n k m₀ m₁ = false := by
    intro k m₀ m₁
    refine Bool.eq_false_iff.mpr fun hcol => ?_
    obtain ⟨hm₀, hm₁, hne, _⟩ := isCollision_eq_true_iff.mp hcol
    simp only [beq_iff_eq, List.length_eq_zero_iff] at hm₀ hm₁
    exact hne (hm₀.trans hm₁.symm)
  simp only [hno, PMF.bind_const]

/-! ### Sharpness and parameter-boundary refutations (`bitFlipTargetFinder`) -/

/-- Explicit two-stage strict-PPT adversary committing to `List.replicate (L n) false` in stage 1
and flipping bit `idx n` in stage 2. -/
@[expose] def bitFlipTargetFinder (idx L : ℕ → ℕ) : TargetCollisionFinder where
  choose n := pure (List.replicate (L n) false, [])
  find n _ _ :=
    pure (List.replicate (idx n) false ++ true :: List.replicate (L n - idx n - 1) false)

/-- `bitFlipTargetFinder idx L` is uniformly strict PPT whenever `idx` and `L` are computable in
polynomial time on unary `n`. -/
theorem isPPT_bitFlipTargetFinder {idx L : ℕ → ℕ}
    (hidx : ComputableInPolyTime idx encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    (bitFlipTargetFinder idx L).IsPPT where
  choose := by realize_ppt [bitFlipTargetFinder]
  find := by realize_ppt [bitFlipTargetFinder]

/-- Exact probability-`1` break of `targetCollisionGame` on length-`L` inputs via
`bitFlipTargetFinder idx L` whenever `idx n < L n` and `H n K` collides on the bit-`idx n` flip
for every `keyLen n`-bit key `K`. -/
theorem succProbability_targetCollisionGame_bitFlip_eq_one
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {idx L : ℕ → ℕ} {n : ℕ}
    (hidx : idx n < L n)
    (heq : ∀ K, K.length = keyLen n →
      H n K (List.replicate (L n) false) =
        H n K (List.replicate (idx n) false ++ true :: List.replicate (L n - idx n - 1) false)) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame keyLen H (fun m x => x.length == L m)
          (bitFlipTargetFinder idx L) n)) = 1 := by
  let x₀ := List.replicate (L n) false
  let x₁ := List.replicate (idx n) false ++ true :: List.replicate (L n - idx n - 1) false
  have hlen₀ : x₀.length = L n := List.length_replicate
  have hlen₁ : x₁.length = L n := by
    simp only [x₁, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hne : x₀ ≠ x₁ := by
    intro h
    have hget := congrArg (fun l => l[idx n]?) h
    simp only [x₀, x₁, List.getElem?_replicate, hidx, ↓reduceIte,
      List.getElem?_append_right (Nat.le_of_eq List.length_replicate),
      List.length_replicate, Nat.sub_self, List.getElem?_cons_zero] at hget
    cases hget
  simp only [targetCollisionGame, bitFlipTargetFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun K hK =>
    Game.succProbability_eq_one_iff.mpr (congrArg PMF.pure (isCollision_eq_true_iff.mpr ?_))
  have hKlen : K.length = keyLen n := BitString.length_of_mem_support_uniformList hK
  exact ⟨beq_iff_eq.mpr hlen₀, beq_iff_eq.mpr hlen₁, hne, heq K hKlen⟩

private theorem listRow_eq_of_getElem?_eq {w i : ℕ} {l₀ l₁ : List Bool}
    (hget : ∀ j < w, l₀[i * w + j]? = l₁[i * w + j]?) :
    BitString.listRow w i l₀ = BitString.listRow w i l₁ := by
  have hbit (l : List Bool) (j : ℕ) (hj : j < w) :
      (BitString.listRow w i l)[j]'(by simp [hj]) = l[i * w + j]?.getD false := by
    simp only [BitString.listRow, List.getElem_take]
    by_cases hlt : j < (l.drop (i * w)).length
    · rw [List.getElem_append_left hlt, List.getElem_drop,
        List.getElem?_eq_getElem (by simp only [List.length_drop] at hlt; omega)]
      rfl
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_replicate]
      have hnone : l[i * w + j]? = none :=
        List.getElem?_eq_none (by simp only [List.length_drop] at hlt; omega)
      simp [hnone]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hj' : j < w := by simpa using hj
  rw [hbit l₀ j hj', hbit l₁ j hj']
  exact congrArg (·.getD false) (hget j hj')

private theorem not_tcr_of_frequently_eq_one
    {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {adversary : TargetCollisionFinder} (hPPT : adversary.IsPPT)
    (hfreq : ∃ᶠ n in Filter.atTop,
      Game.succProbability (ProbComp.eval (targetCollisionGame keyLen H valid adversary n)) = 1) :
    ¬ TargetCollisionResistantOn keyLen H valid := by
  intro hTCR
  have hev : ∀ᶠ n in Filter.atTop,
      Game.succProbability (ProbComp.eval (targetCollisionGame keyLen H valid adversary n)) ≤
        (1 / 2 : ℝ≥0) := by
    have ht0 : Filter.Tendsto (fun n => Game.succProbability
        (ProbComp.eval (targetCollisionGame keyLen H valid adversary n)))
        Filter.atTop (nhds 0) := by
      simpa using hTCR.negligible adversary hPPT 0
    exact ht0.eventually_le_const (by norm_num : (0 : ℝ≥0) < 1 / 2)
  obtain ⟨n, h1, hle⟩ := (hfreq.and_eventually hev).exists
  rw [h1] at hle
  have hle' : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hle
  norm_num at hle'

/-- `shoupComposeEval` reads only the first `outLen n + t n * s n` bits of its input `x`. -/
theorem shoupComposeEval_eq_of_take_eq
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {K x₀ x₁ : List Bool}
    (htake : x₀.take (outLen n + t n * s n) = x₁.take (outLen n + t n * s n)) :
    shoupComposeEval baseKeyLen outLen s t h n K x₀ =
      shoupComposeEval baseKeyLen outLen s t h n K x₁ := by
  let key := BitString.listRow (baseKeyLen n) 0 K
  let masks := K.drop (baseKeyLen n)
  have hget_lt : ∀ j < outLen n + t n * s n, x₀[j]? = x₁[j]? := fun j hj => by
    have h1 := List.getElem?_take_of_lt (l := x₀) (i := j) hj
    have h2 := List.getElem?_take_of_lt (l := x₁) (i := j) hj
    exact h1.symm.trans ((congrArg (fun l => l[j]?) htake).trans h2)
  suffices hst : ∀ k ≤ t n,
      shoupState (outLen n) (s n) (h n key) masks x₀ k =
        shoupState (outLen n) (s n) (h n key) masks x₁ k from
    hst (t n) le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact listRow_eq_of_getElem?_eq fun j hj => by
      simpa only [Nat.zero_mul, Nat.zero_add] using hget_lt j (by omega)
  | succ k ih =>
    intro hk_le
    have hchunk : shoupChunk (outLen n) (s n) (k + 1) x₀ =
        shoupChunk (outLen n) (s n) (k + 1) x₁ :=
      listRow_eq_of_getElem?_eq fun j hj => by
        have hmul : (k + 1) * s n ≤ t n * s n := Nat.mul_le_mul_right _ hk_le
        rw [Nat.succ_mul] at hmul
        simp only [Nat.add_sub_cancel, List.getElem?_drop]
        exact hget_lt _ (by omega)
    dsimp only [shoupState, shoupStepInput]
    rw [ih (Nat.le_of_succ_le hk_le), hchunk]

/-- **Exact probability-`1` overflow attack on `shoupComposeEval`**: whenever
`outLen n + t n * s n < L n`, `bitFlipTargetFinder (fun m => outLen m + t m * s m) L` succeeds
with probability `1`. -/
theorem succProbability_targetCollisionGame_shoupCompose_overflow_eq_one
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (hover : outLen n + t n * s n < L n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun m x => x.length == L m)
          (bitFlipTargetFinder (fun m => outLen m + t m * s m) L) n)) = 1 := by
  refine succProbability_targetCollisionGame_bitFlip_eq_one hover fun K _ => ?_
  refine shoupComposeEval_eq_of_take_eq ?_
  have hmin : min (outLen n + t n * s n) (L n) = outLen n + t n * s n := Nat.min_eq_left hover.le
  rw [List.take_replicate, hmin,
    List.take_append_of_le_length (Nat.le_of_eq List.length_replicate.symm),
    List.take_replicate, min_self]

/-- Refute any concrete `Game.SuccWithin` claim on `shoupComposeEval` with `ε n r < 1` at any
`(n, r)` where `outLen n + t n * s n < L n` and `Within` admits
`bitFlipTargetFinder (fun m => outLen m + t m * s m) L`. -/
theorem not_succWithin_targetCollisionGame_shoupCompose_of_overflow
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hadmit : Within n r (bitFlipTargetFinder (fun m => outLen m + t m * s m) L))
    (hover : outLen n + t n * s n < L n) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun k x => x.length == L k) A m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit
    (hlt.trans_eq (succProbability_targetCollisionGame_shoupCompose_overflow_eq_one hover).symm)

/-- Specialization of `not_succWithin_targetCollisionGame_shoupCompose_of_overflow` to `t n = 0`
and `outLen n < L n` (showing that zero cascade steps cannot extend the input domain). -/
theorem not_succWithin_targetCollisionGame_shoupCompose_of_zeroSteps
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hadmit : Within n r (bitFlipTargetFinder (fun m => outLen m + t m * s m) L))
    (ht0 : t n = 0) (hout_lt : outLen n < L n) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun k x => x.length == L k) A m))
      Within ε :=
  not_succWithin_targetCollisionGame_shoupCompose_of_overflow hadmit (by simp [ht0, hout_lt]) hlt

/-- Specialization of `not_succWithin_targetCollisionGame_shoupCompose_of_overflow` to `s n = 0`
and `outLen n < L n` (showing that non-shrinking `s n = 0` steps cannot extend the domain). -/
theorem not_succWithin_targetCollisionGame_shoupCompose_of_zeroShrink
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hadmit : Within n r (bitFlipTargetFinder (fun m => outLen m + t m * s m) L))
    (hs0 : s n = 0) (hout_lt : outLen n < L n) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun k x => x.length == L k) A m))
      Within ε :=
  not_succWithin_targetCollisionGame_shoupCompose_of_overflow hadmit (by simp [hs0, hout_lt]) hlt

/-- Asymptotic overflow refutation: if `outLen, s, t, L` are polynomial time and
`outLen n + t n * s n < L n` holds frequently, `shoupComposeEval` is not
`TargetCollisionResistantOn`. -/
theorem not_targetCollisionResistantOn_shoupCompose_of_overflow
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hfreq : ∃ᶠ n in Filter.atTop, outLen n + t n * s n < L n) :
    ¬ TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) := by
  have hidx : ComputableInPolyTime (fun m => outLen m + t m * s m) encUnary encUnary := by
    fun_prop
  exact not_tcr_of_frequently_eq_one (isPPT_bitFlipTargetFinder hidx hL)
    (hfreq.mono fun _ hn => succProbability_targetCollisionGame_shoupCompose_overflow_eq_one hn)

/-- If `1 ≤ t n`, `1 ≤ s n`, `outLen n < L n`, and `h n k` ignores its `s n`-bit chunk suffix
on `(outLen n + s n)`-bit inputs, then flipping bit `outLen n` leaves `shoupComposeEval`
unchanged. -/
theorem shoupComposeEval_eq_of_chunkInsensitive
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {K : List Bool}
    (ht_pos : 1 ≤ t n) (hs_pos : 1 ≤ s n) (hout_lt : outLen n < L n)
    (hins : ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
      w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
      h n k w₁ = h n k w₂) :
    shoupComposeEval baseKeyLen outLen s t h n K (List.replicate (L n) false) =
      shoupComposeEval baseKeyLen outLen s t h n K
        (List.replicate (outLen n) false ++ true :: List.replicate (L n - outLen n - 1) false) := by
  let x₀ := List.replicate (L n) false
  let x₁ := List.replicate (outLen n) false ++ true :: List.replicate (L n - outLen n - 1) false
  let key := BitString.listRow (baseKeyLen n) 0 K
  let masks := K.drop (baseKeyLen n)
  have hst0 : shoupState (outLen n) (s n) (h n key) masks x₀ 0 =
      shoupState (outLen n) (s n) (h n key) masks x₁ 0 :=
    listRow_eq_of_getElem?_eq fun j hj => by
      simp only [Nat.zero_mul, Nat.zero_add, x₀, x₁]
      rw [List.getElem?_append_left (by simp [hj])]
      simp only [List.getElem?_replicate, hj, show j < L n by omega, ↓reduceIte]
  have hst1 : shoupState (outLen n) (s n) (h n key) masks x₀ 1 =
      shoupState (outLen n) (s n) (h n key) masks x₁ 1 := by
    change (h n key) (shoupStepInput (outLen n) (s n) masks x₀ 1
        (shoupState (outLen n) (s n) (h n key) masks x₀ 0)) =
      (h n key) (shoupStepInput (outLen n) (s n) masks x₁ 1
        (shoupState (outLen n) (s n) (h n key) masks x₁ 0))
    refine hins key _ _ (BitString.length_listRow _ _ _)
      (length_shoupStepInput _ _ _ _ _ _) (length_shoupStepInput _ _ _ _ _ _) ?_
    dsimp only [shoupStepInput]
    rw [hst0, List.take_append_of_le_length (Nat.le_of_eq (BitString.length_listXor _ _).symm),
      List.take_append_of_le_length (Nat.le_of_eq (BitString.length_listXor _ _).symm)]
  have hchunk_ge2 : ∀ i, 2 ≤ i →
      shoupChunk (outLen n) (s n) i x₀ = shoupChunk (outLen n) (s n) i x₁ := fun i hi =>
    listRow_eq_of_getElem?_eq fun j hj => by
      have hm1 : 1 ≤ (i - 1) * s n + j := by
        have := Nat.mul_pos (Nat.sub_pos_of_lt hi) hs_pos
        omega
      simp only [List.getElem?_drop, x₀, x₁]
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, Nat.add_sub_cancel_left]
      have hsub : (i - 1) * s n + j = ((i - 1) * s n + j - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ, List.getElem?_replicate, List.getElem?_replicate]
      split_ifs with h₁ h₂ <;> first | rfl | omega
  suffices hge1 : ∀ k, 1 ≤ k →
      shoupState (outLen n) (s n) (h n key) masks x₀ k =
        shoupState (outLen n) (s n) (h n key) masks x₁ k from
    hge1 (t n) ht_pos
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hst1
  | succ k hk ih =>
    dsimp only [shoupState, shoupStepInput]
    rw [ih, hchunk_ge2 (k + 1) (by omega)]

/-- **Exact probability-`1` chunk-insensitivity attack on `shoupComposeEval`**: when `1 ≤ t n`,
`1 ≤ s n`, `outLen n < L n`, and `h n k` ignores its `s n`-bit chunk suffix,
`bitFlipTargetFinder outLen L` succeeds with probability `1`. -/
theorem succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ}
    (ht_pos : 1 ≤ t n) (hs_pos : 1 ≤ s n) (hout_lt : outLen n < L n)
    (hins : ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
      w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
      h n k w₁ = h n k w₂) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun m x => x.length == L m)
          (bitFlipTargetFinder outLen L) n)) = 1 :=
  succProbability_targetCollisionGame_bitFlip_eq_one hout_lt fun _ _ =>
    shoupComposeEval_eq_of_chunkInsensitive ht_pos hs_pos hout_lt hins

/-- Refute any concrete `Game.SuccWithin` claim on `shoupComposeEval` with `ε n r < 1` at any
`(n, r)` where `1 ≤ t n`, `1 ≤ s n`, `outLen n < L n`, `h n k` ignores its chunk suffix, and
`Within` admits `bitFlipTargetFinder outLen L`. -/
theorem not_succWithin_targetCollisionGame_shoupCompose_of_chunkInsensitive
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0} {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hadmit : Within n r (bitFlipTargetFinder outLen L))
    (ht_pos : 1 ≤ t n) (hs_pos : 1 ≤ s n) (hout_lt : outLen n < L n)
    (hins : ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
      w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
      h n k w₁ = h n k w₂)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun k x => x.length == L k) A m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit
    (hlt.trans_eq
      (succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one
        ht_pos hs_pos hout_lt hins).symm)

/-- Asymptotic chunk-insensitivity refutation: if `outLen, L` are polynomial time and `h n k`
frequently ignores its `s n`-bit chunk suffix with `1 ≤ t n`, `1 ≤ s n`, `outLen n < L n`, then
`shoupComposeEval` is not `TargetCollisionResistantOn`. -/
theorem not_targetCollisionResistantOn_shoupCompose_of_chunkInsensitive
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hfreq : ∃ᶠ n in Filter.atTop,
      1 ≤ t n ∧ 1 ≤ s n ∧ outLen n < L n ∧
        ∀ k w₁ w₂, k.length = baseKeyLen n → w₁.length = outLen n + s n →
          w₂.length = outLen n + s n → w₁.take (outLen n) = w₂.take (outLen n) →
          h n k w₁ = h n k w₂) :
    ¬ TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) :=
  not_tcr_of_frequently_eq_one (isPPT_bitFlipTargetFinder hout hL)
    (hfreq.mono fun _ ⟨ht_pos, hs_pos, hout_lt, hins⟩ =>
      succProbability_targetCollisionGame_shoupCompose_chunkInsensitive_eq_one
        ht_pos hs_pos hout_lt hins)

end Cslib.Crypto
