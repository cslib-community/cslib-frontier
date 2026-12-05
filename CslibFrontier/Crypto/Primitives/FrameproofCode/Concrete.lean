/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.FrameproofCode
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event

/-!
# Concrete collusion-framing security and sharpness for frameproof codes

This module packages the combinatorial collusion-resistance criteria of
`CslibFrontier/Crypto/Primitives/FrameproofCode.lean` into concrete resource-indexed security
statements (`Cslib.Crypto.Game.SuccWithin`) and explicit probability-`1` framing counterexamples.

## Main definitions

* `Cslib.Crypto.Primitives.FrameproofCode.framingGame`: coalitional framing game in which an
  adversary outputs `(C, w)` and wins when `C ⊆ Γ n`, `C.card ≤ c n`, `w ∈ Γ n`, `w ∉ C`, and
  `InFeasibleSet C w`.
* `Cslib.Crypto.Primitives.FrameproofCode.framingForager`: deterministic adversary returning a
  fixed `(C, w)`.
* `Cslib.Crypto.Primitives.FrameproofCode.twoWayMergeCode`: minimal 3-codeword binary code of
  length `2` (`{00, 11, 01}`), which is `1`-frameproof yet broken by `2`-colluder merging.

## Main results

* `Cslib.Crypto.Primitives.FrameproofCode.succWithin_framingGame_of_isFrameproof`:
  `c n`-frameproofness gives `0`-error concrete `Game.SuccWithin` against arbitrary `{Within}`.
* `Cslib.Crypto.Primitives.FrameproofCode.succWithin_framingGame_of_isIPP`,
  `Cslib.Crypto.Primitives.FrameproofCode.succWithin_framingGame_of_isTraceable`,
  `Cslib.Crypto.Primitives.FrameproofCode.succWithin_framingGame_of_hammingDist`,
  `Cslib.Crypto.Primitives.FrameproofCode.succWithin_framingGame_reedSolomon`: concrete transfers
  from `IsIPP`, `IsTraceable`, Hamming-distance, and Reed–Solomon criteria.
* `Cslib.Crypto.Primitives.FrameproofCode.succProbability_framingGame_forager_eq_one`,
  `Cslib.Crypto.Primitives.FrameproofCode.not_succWithin_framingGame_of_forager`,
  `Cslib.Crypto.Primitives.FrameproofCode.not_succWithin_framingGame_twoWayMerge`: exact
  probability-`1` framing attacks and arbitrary-`{Within}` `Game.SuccWithin` refutations when
  frameproofness fails or coalitions exceed threshold `c`.
-/

public section

namespace Cslib.Crypto.Primitives.FrameproofCode

open Cslib.Crypto Probability
open scoped NNReal

section FramingGame

variable {ι α : Type*}

/-- Coalitional framing game for code family `Γ` and coalition-size bound `c`: adversary `A`
chooses a coalition `C` and pirate word `w`, winning when `C ⊆ Γ n`, `C.card ≤ c n`, `w ∈ Γ n`,
`w ∉ C`, and `InFeasibleSet C w`. -/
@[expose] noncomputable def framingGame (c : ℕ → ℕ) (Γ : ℕ → Finset (ι → α))
    (A : ℕ → ProbComp (Finset (ι → α) × (ι → α))) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (ProbComp.eval (A n)).map fun cw =>
    decide (cw.1 ⊆ Γ n ∧ cw.1.card ≤ c n ∧ cw.2 ∈ Γ n ∧ cw.2 ∉ cw.1 ∧
      InFeasibleSet cw.1 cw.2)

/-- Deterministic framing adversary outputting `(C, w)`. -/
@[expose] def framingForager (C : Finset (ι → α)) (w : ι → α) :
    ℕ → ProbComp (Finset (ι → α) × (ι → α)) :=
  fun _ => pure (C, w)

@[simp]
theorem eval_framingGame_forager (c : ℕ → ℕ) (Γ : ℕ → Finset (ι → α))
    (C : Finset (ι → α)) (w : ι → α) (n : ℕ) :
    framingGame c Γ (framingForager C w) n =
      @PMF.pure Bool
        (@decide (C ⊆ Γ n ∧ C.card ≤ c n ∧ w ∈ Γ n ∧ w ∉ C ∧ InFeasibleSet C w)
          (Classical.propDecidable _)) := by
  simp only [framingGame, framingForager, ProbComp.eval_pure, PMF.map, Function.comp_def,
    PMF.pure_bind]

/-- Exact probability-`1` framing attack when `(C, w)` is a valid framing witness for `Γ n` of
size at most `c n`. -/
theorem succProbability_framingGame_forager_eq_one {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)}
    {C : Finset (ι → α)} {w : ι → α} {n : ℕ}
    (hCsub : C ⊆ Γ n) (hCcard : C.card ≤ c n) (hwΓ : w ∈ Γ n) (hwC : w ∉ C)
    (hwFeas : InFeasibleSet C w) :
    Game.succProbability (framingGame c Γ (framingForager C w) n) = 1 := by
  rw [Game.succProbability, eval_framingGame_forager]
  have hdec : @decide (C ⊆ Γ n ∧ C.card ≤ c n ∧ w ∈ Γ n ∧ w ∉ C ∧ InFeasibleSet C w)
      (Classical.propDecidable _) = true :=
    @decide_eq_true (C ⊆ Γ n ∧ C.card ≤ c n ∧ w ∈ Γ n ∧ w ∉ C ∧ InFeasibleSet C w)
      (Classical.propDecidable _) ⟨hCsub, hCcard, hwΓ, hwC, hwFeas⟩
  rw [hdec, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- When `Γ n` is `c n`-frameproof at every parameter `n`, every adversary has success probability
`0` in `framingGame c Γ`. -/
theorem succWithin_framingGame_of_isFrameproof {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (ι → α) × (ι → α))) → Prop}
    {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)}
    (hfp : ∀ n, IsFrameproof (c n) (Γ n)) :
    Game.SuccWithin (framingGame c Γ) Within (fun _ _ => 0) := by
  classical
  intro n _ A _
  rw [nonpos_iff_eq_zero, Game.succProbability, ENNReal.toNNReal_eq_zero_iff]
  left
  rw [framingGame, PMF.map_apply, tsum_eq_zero_iff]
  intro cw
  by_cases hwin : cw.1 ⊆ Γ n ∧ cw.1.card ≤ c n ∧ cw.2 ∈ Γ n ∧ cw.2 ∉ cw.1 ∧
      InFeasibleSet cw.1 cw.2
  · exact absurd (hfp n cw.1 hwin.1 hwin.2.1 cw.2 hwin.2.2.1 hwin.2.2.2.2) hwin.2.2.2.1
  · have hdec : @decide (cw.1 ⊆ Γ n ∧ cw.1.card ≤ c n ∧ cw.2 ∈ Γ n ∧ cw.2 ∉ cw.1 ∧
        InFeasibleSet cw.1 cw.2) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) hwin
    simp only [hdec, Bool.true_eq_false, ↓reduceIte]

/-- `c`-IPP gives `0`-error concrete `Game.SuccWithin` in `framingGame`. -/
theorem succWithin_framingGame_of_isIPP {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (ι → α) × (ι → α))) → Prop}
    {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)} (hipp : ∀ n, IsIPP (c n) (Γ n)) :
    Game.SuccWithin (framingGame c Γ) Within (fun _ _ => 0) :=
  succWithin_framingGame_of_isFrameproof fun n => (hipp n).isFrameproof

/-- Over a nonempty finite coordinate set, `c`-traceability gives `0`-error concrete
`Game.SuccWithin` in `framingGame`. -/
theorem succWithin_framingGame_of_isTraceable [Fintype ι] [Nonempty ι] [DecidableEq α]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (ι → α) × (ι → α))) → Prop}
    {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)} (hta : ∀ n, IsTraceable (c n) (Γ n)) :
    Game.SuccWithin (framingGame c Γ) Within (fun _ _ => 0) :=
  succWithin_framingGame_of_isIPP fun n => (hta n).isIPP

/-- Concrete Hamming-distance criterion `c n * (|ι| - d n) < |ι|` yields `0`-error
`Game.SuccWithin` in `framingGame`. -/
theorem succWithin_framingGame_of_hammingDist [Fintype ι] [DecidableEq α] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (ι → α) × (ι → α))) → Prop}
    {c d : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)}
    (hdist : ∀ n, ∀ u ∈ Γ n, ∀ v ∈ Γ n, u ≠ v → d n ≤ hammingDist u v)
    (hbound : ∀ n, c n * (Fintype.card ι - d n) < Fintype.card ι) :
    Game.SuccWithin (framingGame c Γ) Within (fun _ _ => 0) :=
  succWithin_framingGame_of_isFrameproof fun n =>
    isFrameproof_of_hammingDist (hdist n) (hbound n)

/-- Concrete Reed–Solomon criterion `c n * (k n - 1) < |ι|` yields `0`-error `Game.SuccWithin`
in `framingGame` for arbitrary finite Reed–Solomon subcode families. -/
theorem succWithin_framingGame_reedSolomon {F : Type*} [Field F] [Fintype ι]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (ι → F) × (ι → F))) → Prop}
    {pts : ι → F} (hpts : Function.Injective pts) {c k : ℕ → ℕ} {Γ : ℕ → Finset (ι → F)}
    (hΓ : ∀ n, ∀ u ∈ Γ n, u ∈ Cslib.Code.reedSolomon pts (k n))
    (hbound : ∀ n, c n * (k n - 1) < Fintype.card ι) :
    Game.SuccWithin (framingGame c Γ) Within (fun _ _ => 0) :=
  succWithin_framingGame_of_isFrameproof fun n =>
    isFrameproof_reedSolomon hpts (hΓ n) (hbound n)

/-- Concrete refutation over arbitrary `{Within}` from any valid framing witness `(C, w)` admitted
within budget at `(n, r)` whenever `ε n r < 1`. -/
theorem not_succWithin_framingGame_of_forager {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (ι → α) × (ι → α))) → Prop}
    {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)} {ε : ℕ → Resource → ℝ≥0}
    {C : Finset (ι → α)} {w : ι → α} {n : ℕ} {r : Resource}
    (hCsub : C ⊆ Γ n) (hCcard : C.card ≤ c n) (hwΓ : w ∈ Γ n) (hwC : w ∉ C)
    (hwFeas : InFeasibleSet C w) (hw : Within n r (framingForager C w)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (framingGame c Γ) Within ε := by
  intro hsucc
  have hle := hsucc n r (framingForager C w) hw
  rw [succProbability_framingGame_forager_eq_one hCsub hCcard hwΓ hwC hwFeas] at hle
  exact not_lt_of_ge hle hlt

/-- If `Γ n` fails `c n`-frameproofness, there exists an explicit `framingForager` achieving
success probability `1`. -/
theorem exists_framingForager_of_not_isFrameproof {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)} {n : ℕ}
    (hnfp : ¬ IsFrameproof (c n) (Γ n)) :
    ∃ C w, Game.succProbability (framingGame c Γ (framingForager C w) n) = 1 := by
  unfold IsFrameproof at hnfp
  push Not at hnfp
  obtain ⟨C, hCsub, hCcard, w, hwΓ, hwFeas, hwC⟩ := hnfp
  exact ⟨C, w, succProbability_framingGame_forager_eq_one hCsub hCcard hwΓ hwC hwFeas⟩

end FramingGame

section SharpnessExample

/-- Left-or-right binary merge code `{00, 11, 01}` in `Fin 2 → Bool`: `1`-frameproof, yet
`01` lies in the feasible set of coalition `{00, 11}`. -/
@[expose] def twoWayMergeCode : Finset (Fin 2 → Bool) :=
  {![false, false], ![true, true], ![false, true]}

/-- Coalition `{00, 11}` attacking `twoWayMergeCode`. -/
@[expose] def twoWayMergeCoalition : Finset (Fin 2 → Bool) :=
  {![false, false], ![true, true]}

/-- Pirate codeword `01` produced by `twoWayMergeCoalition`. -/
@[expose] def twoWayMergePirate : Fin 2 → Bool :=
  ![false, true]

theorem twoWayMergeCode_isFrameproof_one : IsFrameproof 1 twoWayMergeCode := by
  intro C _ hCcard w _ hw
  by_cases hzero : C = ∅
  · subst hzero
    exact absurd (inFeasibleSet_empty_iff.mp hw) (not_isEmpty_of_nonempty (Fin 2))
  · obtain ⟨u, huC⟩ := Finset.ne_empty_iff_nonempty.mp hzero
    have hsing : C = {u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨huC, fun v hv => Finset.card_le_one.mp hCcard v hv u huC⟩
    subst hsing
    rw [inFeasibleSet_singleton_iff.mp hw]
    exact Finset.mem_singleton_self _

/-- For coalition bound `c n = 1`, `twoWayMergeCode` has `0`-error concrete `Game.SuccWithin`. -/
theorem succWithin_twoWayMergeCode_one {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (Fin 2 → Bool) × (Fin 2 → Bool))) → Prop} :
    Game.SuccWithin (framingGame (fun _ => 1) (fun _ => twoWayMergeCode)) Within (fun _ _ => 0) :=
  succWithin_framingGame_of_isFrameproof fun _ => twoWayMergeCode_isFrameproof_one

private theorem twoWayMerge_valid :
    twoWayMergeCoalition ⊆ twoWayMergeCode ∧ twoWayMergeCoalition.card ≤ 2 ∧
      twoWayMergePirate ∈ twoWayMergeCode ∧ twoWayMergePirate ∉ twoWayMergeCoalition ∧
      InFeasibleSet twoWayMergeCoalition twoWayMergePirate := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [twoWayMergeCoalition, twoWayMergeCode, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · simp only [twoWayMergeCoalition]
    exact Finset.card_le_two
  · simp only [twoWayMergeCode, twoWayMergePirate, Finset.mem_insert, Finset.mem_singleton,
      or_true]
  · intro hmem
    simp only [twoWayMergeCoalition, twoWayMergePirate, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Bool.false_ne_true (congrFun h 1).symm
    · exact Bool.false_ne_true (congrFun h 0)
  · intro j
    fin_cases j
    · exact ⟨![false, false], by simp [twoWayMergeCoalition], rfl⟩
    · exact ⟨![true, true], by simp [twoWayMergeCoalition], rfl⟩

/-- When coalition size `2 ≤ c n`, `framingForager twoWayMergeCoalition twoWayMergePirate` achieves
framing probability `1`, refuting `Game.SuccWithin` over arbitrary `{Within}` whenever `ε n r < 1`.
-/
theorem not_succWithin_framingGame_twoWayMerge {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (Finset (Fin 2 → Bool) × (Fin 2 → Bool))) → Prop}
    {c : ℕ → ℕ} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} (hc : 2 ≤ c n)
    (hw : Within n r (framingForager twoWayMergeCoalition twoWayMergePirate)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (framingGame c (fun _ => twoWayMergeCode)) Within ε :=
  not_succWithin_framingGame_of_forager twoWayMerge_valid.1
    (twoWayMerge_valid.2.1.trans hc) twoWayMerge_valid.2.2.1 twoWayMerge_valid.2.2.2.1
    twoWayMerge_valid.2.2.2.2 hw hlt

end SharpnessExample

end Cslib.Crypto.Primitives.FrameproofCode
