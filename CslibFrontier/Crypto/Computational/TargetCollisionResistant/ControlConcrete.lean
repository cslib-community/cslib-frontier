/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.WordReduction
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete transfers for tree UOWHF target collision resistance

Provides explicit `WithinTargetCollisionControl` reduction lifts and self-contained
`Game.SuccWithin` domain-extension transfers for `KeyedCompressionFamily.treeHash`
(`uowhfTreeAdversary` and `uowhfTreeHash`), avoiding caller-supplied constructed-reduction
premises.

## Main results

* `Cslib.Crypto.exists_withinTargetCollisionControl_uowhfTreeAdversary`: fixed finite-control
  `(wordReductionControlProfile)` lift for `uowhfTreeAdversary`.
* `Cslib.Crypto.succWithin_targetCollisionGame_treeHash_of_compression_controlWithin`:
  self-contained `Game.SuccWithin` domain-extension transfer from `C` to `C.treeHash` inside the
  `< 2 ^ n` capacity regime.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Probability.ControlTime ProbComp Turing.MultiTapeTM
open scoped ENNReal NNReal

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
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hB => ?_⟩
  dsimp only [WithinTargetCollisionControl] at hB ⊢
  rcases hB with ⟨hB₁, hB₂⟩
  refine ⟨(hchooseRed n B.1 A.choose hB₁).congr fun m => ?_,
    (hfindRed n B.2 (fun p => A.find p.1 p.2.1 p.2.2) hB₂).congr fun p => ?_⟩
  · simp only [uowhfTreeAdversary, pmf_norm]
  · simp only [uowhfTreeAdversary, pmf_norm]

/-- **Self-contained finite-control tree-UOWHF transfer (`C.treeHash` to `C`)**:
inside the `< 2 ^ n` capacity regime of the target adversary's `WithinTargetCollisionControl`
stage profiles (`B.1.profile n ≤ maxBlocks n < 2 ^ n` and stage-2 step envelope `< 2 ^ n`),
a `Game.SuccWithin` bound on `C` lifts unconditionally to `C.treeHash` with multiplicative loss
`dyadicSize ((n + 1) * maxBlocks n)` and fixed overheads (falling back to the trivial `1`
probability bound outside the `< 2 ^ n` tree capacity). Applies directly to
`rompelHash G = (rompelCompression G).treeHash`. -/
theorem succWithin_targetCollisionGame_treeHash_of_compression_controlWithin
    (C : KeyedCompressionFamily) {maxBlocks : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxBlocks encUnary encUnary)
    {ε : ℕ → ControlProfile × ControlProfile → ℝ≥0}
    (hComp : Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame C.keyLen C.eval C.validInput A n))
      WithinTargetCollisionControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame C.treeHash.keyLen C.treeHash.eval (fun _ _ => true) A n))
        WithinTargetCollisionControl
        fun n B =>
          if 1 ≤ maxBlocks n ∧ maxBlocks n < 2 ^ n ∧ B.1.profile n ≤ maxBlocks n ∧
              stepEnvelope B.2.profile
                (2 * n + 2 * maxBlocks n + (n + 1) * C.keyLen n + 2) < 2 ^ n
            then
              (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) *
                ε n (wordReductionControlProfile k₁ s₁ c₁ d₁ B.1,
                  wordReductionControlProfile k₂ s₂ c₂ d₂ B.2)
            else 1 := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinTargetCollisionControl_uowhfTreeAdversary
      C.polyTime C.keyLen_polyTime C.blockLen_polyTime hmax
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hB => ?_⟩
  dsimp only
  split_ifs with hreg
  · have hB' := hB
    dsimp only [WithinTargetCollisionControl] at hB'
    obtain ⟨hB₁, hB₂⟩ := hB'
    obtain ⟨hB_pos, hmax_lt, hprof1, hprof2⟩ := hreg
    have hM_ge : n ≤ C.blockLen n := C.le_blockLen n
    have hm₀_bound : ∀ choice ∈ (ProbComp.eval (A.choose n)).support,
        choice.1.length ≤ maxBlocks n ∧ choice.1.length < 2 ^ n := by
      intro choice hchoice
      have hlen := hB₁.length_le n hchoice
      simp only [length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate] at hlen
      have hle : choice.1.length ≤ maxBlocks n := by omega
      exact ⟨hle, hle.trans_lt hmax_lt⟩
    have hm₁_bound : ∀ choice ∈ (ProbComp.eval (A.choose n)).support,
        ∀ K ∈ (BitString.uniformList ((n + 1) * C.keyLen n)).support,
        ∀ m₁ ∈ (ProbComp.eval (A.find n choice.2 K)).support,
        m₁.length < 2 ^ n := by
      intro choice hchoice K hK m₁ hm₁
      have hlen₁ := hB₁.length_le n hchoice
      simp only [length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate] at hlen₁
      have hst : choice.2.length ≤ maxBlocks n := by omega
      have hK_len : K.length = (n + 1) * C.keyLen n :=
        BitString.length_of_mem_support_uniformList hK
      have hlen₂ := hB₂.length_le (n, choice.2, K) hm₁
      simp only [length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate, hK_len] at hlen₂
      have hinp :
          2 * n + 1 + (2 * choice.2.length + 1 + (n + 1) * C.keyLen n) ≤
            2 * n + 2 * maxBlocks n + (n + 1) * C.keyLen n + 2 := by
        omega
      exact (hlen₂.trans (le_stepEnvelope B.2.profile hinp)).trans_lt hprof2
    have htree := succProbability_targetCollisionGame_uowhfTreeHash_le
      (h := C.eval) (keyLen := C.keyLen)
      (blockLen := C.blockLen) (maxBlocks := maxBlocks)
      A n hM_ge hB_pos (fun k x hk hx => C.length_eq n k x hk hx)
      hm₀_bound hm₁_bound
    have hcomp := hComp n _ _ (hmap n B A hB)
    exact htree.trans (mul_le_mul_of_nonneg_left hcomp zero_le)
  · exact Game.succProbability_le_one _

end Cslib.Crypto
