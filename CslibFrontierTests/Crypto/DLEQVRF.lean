/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.DLEQVRF
public import Mathlib.Tactic.NormNum

/-!
# Tests for DLEQ-Based Verifiable Random Function (ECVRF-Style) Core

Executable `decide` checks, two-fork soundness and public-key output uniqueness witnesses,
exact `PMF` special HVZK simulation and prime-order output uniformity checks, and negative boundary
witnesses for `Cslib.Crypto.Protocols.DLEQVRF`:

1. **Completeness and tamper rejection (`ZMod 7` and `ZMod 11`):**
   computable `prove` satisfies `verify_eq_true_iff` by `decide` for concrete parameters and by
   `verify_prove` universally, while a tampered pre-output `γ' ≠ gamma q sk H x` is rejected.
2. **Two-fork soundness and output uniqueness (`ZMod 7`):**
   two concrete distinct-challenge forks are each accepted for exactly one pre-output, by
   exhaustion with `decide`; `gamma_eq_of_fork` and `gamma_unique_of_forks` give the same
   conclusions.
3. **Special HVZK and exact `PMF` uniformity (`ZMod 7`):**
   `simProof` matches `proveDist` identically (`simProof_eq_proveDist`) with exact `(7 : ℝ≥0∞)⁻¹`
   transcript mass, and `gamma` is exact `PMF.uniformOfFintype (ZMod 7)` (`map_gamma_uniform`) with
   `(7 : ℝ≥0∞)⁻¹` point mass.
4. **Negative boundaries:**
   * `g = 0` allows a fake `γ' = 2 ≠ 6 = gamma 7 5 hMap7 0` to pass a valid 2-fork;
   * `H x = 0` collapses `gamma` to `0` across distinct secret keys;
   * single-transcript `simProof` produces accepting proofs even for a false `γ' = 2 ≠ 6` when no
     second distinct-challenge fork exists.
-/

namespace CslibFrontierTests.Crypto.Protocols.DLEQVRF

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.DLEQVRF
open Cslib.Probability
open scoped ENNReal

public section

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Sample input hash map `Fin 2 → ZMod 7` with `0 ↦ 4` (`≠ 0`) and `1 ↦ 0` (degenerate slot). -/
@[expose] def hMap7 : Fin 2 → ZMod 7
  | 0 => 4
  | 1 => 0

/-- Sample input hash map `Fin 2 → ZMod 11` with `0 ↦ 5` (`≠ 0`) and `1 ↦ 0`. -/
@[expose] def hMap11 : Fin 2 → ZMod 11
  | 0 => 5
  | 1 => 0

/-- Public key `5 • 3 = 1` over `ZMod 7` for the generator `3` and the secret key `5`. -/
@[expose] def pk7 : ZMod 7 := (5 : ZMod 7) • (3 : ZMod 7)

/-- Public key `7 • 2 = 3` over `ZMod 11` for the generator `2` and the secret key `7`. -/
@[expose] def pk11 : ZMod 11 := (7 : ZMod 11) • (2 : ZMod 11)

/-- Sample output hash map over `ZMod 7`. -/
@[expose] def outHash7 (y : ZMod 7) : ZMod 7 :=
  y * y + 1

/-- Sample output hash map over `ZMod 11`. -/
@[expose] def outHash11 (y : ZMod 11) : ZMod 11 :=
  y * y + 3

/-- Completeness (`verify_prove` and concrete `decide`) and tampered-`γ` rejection over `ZMod 7`
and `ZMod 11`. -/
theorem zmod7_and_zmod11_completeness_decide :
    verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 (gamma 7 5 hMap7 0)
        (prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4 2) 2 = true ∧
      (∀ r c : ZMod 7,
        verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 (gamma 7 5 hMap7 0)
          (prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 r c) c = true) ∧
      eval 7 outHash7 5 hMap7 0 = (2 : ZMod 7) ∧
      verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 2
        (prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4 2) 2 = false ∧
      verify (Equiv.refl (ZMod 11)).toEmbedding 2 pk11 hMap11 0 (gamma 11 7 hMap11 0)
        (prove (Equiv.refl (ZMod 11)).toEmbedding 2 7 hMap11 0 6 4) 4 = true ∧
      verify (Equiv.refl (ZMod 11)).toEmbedding 2 pk11 hMap11 0 3
        (prove (Equiv.refl (ZMod 11)).toEmbedding 2 7 hMap11 0 6 4) 4 = false := by
  refine ⟨by simp only [prove, verify_eq_true_iff]; decide,
    fun r c => verify_prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 r c,
    by decide,
    Bool.eq_false_iff.mpr (by simp only [prove]; decide),
    by simp only [prove, verify_eq_true_iff]; decide,
    Bool.eq_false_iff.mpr (by simp only [prove]; decide)⟩

/-- Two-fork soundness over `ZMod 7` with `g = 3 ≠ 0`, by exhaustion: each of the forks
`((5, 2), 2)`/`((5, 2), 3)` at challenges `1`/`4` and `((6, 1), 2)`/`((6, 1), 3)` at challenges
`0`/`3` is accepted for exactly one pre-output, `gamma 7 5 hMap7 0 = 6`. The library theorems
`gamma_eq_of_fork` and `gamma_unique_of_forks` give the same conclusions for these forks. -/
theorem zmod7_fork_soundness_and_uniqueness :
    gamma 7 5 hMap7 0 = (6 : ZMod 7) ∧
      (∀ γ : ZMod 7,
        (verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ ((5, 2), 2) 1 = true ∧
          verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ ((5, 2), 3) 4 = true) ↔
            γ = 6) ∧
      (∀ γ : ZMod 7,
        (verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ ((6, 1), 2) 0 = true ∧
          verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ ((6, 1), 3) 3 = true) ↔
            γ = 6) ∧
      (∀ γ : ZMod 7,
        verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ ((5, 2), 2) 1 = true →
          verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ ((5, 2), 3) 4 = true →
            γ = gamma 7 5 hMap7 0) ∧
      ∀ γ₁ γ₂ : ZMod 7,
        verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ₁ ((5, 2), 2) 1 = true →
          verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ₁ ((5, 2), 3) 4 = true →
            verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ₂ ((6, 1), 2) 0 = true →
              verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 γ₂ ((6, 1), 3) 3 = true →
                γ₁ = γ₂ := by
  have hg : (3 : ZMod 7) ≠ 0 := by decide
  refine ⟨by decide, by simp only [verify_eq_true_iff]; decide,
    by simp only [verify_eq_true_iff]; decide, fun γ h₁ h₂ => ?_, fun γ₁ γ₂ h₁ h₁' h₂ h₂' => ?_⟩
  · exact gamma_eq_of_fork (Equiv.refl (ZMod 7)).toEmbedding hg 5 hMap7 0 (by decide) h₁ h₂
  · exact gamma_unique_of_forks (Equiv.refl (ZMod 7)).toEmbedding hg pk7 hMap7 0
      (by decide) h₁ h₁' (by decide) h₂ h₂'

/-- Special HVZK simulation (`simProof_eq_proveDist`), exact `(7 : ℝ≥0∞)⁻¹` transcript mass, and
exact prime-order `gamma` uniformity (`map_gamma_uniform`) over `ZMod 7`. -/
theorem zmod7_shvzk_and_uniformity_pmf :
    simProof (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 (gamma 7 5 hMap7 0) 4 =
        proveDist (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4 ∧
      (simProof (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 (gamma 7 5 hMap7 0) 4)
        (prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 2 4) = (7 : ℝ≥0∞)⁻¹ ∧
      (PMF.uniformOfFintype (ZMod 7)).map (fun sk => gamma 7 sk hMap7 0) =
        PMF.uniformOfFintype (ZMod 7) ∧
      ((PMF.uniformOfFintype (ZMod 7)).map (fun sk => gamma 7 sk hMap7 0)) (5 : ZMod 7) =
        (7 : ℝ≥0∞)⁻¹ := by
  have hsim :
      simProof (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 (gamma 7 5 hMap7 0) 4 =
        proveDist (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4 :=
    simProof_eq_proveDist (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4
  have hinj :
      Function.Injective (fun r : ZMod 7 =>
        ((r • (3 : ZMod 7), r • hMap7 0),
          r + (Equiv.refl (ZMod 7)).toEmbedding 4 • (5 : ZMod 7))) := by
    intro r₁ r₂ h
    obtain ⟨-, h₂⟩ := Prod.mk.inj h
    exact add_right_cancel h₂
  have hdist :
      proveDist (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4 =
        (PMF.uniformOfFintype (ZMod 7)).map (fun r : ZMod 7 =>
          ((r • (3 : ZMod 7), r • hMap7 0),
            r + (Equiv.refl (ZMod 7)).toEmbedding 4 • (5 : ZMod 7))) := by
    rw [proveDist, SigmaProtocol.chaumPedersen, SigmaProtocol.linear_transcript]
    rfl
  have hmass :
      (proveDist (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 4)
          (prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 2 4) =
        (7 : ℝ≥0∞)⁻¹ := by
    rw [hdist, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (2 : ZMod 7)]
    · simp only [prove, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
      norm_num
    · intro r _ hr
      have hne :
          prove (Equiv.refl (ZMod 7)).toEmbedding 3 5 hMap7 0 2 4 ≠
            ((r • (3 : ZMod 7), r • hMap7 0),
              r + (Equiv.refl (ZMod 7)).toEmbedding 4 • (5 : ZMod 7)) := by
        intro heq
        exact hr (hinj heq.symm)
      simp only [hne, ↓reduceIte]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hunif :
      (PMF.uniformOfFintype (ZMod 7)).map (fun sk => gamma 7 sk hMap7 0) =
        PMF.uniformOfFintype (ZMod 7) :=
    map_gamma_uniform hMap7 0 (by decide) (by decide)
  refine ⟨hsim, ?_, hunif, ?_⟩
  · rw [hsim, hmass]
  · rw [hunif, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num

/-- Negative boundary witnesses: `g = 0` allows fake `γ' = 2 ≠ 6` to pass a 2-fork, `H x = 0`
collapses `gamma` across keys, and `simProof` creates an accepting single transcript for false
`γ' = 2 ≠ 6`. -/
theorem negative_boundary_witnesses :
    ((2 : ZMod 7) ≠ gamma 7 5 hMap7 0 ∧
      verify (Equiv.refl (ZMod 7)).toEmbedding 0 0 hMap7 0 2 ((0, 0), 4) 1 = true ∧
      verify (Equiv.refl (ZMod 7)).toEmbedding 0 0 hMap7 0 2 ((0, 0), 1) 2 = true) ∧
      ((2 : ZMod 7) ≠ 5 ∧ gamma 7 2 hMap7 1 = gamma 7 5 hMap7 1) ∧
      (verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 2 ((3, 2), 2) 3 = true ∧
        (simProof (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 2 3).support.Nonempty ∧
        ∀ pf ∈
          (simProof (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 2 3).support,
            verify (Equiv.refl (ZMod 7)).toEmbedding 3 pk7 hMap7 0 2 pf 3 = true) :=
  ⟨⟨by decide, by rw [verify_eq_true_iff]; decide, by rw [verify_eq_true_iff]; decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by rw [verify_eq_true_iff]; decide, PMF.support_nonempty _,
      fun (t, z) hmem => simProof_accepts _ _ _ _ _ _ _ hmem⟩⟩

end

end CslibFrontierTests.Crypto.Protocols.DLEQVRF
