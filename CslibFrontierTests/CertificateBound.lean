/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Foundations.Data.Code.ListDecoding.CertificateBound
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests: affine-subspace list-size bounds

Checked clients of `CslibFrontier.Foundations.Data.Code.ListDecoding.CertificateBound` on the
ternary repetition code of length 3 (`δ = 1`, dimension 1), where the radius `2 / 3` is the
boundary of both bounds:

* `isListDecodable_of_forall_affineSubspace_finrank_le` applies at the closed radius
  `ρ = δ - ε = 2 / 3` with list size `⌊(1 / (1 / 3)) ^ 1⌋₊ = 3`;
* `isListDecodable_affine_line` with `t = 2` gives list size 2 for every `ρ < 2 / 3` (and works
  at `t = 0` for `ρ < 0`);
* list size 2 fails at `ρ = 2 / 3`, where all three codewords are at distance 2 from `![0, 1, 2]`,
  so the radius of the line bound cannot be closed and the list size 3 of the first bound cannot
  be lowered.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CertificateBound

open Cslib.Code Finset

/-! ### Helper: repetition code `span F {fun _ => 1}` of length `n` -/

private abbrev repVec (F : Type*) [One F] (n : ℕ) : Fin n → F := fun _ ↦ 1

private def repCode (F : Type*) [Field F] (n : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F {repVec F n}

private theorem repCode_minWeight {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {c : Fin n → F} (hc : c ∈ repCode F n) (hc0 : c ≠ 0) :
    (1 : ℝ) * (Fintype.card (Fin n) : ℝ) ≤ (hammingNorm c : ℝ) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
  have ha0 : a ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hnorm : hammingNorm (a • repVec F n) = n := by
    simp [hammingNorm, repVec, ha0]
  simp [hnorm]

private theorem finrank_repCode {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) :
    Module.finrank F (repCode F n) = 1 := by
  refine finrank_span_singleton fun h ↦ ?_
  have := congr_fun h ⟨0, hn⟩
  exact one_ne_zero this

private theorem finrank_dir_repCode {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) :
    Module.finrank F (repCode F n).toAffineSubspace.direction = 1 := by
  rw [Submodule.toAffineSubspace_direction]
  exact finrank_repCode (F := F) hn

/-! ### The closed radius `ρ = δ - ε` of the dimension-`r` bound -/

/-- On the ternary length-3 repetition code (`δ = 1`, `dim = 1`), the dimension-`r` bound holds at
the exact closed radius `ρ = δ - ε = 2 / 3` (`ε = 1 / 3`) with `L = ⌊(1 / (1 / 3)) ^ 1⌋₊ = 3`. -/
example : IsListDecodable (repCode (ZMod 3) 3 : Set (Fin 3 → ZMod 3)) (2 / 3) 3 := by
  have h := isListDecodable_of_forall_affineSubspace_finrank_le (C := repCode (ZMod 3) 3)
    (δ := 1) (ε := 1 / 3) (ρ := 2 / 3) (r := 1) (by norm_num) le_rfl (by norm_num)
    (fun _ hc hc0 ↦ repCode_minWeight hc hc0)
    fun _ ↦ ⟨(repCode (ZMod 3) 3).toAffineSubspace,
      by simp [Submodule.toAffineSubspace_direction],
      (finrank_dir_repCode (by decide)).le, fun _ hc ↦ hc.1⟩
  have hfloor : ⌊(1 / ((1 : ℝ) / 3)) ^ 1⌋₊ = 3 := by
    rw [show (1 / ((1 : ℝ) / 3)) ^ 1 = (3 : ℕ) by norm_num, Nat.floor_natCast]
  rwa [hfloor] at h

/-! ### The open radius `(t / (t + 1)) * δ` of the line bound -/

/-- For `t = 2` on the ternary length-3 repetition code (`δ = 1`), the affine-line bound gives
`(ρ, 2)`-list-decodability for every `ρ < 2 / 3`. -/
example {ρ : ℝ} (hρ : ρ < 2 / 3) :
    IsListDecodable ((repCode (ZMod 3) 3).toAffineSubspace : Set (Fin 3 → ZMod 3)) ρ 2 :=
  isListDecodable_affine_line (δ := 1) (t := 2) (by linarith)
    (fun _ hv hv0 ↦ repCode_minWeight (by simpa using hv) hv0)
    (finrank_dir_repCode (by decide))

/-- For `t = 0`, `isListDecodable_affine_line` applies at negative radii (empty ball). -/
example :
    IsListDecodable ((repCode (ZMod 3) 3).toAffineSubspace : Set (Fin 3 → ZMod 3)) (-1) 0 :=
  isListDecodable_affine_line (δ := 1) (t := 0) (by norm_num)
    (fun _ hv hv0 ↦ repCode_minWeight (by simpa using hv) hv0)
    (finrank_dir_repCode (by decide))

/-- Sharpness at the `t = 2` boundary `ρ = 2 / 3`: all three codewords of the ternary length-3
repetition code lie at Hamming distance `2 = (2 / 3) * 3` from `![0, 1, 2]`, so neither the
affine-line bound (`t = 2`) nor lowering `L = 3` in the dimension-`r` bound holds at `ρ = 2 / 3`. -/
example :
    ¬ IsListDecodable ((repCode (ZMod 3) 3).toAffineSubspace : Set (Fin 3 → ZMod 3)) (2 / 3) 2 := by
  intro h
  let S : Finset (Fin 3 → ZMod 3) := {0, repVec (ZMod 3) 3, (2 : ZMod 3) • repVec (ZMod 3) 3}
  have hS : (S : Set (Fin 3 → ZMod 3)) ⊆
      {c ∈ ((repCode (ZMod 3) 3).toAffineSubspace : Set (Fin 3 → ZMod 3)) |
        (hammingDist c ![0, 1, 2] : ℝ) ≤ (2 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ)} := by
    intro c hc
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · refine ⟨Submodule.zero_mem _, ?_⟩
      have hd : hammingDist (0 : Fin 3 → ZMod 3) ![0, 1, 2] = 2 := by decide
      rw [hd]; norm_num
    · refine ⟨Submodule.subset_span rfl, ?_⟩
      have hd : hammingDist (repVec (ZMod 3) 3) ![0, 1, 2] = 2 := by decide
      rw [hd]; norm_num
    · refine ⟨Submodule.smul_mem _ 2 (Submodule.subset_span rfl), ?_⟩
      have hd : hammingDist ((2 : ZMod 3) • repVec (ZMod 3) 3) ![0, 1, 2] = 2 := by decide
      rw [hd]; norm_num
  have hle := isListDecodable_iff_forall_finset.mp h ![0, 1, 2] S hS
  have hcard : S.card = 3 := by decide
  omega

end CslibFrontierTests.CertificateBound
