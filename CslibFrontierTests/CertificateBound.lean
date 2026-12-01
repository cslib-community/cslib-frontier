/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Foundations.Data.Code.ListDecoding.CertificateBound
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests: list-decoding certificate and affine-subspace bounds

Checked client tests for `CslibFrontier.Foundations.Data.Code.ListDecoding.CertificateBound`,
exercising the radius boundaries on concrete repetition codes and verifying non-vacuity:

1. **Certificate bound at the exact closed radius `ρ = δ - ε`:** on the ternary length-3 repetition
   code (`δ = 1`, `r = 1`), `isListDecodable_of_forall_affineSubspace_finrank_le` applies right at
   `ρ = 2 / 3 = δ - 1 / 3` with `L = ⌊(1 / (1 / 3)) ^ 1⌋₊ = 3`, `certificate_pmf_of_finrank_le`
   produces a minimal-certificate distribution around `y = ![0, 1, 2]`, and `L = 3` is sharp
   (`¬ IsListDecodable C (2 / 3) 2`).
2. **One-dimensional affine-line boundary `ρ = (t / (t + 1)) * δ`:**
   * `t = 1` on the binary length-2 repetition code (`δ = 1`): `(ρ, 1)`-list-decodable for every
     `ρ < 1 / 2`, while at the closed boundary `ρ = 1 / 2` both codewords lie at distance `1` from
     `![0, 1]`, falsifying `(1 / 2, 1)`-list-decodability.
   * `t = 2` on the ternary length-3 repetition code (`δ = 1`): `(ρ, 2)`-list-decodable for every
     `ρ < 2 / 3`, while at the closed boundary `ρ = 2 / 3` all three codewords lie at distance `2`
     from `![0, 1, 2]`, falsifying `(2 / 3, 2)`-list-decodability.
3. **Minimal certificate interface and affine flag partition:** concrete coordinate certificate
   witnesses (`IsCertificateFor`, `IsMinimalCertificate`) and a 2-dimensional triangle witness for
   `exists_affine_flag_partition` over `ℚ`.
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

/-! ### 1. Certificate bound at the exact closed radius `ρ = δ - ε` -/

/-- On the ternary length-3 repetition code (`δ = 1`, `dim = 1`), the certificate bound holds at
the exact closed radius `ρ = δ - ε = 2 / 3` (`ε = 1 / 3`) with `L = ⌊(1 / (1 / 3)) ^ 1⌋₊ = 3`. -/
example : IsListDecodable (repCode (ZMod 3) 3 : Set (Fin 3 → ZMod 3)) (2 / 3) 3 := by
  have h := isListDecodable_of_forall_affineSubspace_finrank_le (C := repCode (ZMod 3) 3)
    (δ := 1) (ε := 1 / 3) (ρ := 2 / 3) (r := 1) (by norm_num) le_rfl (by norm_num)
    (fun _ hc hc0 ↦ repCode_minWeight hc hc0)
    fun _ ↦ ⟨(repCode (ZMod 3) 3).toAffineSubspace, fun _ hx ↦ hx,
      (finrank_dir_repCode (by decide)).le, fun _ hc ↦ hc.1⟩
  have hfloor : ⌊(1 / ((1 : ℝ) / 3)) ^ 1⌋₊ = 3 := by
    rw [show (1 / ((1 : ℝ) / 3)) ^ 1 = (3 : ℕ) by norm_num, Nat.floor_natCast]
  rwa [hfloor] at h

/-- Witness that `certificate_pmf_of_finrank_le` is non-vacuous at the closed boundary
`ρ = δ - ε = 2 / 3` around `y = ![0, 1, 2]` on the ternary length-3 repetition code. -/
example :
    let A := (repCode (ZMod 3) 3).toAffineSubspace
    let y : Fin 3 → ZMod 3 := ![0, 1, 2]
    ∃ μ : PMF {c : List (Fin 3) // IsMinimalCertificate A y c ∧ c.length ≤ 1},
      ∀ f ∈ (A : Set (Fin 3 → ZMod 3)),
        (hammingDist f y : ℝ) ≤ (1 - 1 / 3) * (Fintype.card (Fin 3) : ℝ) →
        ENNReal.ofReal ((1 / 3 : ℝ) ^ 1) ≤
          ∑' c : {c : {c : List (Fin 3) // IsMinimalCertificate A y c ∧ c.length ≤ 1} //
            IsCertificateFor A y f c.val}, μ c.val := by
  refine certificate_pmf_of_finrank_le (C := repCode (ZMod 3) 3) (δ := 1) (ε := 1 / 3) (r := 1)
    (by norm_num) le_rfl (fun _ hc hc0 ↦ repCode_minWeight hc hc0)
    (fun _ hx ↦ hx) (finrank_dir_repCode (by decide)).le ![0, 1, 2] ⟨0, Submodule.zero_mem _, ?_⟩
  have hd : hammingDist (0 : Fin 3 → ZMod 3) ![0, 1, 2] = 2 := by decide
  rw [hd]
  norm_num

/-- Coordinate `[0]` is a minimal certificate for `0` in `repCode (ZMod 3) 3` with respect to
`y = ![0, 1, 2]`. -/
example :
    IsMinimalCertificate (repCode (ZMod 3) 3).toAffineSubspace ![0, 1, 2] [0] ∧
      IsCertificateFor (repCode (ZMod 3) 3).toAffineSubspace ![0, 1, 2] 0 [0] := by
  have hcert : IsCertificateFor (repCode (ZMod 3) 3).toAffineSubspace ![0, 1, 2] 0 [0] := by
    rw [isCertificateFor_iff]
    ext g
    simp only [Set.mem_ofPred_eq, Submodule.mem_toAffineSubspace, List.mem_singleton,
      forall_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hg, hg0⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
      have ha : a = 0 := by simpa [repVec] using hg0
      simp [ha]
    · rintro rfl
      exact ⟨Submodule.zero_mem _, rfl⟩
  refine ⟨isMinimalCertificate_iff.mpr ⟨isCertificate_iff.mpr ⟨0, hcert⟩, fun a ha ↦ ?_⟩, hcert⟩
  have ha0 : a = 0 := by simpa using ha
  subst ha0
  intro h
  obtain ⟨f, hf⟩ := isCertificate_iff.mp h
  have hset := isCertificateFor_iff.mp hf
  have h0 : (0 : Fin 3 → ZMod 3) ∈ ({f} : Set (Fin 3 → ZMod 3)) :=
    hset ▸ ⟨Submodule.zero_mem _, fun _ h ↦ by cases h⟩
  have h1 : repVec (ZMod 3) 3 ∈ ({f} : Set (Fin 3 → ZMod 3)) :=
    hset ▸ ⟨Submodule.subset_span rfl, fun _ h ↦ by cases h⟩
  have heq : (0 : Fin 3 → ZMod 3) = repVec (ZMod 3) 3 :=
    (Set.mem_singleton_iff.mp h0).trans (Set.mem_singleton_iff.mp h1).symm
  exact zero_ne_one (congr_fun heq 0)

/-! ### 2. Affine-line radius boundary `(t / (t + 1)) * δ` -/

/-- For `t = 1` on the binary length-2 repetition code (`δ = 1`), the affine-line bound gives
`(ρ, 1)`-list-decodability for every `ρ < 1 / 2`. -/
example {ρ : ℝ} (hρ : ρ < 1 / 2) :
    IsListDecodable ((repCode (ZMod 2) 2).toAffineSubspace : Set (Fin 2 → ZMod 2)) ρ 1 :=
  isListDecodable_affine_line (C := repCode (ZMod 2) 2) (δ := 1) (t := 1) le_rfl (by linarith)
    (fun _ hc hc0 ↦ repCode_minWeight hc hc0) (fun _ hx ↦ hx)
    (finrank_dir_repCode (by decide))

/-- Sharpness at the `t = 1` boundary `ρ = 1 / 2`: both codewords of the binary length-2 repetition
code lie at Hamming distance `1 = (1 / 2) * 2` from `![0, 1]`. -/
example :
    ¬ IsListDecodable ((repCode (ZMod 2) 2).toAffineSubspace : Set (Fin 2 → ZMod 2)) (1 / 2) 1 := by
  intro h
  have hS : (({0, repVec (ZMod 2) 2} : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)) ⊆
      {c ∈ ((repCode (ZMod 2) 2).toAffineSubspace : Set (Fin 2 → ZMod 2)) |
        (hammingDist c ![0, 1] : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card (Fin 2) : ℝ)} := by
    intro c hc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · refine ⟨Submodule.zero_mem _, ?_⟩
      have hd : hammingDist (0 : Fin 2 → ZMod 2) ![0, 1] = 1 := by decide
      rw [hd]; norm_num
    · refine ⟨Submodule.subset_span rfl, ?_⟩
      have hd : hammingDist (repVec (ZMod 2) 2) ![0, 1] = 1 := by decide
      rw [hd]; norm_num
  have hle := isListDecodable_iff_forall_finset.mp h ![0, 1] {0, repVec (ZMod 2) 2} hS
  have hne : (0 : Fin 2 → ZMod 2) ≠ repVec (ZMod 2) 2 := fun heq ↦ zero_ne_one (congr_fun heq 0)
  rw [Finset.card_pair hne] at hle
  omega

/-- For `t = 2` on the ternary length-3 repetition code (`δ = 1`), the affine-line bound gives
`(ρ, 2)`-list-decodability for every `ρ < 2 / 3`. -/
example {ρ : ℝ} (hρ : ρ < 2 / 3) :
    IsListDecodable ((repCode (ZMod 3) 3).toAffineSubspace : Set (Fin 3 → ZMod 3)) ρ 2 :=
  isListDecodable_affine_line (C := repCode (ZMod 3) 3) (δ := 1) (t := 2) (by decide) (by linarith)
    (fun _ hc hc0 ↦ repCode_minWeight hc hc0) (fun _ hx ↦ hx)
    (finrank_dir_repCode (by decide))

/-- Sharpness at the `t = 2` boundary `ρ = 2 / 3`: all three codewords of the ternary length-3
repetition code lie at Hamming distance `2 = (2 / 3) * 3` from `![0, 1, 2]`, so neither the
affine-line bound (`t = 2`) nor lowering `L = 3` in the certificate bound holds at `ρ = 2 / 3`. -/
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

/-! ### 3. Boundary witness for `exists_affine_flag_partition` -/

/-- On the 3-point triangle `S = {![0, 0], ![1, 0], ![0, 1]}` in `Fin 2 → ℚ`, the affine span has
dimension `2`, so `exists_affine_flag_partition` partitions `S` into `3` nonempty proper subsets
(necessarily singletons) whose full cross-section spans a subspace of dimension at least `2`. -/
example :
    let S : Finset (Fin 2 → ℚ) := {![0, 0], ![1, 0], ![0, 1]}
    let r := Module.finrank ℚ (affineSpan ℚ (S : Set (Fin 2 → ℚ))).direction
    r = 2 ∧
    ∃ H : Fin (r + 1) → Finset (Fin 2 → ℚ),
      ((Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))).PairwiseDisjoint H ∧
      Finset.univ.biUnion H = S ∧
      (∀ i : Fin (r + 1), (H i).Nonempty) ∧
      (∀ (p : Fin (r + 1) → Fin 2 → ℚ) (M : Submodule ℚ (Fin 2 → ℚ)),
        (∀ i, p i ∈ H i) → (∀ i j, p i - p j ∈ M) → 2 ≤ Module.finrank ℚ M) := by
  let S : Finset (Fin 2 → ℚ) := {![0, 0], ![1, 0], ![0, 1]}
  have hdir : (affineSpan ℚ (S : Set (Fin 2 → ℚ))).direction = ⊤ := by
    rw [direction_affineSpan, eq_top_iff]
    intro v _
    have hv0 : (![0, 0] : Fin 2 → ℚ) ∈ (S : Set (Fin 2 → ℚ)) := by simp [S]
    have hv1 : (![1, 0] : Fin 2 → ℚ) ∈ (S : Set (Fin 2 → ℚ)) := by simp [S]
    have hv2 : (![0, 1] : Fin 2 → ℚ) ∈ (S : Set (Fin 2 → ℚ)) := by simp [S]
    have he1 : (![1, 0] : Fin 2 → ℚ) ∈ vectorSpan ℚ (S : Set (Fin 2 → ℚ)) := by
      have h : (![1, 0] : Fin 2 → ℚ) -ᵥ (![0, 0] : Fin 2 → ℚ) = ![1, 0] := by
        ext i; fin_cases i <;> simp
      exact h ▸ vsub_mem_vectorSpan ℚ hv1 hv0
    have he2 : (![0, 1] : Fin 2 → ℚ) ∈ vectorSpan ℚ (S : Set (Fin 2 → ℚ)) := by
      have h : (![0, 1] : Fin 2 → ℚ) -ᵥ (![0, 0] : Fin 2 → ℚ) = ![0, 1] := by
        ext i; fin_cases i <;> simp
      exact h ▸ vsub_mem_vectorSpan ℚ hv2 hv0
    have hv_eq : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
      ext i; fin_cases i <;> simp
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he1) (Submodule.smul_mem _ _ he2)
  have hr2 : Module.finrank ℚ (affineSpan ℚ (S : Set (Fin 2 → ℚ))).direction = 2 := by
    rw [hdir, finrank_top, Module.finrank_fin_fun]
  have hS2 : 2 ≤ S.card := by decide
  obtain ⟨_, H, hdisj, hunion, hne, _, hcross⟩ := exists_affine_flag_partition (F := ℚ) hS2
  refine ⟨hr2, H, hdisj, hunion, hne, fun p M hpH hpM ↦ ?_⟩
  have hle := hcross Finset.univ p M (fun i _ ↦ hpH i) (fun i _ j _ ↦ hpM i j)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

end CslibFrontierTests.CertificateBound
