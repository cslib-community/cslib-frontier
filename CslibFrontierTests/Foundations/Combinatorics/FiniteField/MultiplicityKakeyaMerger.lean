/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for `MultiplicityKakeyaMerger`

Ordinary-import client checks exercising concrete finite-field witnesses over `ZMod 11` and
`ZMod 601` and read-once branching-program witnesses for every public theorem in
`CslibFrontier/Foundations/Combinatorics/FiniteField/MultiplicityKakeyaMerger.lean`.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger

open Finset Cslib Cslib.Combinatorics.FiniteField Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Cslib.BranchingPrograms

private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 601) := ⟨by norm_num⟩

/-! ### 1. Concrete DKSS Somewhere-Random Merger, Two-Universal Hash, & Seed-Majority Witnesses -/

/-- Genuine somewhere-random 2-block source on `Fin 2 → Fin n → F`: block `i₀` is uniform on
`Fin n → F` while the other block is deterministically `0` (zero min-entropy). -/
private noncomputable def somewhereRandomSource (F : Type*) [Fintype F] [Nonempty F] [Zero F]
    (n : ℕ) (i₀ : Fin 2) : PMF (Fin 2 → Fin n → F) :=
  (PMF.uniformOfFintype (Fin n → F)).map fun u j => if j = i₀ then u else 0

private theorem minEntropy_map_somewhereRandomSource_same {F : Type*} [Fintype F] [Nonempty F]
    [Zero F] {n : ℕ} (i₀ : Fin 2) :
    minEntropy ((somewhereRandomSource F n i₀).map fun x => x i₀) =
      Real.logb 2 ((Fintype.card F : ℝ) ^ n) := by
  dsimp only [somewhereRandomSource]
  rw [PMF.map_comp]
  have hid : ((fun x : Fin 2 → Fin n → F => x i₀) ∘ fun u j => if j = i₀ then u else 0) = id :=
    funext fun _ => ite_eq_left rfl
  rw [hid, PMF.map_id, minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]

private theorem minEntropy_map_somewhereRandomSource_other {F : Type*} [Fintype F] [Nonempty F]
    [Zero F] {n : ℕ} {i₀ j : Fin 2} (hj : j ≠ i₀) :
    minEntropy ((somewhereRandomSource F n i₀).map fun x => x j) = 0 := by
  dsimp only [somewhereRandomSource]
  rw [PMF.map_comp]
  have hconst : ((fun x : Fin 2 → Fin n → F => x j) ∘ fun u k => if k = i₀ then u else 0) =
      fun _ => (0 : Fin n → F) := funext fun _ => ite_eq_right hj
  have hpure : (PMF.uniformOfFintype (Fin n → F)).map (fun _ => (0 : Fin n → F)) =
      PMF.pure (0 : Fin n → F) := by
    ext y
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp only [hy, ↓reduceIte, tsum_zero]
  rw [hconst, hpure, minEntropy_pure]

private def paramsZMod11 : CurveTubeParams (ZMod 11) 2 2 where
  nodes := ⟨fun j => (j.val : ZMod 11), fun j₁ j₂ h => by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all⟩
  mult := 4
  dropOrder := 2
  polyDeg := 7

/-- Concrete DKSS `CurveTubeIncidenceBound` and `isSource_curveMerger` witness over `ZMod 11`
(`K_out = 3`) on `somewhereRandomSource (ZMod 11) 2 1`, where block `0` has `minEntropy = 0` and
block `1` is uniform. -/
example :
    CurveTubeIncidenceBound paramsZMod11 ∧
    minEntropy ((somewhereRandomSource (ZMod 11) 2 1).map fun x => x 0) = 0 ∧
    IsSource (curveMergerDist paramsZMod11.nodes (somewhereRandomSource (ZMod 11) 2 1))
      (Real.logb 2 (3 : ℕ)) (curveMergerError paramsZMod11 (Real.logb 2 (11 ^ 2))) := by
  refine ⟨curveTubeIncidenceBound_of_le paramsZMod11 (by decide) (by decide),
    minEntropy_map_somewhereRandomSource_other (by decide), ?_⟩
  have hk : Real.logb 2 (11 ^ 2) ≤
      minEntropy ((somewhereRandomSource (ZMod 11) 2 1).map fun x => x 1) := by
    rw [minEntropy_map_somewhereRandomSource_same, ZMod.card 11]
    norm_num
  exact isSource_curveMerger paramsZMod11 (by decide) (by decide)
    (by decide) (by rw [ZMod.card 11]; decide) (by decide) _ 1 hk

private def paramsZMod601 : CurveTubeParams (ZMod 601) 2 2 where
  nodes := ⟨fun j => (j.val : ZMod 601), fun j₁ j₂ h => by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all⟩
  mult := 4
  dropOrder := 2
  polyDeg := 53

private theorem curveMergerError_zmod601_lt :
    (curveMergerError paramsZMod601 (Real.logb 2 ((601 : ℝ) ^ 2)) : ℝ) + (1 / 6 : ℝ) / 2 <
      1 / 6 := by
  have hpow : (2 : ℝ) ^ (-(Real.logb 2 ((601 : ℝ) ^ 2))) = ((601 : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
  have hval : (curveMergerError paramsZMod601 (Real.logb 2 ((601 : ℝ) ^ 2)) : ℝ) =
      ((53 * 601 ^ 2 : ℕ) : ℝ) / ((2 * 601 : ℕ) : ℝ) * ((601 : ℝ) ^ 2)⁻¹ +
      ((53 * 1 : ℕ) : ℝ) / ((3 * 601 : ℕ) : ℝ) := by
    unfold curveMergerError paramsZMod601
    simp only [ZMod.card 601, hpow]
    rfl
  rw [hval]
  norm_num

private theorem zmod601_logb_le :
    Real.logb 2 (Fintype.card (BitString 2)) + 2 * Real.logb 2 ((1 / 6 : ℝ)⁻¹) ≤
      Real.logb 2 ((144 : ℕ) : ℝ) := by
  rw [BitString.card, show (1 / 6 : ℝ)⁻¹ = 6 by norm_num]
  have hmul : (2 : ℝ) * Real.logb 2 6 = Real.logb 2 (6 ^ (2 : ℕ)) := by
    rw [Real.logb_pow]
    norm_num
  rw [hmul, ← Real.logb_mul (by norm_num) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)

private theorem zmod601_k_le :
    Real.logb 2 ((601 : ℝ) ^ 2) ≤
      minEntropy ((somewhereRandomSource (ZMod 601) 2 0).map fun x => x 0) := by
  rw [minEntropy_map_somewhereRandomSource_same, ZMod.card 601]
  norm_num

private theorem zmod601_card_le :
    Fintype.card (Fin 2 → ZMod 601) ≤ Fintype.card (BitString 19) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 601, BitString.card]
  norm_num

private theorem card_bitString2_or_and :
    (#{y : BitString 2 | (y 0 || y 1) = true} : ℝ) / Fintype.card (BitString 2) = 3 / 4 ∧
    (#{y : BitString 2 | (y 0 && y 1) = true} : ℝ) / Fintype.card (BitString 2) = 1 / 4 := by
  have h1 : #{y : BitString 2 | (y 0 || y 1) = true} = 3 := by decide
  have h2 : #{y : BitString 2 | (y 0 && y 1) = true} = 1 := by decide
  rw [h1, h2, BitString.card]
  norm_num

/-- End-to-end concrete witness over `ZMod 601` (`K_out = 144`, `δ = 1 / 6`, total error `< 1 / 6`)
on `somewhereRandomSource (ZMod 601) 2 0`, exercising `dist_curveMergerExtractor_le`,
`dist_curveMergerTwoUniversal_le`, `toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`, and
`exists_seedMajority_eq_of_curveMergerExtractor`. -/
example :
    let μ := somewhereRandomSource (ZMod 601) 2 0
    minEntropy (μ.map fun x => x 1) = 0 ∧
    ∃ (enc : (Fin 2 → ZMod 601) ↪ BitString 19),
      let hash : (Fin 2 → BitString 19) → (Fin 2 → ZMod 601) → BitString 2 :=
        fun s y => BitString.LinearHash.hash s (enc y)
      dist ((curveMergerDist paramsZMod601.nodes μ).bind fun y =>
        (PMF.uniformOfFintype (Fin 2 → BitString 19)).map fun s => (s, hash s y))
        (PMF.uniformOfFintype ((Fin 2 → BitString 19) × BitString 2)) ≤
          (curveMergerError paramsZMod601 (Real.logb 2 ((601 : ℝ) ^ 2)) : ℝ) + (1 / 6 : ℝ) / 2 ∧
      (μ.toOuterMeasure
        {x | seedMajority paramsZMod601.nodes (fun y s => hash s y)
          (fun y : BitString 2 => y 0 || y 1) x ≠ true}).toReal < 5 / 6 ∧
      (∃ x ∈ μ.support,
        seedMajority paramsZMod601.nodes (fun y s => hash s y)
          (fun y : BitString 2 => y 0 || y 1) x = true) ∧
      (∃ x ∈ μ.support,
        seedMajority paramsZMod601.nodes (fun y s => hash s y)
          (fun y : BitString 2 => y 0 && y 1) x = false) := by
  let μ := somewhereRandomSource (ZMod 601) 2 0
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le zmod601_card_le
  refine ⟨minEntropy_map_somewhereRandomSource_other (by decide), enc, ?_⟩
  dsimp only
  let hash : (Fin 2 → BitString 19) → (Fin 2 → ZMod 601) → BitString 2 :=
    fun s y => BitString.LinearHash.hash s (enc y)
  have htwo : IsTwoUniversal (PMF.uniformOfFintype (Fin 2 → BitString 19)) hash :=
    fun x y hxy => BitString.LinearHash.isTwoUniversal 19 2 (enc x) (enc y) (enc.injective.ne hxy)
  have hstrong := htwo.isStrongExtractor_of_logb_le (by norm_num) zmod601_logb_le
  have hKle : 144 ≤ Fintype.card (ZMod 601) ^ 2 := by
    rw [ZMod.card 601]
    norm_num
  have hdist1 := dist_curveMergerTwoUniversal_le paramsZMod601 (by decide) (by decide)
    (by decide) hKle (by decide) htwo (by norm_num) zmod601_logb_le μ 0 zmod601_k_le
  have hdist2 := dist_curveMergerExtractor_le paramsZMod601 (by decide) (by decide)
    (by decide) hKle (by decide) (fun y s => hash s y) hstrong μ 0 zmod601_k_le
  have hfail := toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor paramsZMod601
    (by decide) (by decide) (by decide) hKle (by decide)
    (fun y s => hash s y) hstrong.isExtractor μ 0 zmod601_k_le
    (fun y : BitString 2 => y 0 || y 1) true (δ_V := 1 / 4)
    (fun _ => by linarith [card_bitString2_or_and.1]) (fun h => absurd h (by decide))
  have htrue := exists_seedMajority_eq_of_curveMergerExtractor paramsZMod601
    (by decide) (by decide) (by decide) hKle (by decide)
    (fun y s => hash s y) hstrong.isExtractor μ 0 zmod601_k_le curveMergerError_zmod601_lt
    (fun y : BitString 2 => y 0 || y 1) true
    (fun _ => by linarith [card_bitString2_or_and.1]) (fun h => absurd h (by decide))
  have hfalse := exists_seedMajority_eq_of_curveMergerExtractor paramsZMod601
    (by decide) (by decide) (by decide) hKle (by decide)
    (fun y s => hash s y) hstrong.isExtractor μ 0 zmod601_k_le curveMergerError_zmod601_lt
    (fun y : BitString 2 => y 0 && y 1) false
    (fun h => absurd h (by decide)) (fun _ => by linarith [card_bitString2_or_and.2])
  exact ⟨(le_min hdist1 hdist2).trans (min_le_left _ _),
    by linarith [curveMergerError_zmod601_lt], htrue, hfalse⟩

/-! ### 2. Concrete `ReadOnceProgram` Width Lower Bound Witnesses -/

private theorem isStrongExtractor_innerProd (N : ℕ) :
    IsStrongExtractor
      (fun (x : BitString N) (s : BitString N) =>
        BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
  have hraw : IsStrongExtractor
      (fun (x : BitString N) (rows : Fin 1 → BitString N) => BitString.LinearHash.hash rows x)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
    refine BitString.LinearHash.isStrongExtractor N 1 (δ := 1 / 2) (by norm_num) ?_
    have hlog : Real.logb 2 (1 / 2 : ℝ)⁻¹ = 1 := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    rw [hlog]
    norm_num
  intro src hsrc
  let eS : (Fin 1 → BitString N) ≃ BitString N := Equiv.funUnique (Fin 1) (BitString N)
  let eO : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let e : ((Fin 1 → BitString N) × BitString 1) ≃ (BitString N × Bool) :=
    Equiv.prodCongr eS eO
  have hm := dist_map_le
    (src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
      (rows, BitString.LinearHash.hash rows x))
    (PMF.uniformOfFintype ((Fin 1 → BitString N) × BitString 1)) e
  have heq_lhs :
      ((src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
        (rows, BitString.LinearHash.hash rows x)).map e) =
      (src.bind fun x => (PMF.uniformOfFintype (BitString N)).map fun s =>
        (s, BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)) := by
    rw [PMF.map_bind]
    congr 1
    funext x
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv eS, PMF.map_comp]
    refine congrArg (fun f => (PMF.uniformOfFintype (Fin 1 → BitString N)).map f)
      (funext fun rows => ?_)
    simp only [Function.comp_apply, e, eS, eO, Equiv.prodCongr_apply, Equiv.funUnique_apply,
      Prod.map_apply]
    have hrows : (fun _ : Fin 1 => rows default) = rows := funext fun i => by fin_cases i; rfl
    rw [hrows]
    rfl
  rw [heq_lhs, uniformOfFintype_map_equiv] at hm
  exact hm.trans (hraw src hsrc)

/-- Explicit read-once branching program of length `4 + 4` storing `x : BitString 4` in its first
`4` steps and accumulating `∑ j, x j * s j` over `GF(2)` in its final `4` steps. -/
def innerProdROP4 : ReadOnceProgram (4 + 4) (BitString 4 × Bool) Bool where
  start := (fun _ => false, false)
  step i st b :=
    if h : i.val < 4 then
      (Function.update st.1 ⟨i.val, h⟩ b, st.2)
    else
      (st.1, st.2 ^^ (st.1 ⟨i.val - 4, by omega⟩ && b))
  accept st := st.2

private theorem eval_innerProdROP4 (x s : BitString 4) :
    innerProdROP4.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0 := by
  revert x s
  decide

/-- Unconditional concrete instantiation of `rpow_lt_card_state_of_isStrongExtractor_readOnce` on
`innerProdROP4` (with zero hypotheses). -/
example : (2 : ℝ) < Fintype.card (BitString 4 × Bool) := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_readOnce _
    (isStrongExtractor_innerProd 4) (by norm_num) innerProdROP4 eval_innerProdROP4
  have h2 : (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 3) = 2 := by norm_num
  rwa [h2] at hlb

/-- Concrete `N = 6, r = 6, k = 3` inner-product strong extractor (error `1 / 4 < 1 / 2`) forcing
strictly more than `2 ^ (6 - 3) = 8` states in any source-first `ReadOnceProgram 12 S Bool`. -/
example {S : Type*} [Fintype S] (prog : ReadOnceProgram (6 + 6) S Bool)
    (hComp : ∀ (x : BitString 6) (s : BitString 6),
      prog.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0) :
    (8 : ℝ) < Fintype.card S := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_readOnce _
    (isStrongExtractor_innerProd 6) (by norm_num) prog hComp
  have h8 : (2 : ℝ) ^ (((6 : ℕ) : ℝ) - 3) = 8 := by norm_num
  rwa [h8] at hlb

end CslibFrontierTests.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger
