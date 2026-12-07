/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.CellProbe.StaticLocalPRG
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.LocalPRGCellProbe
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Local PRGs, `NC⁰_t-Avoid`, and Restricted Static Cell-Probe Lower Bounds

Concrete small-parameter witnesses covering:
1. Explicit `StaticScheme` and `NonAdaptiveStaticScheme` YES and NO instances.
2. Concrete `t = 2` and `t = 4` `RangeAvoidanceData` (`IsKLocal 2` and `IsKLocal 4`) witnesses, plus
   an explicit `4`-local `1`-Fourier-resilient balanced quadratic map (`sampleFourBitResilient`)
   verified via `siegenthaler_anf_degree_le`.
3. Concrete joint witness `(S = 5, P)` simultaneously satisfying `P.Solves (pointQueryProblem 2)`
   and `1`-Fourier-resilience on all query decoders (`static_cellProbe_resilient_quadratic_break_lb`
   non-vacuity).
4. Concrete `LocalMap` witnesses instantiating `localPRG_barrier_t3` and `localPRG_barrier_t4`,
   plus non-vacuous regime comparisons showing strict separation over trivial/pigeonhole and
   baseline bounds:
   * `polyEvalModP_twoProbe_quadratic_break_lb` (`t = 2, w = 1`, `N = 4096, p = 4099, K = 54`)
     forcing `S ≥ 1366`, strictly beating both pigeonhole (`S ≥ 649`) and Siegel cell-sampling
     (`S ≥ 458`).
   * `static_cellProbe_resilient_quadratic_break_lb` (`t = 4, k = 2`, `1`-Fourier-resilient `w = 1`
     non-adaptive decoders on `pointQueryProblem 10000`) forcing `S ≥ 141`, strictly beating both
     pigeonhole (`S ≥ 14`) and naive degree-4 linearization (`S ≥ 24`).
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.LocalPRGCellProbe

open Cslib Cslib.BitString Cslib.CellProbe Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### 1. Concrete `StaticScheme` / `NonAdaptiveStaticScheme` YES and NO witnesses -/

/-- Explicit 3-query problem on 2-bit databases: `(x₀, x₁) ↦ (x₀, x₁, x₀ ^^ x₁)`. -/
def sampleThreeQueryProb : BitString 2 → BitString 3 :=
  fun d q =>
    match q with
    | ⟨0, _⟩ => d ⟨0, by decide⟩
    | ⟨1, _⟩ => d ⟨1, by decide⟩
    | ⟨2, _⟩ => xor (d ⟨0, by decide⟩) (d ⟨1, by decide⟩)

/-- YES witness: a non-adaptive 2-probe, 2-cell, 1-bit static scheme solving `sampleThreeQueryProb`.
-/
def sampleTwoCellScheme : NonAdaptiveStaticScheme (BitString 2) (Fin 3) Bool 2 1 2 where
  encode d := boolToMem d
  cells q i :=
    match q, i with
    | ⟨0, _⟩, _ => ⟨0, by decide⟩
    | ⟨1, _⟩, _ => ⟨1, by decide⟩
    | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  decode q vals :=
    match q with
    | ⟨0, _⟩ => (vals ⟨0, by decide⟩).val == 1
    | ⟨1, _⟩ => (vals ⟨0, by decide⟩).val == 1
    | ⟨2, _⟩ => xor ((vals ⟨0, by decide⟩).val == 1) ((vals ⟨1, by decide⟩).val == 1)

example : sampleTwoCellScheme.Solves sampleThreeQueryProb := by
  intro d q
  fin_cases q <;>
    simp only [NonAdaptiveStaticScheme.answer, sampleTwoCellScheme, sampleThreeQueryProb,
      boolToMem]
  · cases d ⟨0, by decide⟩ <;> decide
  · cases d ⟨1, by decide⟩ <;> decide
  · cases d ⟨0, by decide⟩ <;> cases d ⟨1, by decide⟩ <;> decide

example : sampleTwoCellScheme.toStaticScheme.DepthBounded 2 ∧
    sampleTwoCellScheme.toStaticScheme.ReadOnly :=
  ⟨sampleTwoCellScheme.toStaticScheme_depthBounded, sampleTwoCellScheme.toStaticScheme_readOnly⟩

/-- NO witness: no 1-cell, 1-bit `StaticScheme` can solve `sampleThreeQueryProb` (4 distinct
answer tables exceed `(2 ^ 1) ^ 1 = 2` memory states). -/
example (P : StaticScheme (BitString 2) (Fin 3) Bool 1 1) : ¬ P.Solves sampleThreeQueryProb := by
  intro hsol
  have hinj : Function.Injective sampleThreeQueryProb := by
    intro d₁ d₂ heq
    funext i
    fin_cases i
    · exact congrFun heq ⟨0, by decide⟩
    · exact congrFun heq ⟨1, by decide⟩
  have hcard := staticScheme_pigeonhole_of_injective P hsol hinj
  simp at hcard

/-! ### 2. Concrete `t = 2` and `t = 4` `RangeAvoidanceData`, resilience, and joint witness -/

/-- Concrete `2`-local `RangeAvoidanceData` with `2` inputs and `3` outputs:
`o₀ = x₀`, `o₁ = x₁`, `o₂ = x₀ ∧ x₁` (1 AND gate on wires 0 and 1). -/
def sampleTwoLocalInst : RangeAvoidanceData where
  inputLen := 2
  outputLen := 3
  code := ([(Boolean.Op.and, [0, 1])], [0, 1, 2])

example : sampleTwoLocalInst.IsKLocal 2 ∧ sampleTwoLocalInst.IsTwoLocal := by
  have h2 : sampleTwoLocalInst.IsTwoLocal := by
    intro o ho
    simp only [sampleTwoLocalInst, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide
  exact ⟨(sampleTwoLocalInst.isKLocal_two_iff_isTwoLocal).mpr h2, h2⟩

/-- Concrete `4`-local `RangeAvoidanceData` with `4` inputs and `5` outputs:
outputs `0..3` are input wires, output `4` is `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)`. -/
def sampleFourLocalInst : RangeAvoidanceData where
  inputLen := 4
  outputLen := 5
  code := ([(Boolean.Op.and, [0, 1]), (Boolean.Op.and, [2, 3]), (Boolean.Op.or, [4, 5])],
    [0, 1, 2, 3, 6])

example : sampleFourLocalInst.IsKLocal 4 := by
  intro o ho
  simp only [sampleFourLocalInst, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit `4`-local `1`-Fourier-resilient balanced quadratic function on 4 bits:
`f(x₀, x₁, x₂, x₃) = x₀ ^^ x₁ ^^ (x₂ && x₃)`.
It has `𝔽₂`-degree 2 (verified by Siegenthaler's theorem `siegenthaler_anf_degree_le`). -/
def sampleFourBitResilient (x : BitString 4) : Bool :=
  xor (xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)) (x ⟨2, by decide⟩ && x ⟨3, by decide⟩)

theorem isFourierResilient_sampleFourBitResilient :
    IsFourierResilient sampleFourBitResilient 1 := by
  intro A hA
  let S01 : Finset (Fin 4) := {(0 : Fin 4), (1 : Fin 4)}
  let S23 : Finset (Fin 4) := {(2 : Fin 4), (3 : Fin 4)}
  have hfun : (fun x : BitString 4 => signVal (sampleFourBitResilient x)) =
      fun x => chi ℝ S01 x * (1 - 2 * monomial ℝ S23 x) := by
    funext x
    have h01 : chi ℝ S01 x = signVal (x 0) * signVal (x 1) := by
      rw [chi_eq_prod_signVal, Finset.prod_pair (by decide)]
    have h23 : signVal (x 2 && x 3) = 1 - 2 * monomial ℝ S23 x := by
      rw [monomial_apply]
      cases hx2 : x 2 <;> cases hx3 : x 3 <;> simp [S23, hx2, hx3]
      norm_num
    change signVal (xor (xor (x 0) (x 1)) (x 2 && x 3)) = _
    rw [signVal_xor, signVal_xor, h01, h23]
  rw [hfun, fourierCoeff_chi_mul, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_const_mul,
    fourierCoeff_monomial]
  have hmem01 : (0 : Fin 4) ∈ symmDiff S01 A ∨ (1 : Fin 4) ∈ symmDiff S01 A := by
    by_contra hneither
    push Not at hneither
    have h0 : (0 : Fin 4) ∈ A := by
      by_contra hnot
      exact hneither.1 (Finset.mem_symmDiff.mpr (Or.inl ⟨by simp [S01], hnot⟩))
    have h1 : (1 : Fin 4) ∈ A := by
      by_contra hnot
      exact hneither.2 (Finset.mem_symmDiff.mpr (Or.inl ⟨by simp [S01], hnot⟩))
    have hsub : S01 ⊆ A := by
      intro i hi
      simp only [S01, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    have hcard01 : S01.card = 2 := by decide
    omega
  have hne_empty : symmDiff S01 A ≠ ∅ := by
    rcases hmem01 with h | h <;> exact Finset.ne_empty_of_mem h
  have hnot_sub : ¬ symmDiff S01 A ⊆ S23 := by
    intro hsub
    rcases hmem01 with h | h
    · exact absurd (hsub h) (by decide)
    · exact absurd (hsub h) (by decide)
  simp [hne_empty, hnot_sub]

example : subsetMobius
    (fun T => bitVal (ZMod 2) (sampleFourBitResilient fun i => decide (i ∈ T)))
    {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} = 0 := by
  have hmem := siegenthaler_anf_degree_le (S := Finset.univ) (t := 4) (r := 1)
    (fun _ _ h => by congr 1; funext i; exact h i (Finset.mem_univ i))
    (by decide) isFourierResilient_sampleFourBitResilient (by decide)
  exact subsetMobius_eq_zero_of_mem_lowDegree hmem (by decide)

/-- Concrete joint witness `(S = 5, P)` for `static_cellProbe_resilient_quadratic_break_lb`
(`N = 2, k = 2, t = 4`): a non-adaptive `4`-probe `1`-bit scheme solving `pointQueryProblem 2`
whose query decoders are all `1`-Fourier-resilient:
* Query `0` probes cells `{0, 2, 3, 4}` and outputs their XOR.
* Query `1` probes cells `{1, 2, 3, 4}` and outputs their XOR.
* Databases `0, 1, 2` encode to `00000`, `10000`, `01000`. -/
def sampleResilientPointQueryScheme :
    NonAdaptiveStaticScheme (Fin 3) (Fin 2) Bool 5 1 4 where
  encode d i :=
    match d, i with
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
    | _, _ => ⟨0, by decide⟩
  cells q i :=
    match q.val, i.val with
    | 0, 0 => ⟨0, by decide⟩
    | 1, 0 => ⟨1, by decide⟩
    | _, 1 => ⟨2, by decide⟩
    | _, 2 => ⟨3, by decide⟩
    | _, _ => ⟨4, by decide⟩
  decode _ vals :=
    xor (xor ((vals ⟨0, by decide⟩).val == 1) ((vals ⟨1, by decide⟩).val == 1))
      (xor ((vals ⟨2, by decide⟩).val == 1) ((vals ⟨3, by decide⟩).val == 1))

/-- Joint non-vacuity witness: `sampleResilientPointQueryScheme` simultaneously satisfies
`P.Solves (pointQueryProblem 2)` and `1`-Fourier-resilience on every query, and satisfies the
conclusion of `static_cellProbe_resilient_quadratic_break_lb`. -/
example :
    sampleResilientPointQueryScheme.Solves (pointQueryProblem 2) ∧
    (∀ q : Fin 2,
      IsFourierResilient
        (fun x : BitString 5 => sampleResilientPointQueryScheme.tableMap (boolToMem x) q) 1) ∧
    (2 ≤ monomialCount 5 2 ∧ 2 ≤ (5 + 1) ^ 2) := by
  have hsol : sampleResilientPointQueryScheme.Solves (pointQueryProblem 2) := by
    intro d q
    fin_cases d <;> fin_cases q <;> decide
  have hres : ∀ q : Fin 2,
      IsFourierResilient
        (fun x : BitString 5 => sampleResilientPointQueryScheme.tableMap (boolToMem x) q) 1 := by
    intro q A hA
    fin_cases q
    · let S0 : Finset (Fin 5) :=
        {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
      have heq : (fun x : BitString 5 =>
            signVal (sampleResilientPointQueryScheme.tableMap (boolToMem x) ⟨0, by decide⟩)) =
          fun x => signVal (parityOn S0 x) := by
        funext x
        congr 1
        simp only [NonAdaptiveStaticScheme.tableMap, sampleResilientPointQueryScheme, boolToMem, S0]
        rw [parityOn_insert (by decide), parityOn_insert (by decide), parityOn_insert (by decide),
          parityOn_singleton]
        cases x ⟨0, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨4, by decide⟩ <;> decide
      rw [heq, fourierCoeff_signVal_parityOn]
      have hne : A ≠ S0 := fun h => by
        have h4 : S0.card = 4 := by decide
        rw [h] at hA
        omega
      simp [hne]
    · let S1 : Finset (Fin 5) :=
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩}
      have heq : (fun x : BitString 5 =>
            signVal (sampleResilientPointQueryScheme.tableMap (boolToMem x) ⟨1, by decide⟩)) =
          fun x => signVal (parityOn S1 x) := by
        funext x
        congr 1
        simp only [NonAdaptiveStaticScheme.tableMap, sampleResilientPointQueryScheme, boolToMem, S1]
        rw [parityOn_insert (by decide), parityOn_insert (by decide), parityOn_insert (by decide),
          parityOn_singleton]
        cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
          cases x ⟨3, by decide⟩ <;> cases x ⟨4, by decide⟩ <;> decide
      rw [heq, fourierCoeff_signVal_parityOn]
      have hne : A ≠ S1 := fun h => by
        have h4 : S1.card = 4 := by decide
        rw [h] at hA
        omega
      simp [hne]
  exact ⟨hsol, hres,
    static_cellProbe_resilient_quadratic_break_lb (k := 2) (by decide)
      (pointQueryProblem_hasFullAffineSpan 2) sampleResilientPointQueryScheme hsol hres⟩

/-! ### 3. Concrete parameter regimes and `LocalMap` witnesses -/

/-- **Quadratic-break separation at `t = 2, w = 1`:**
on the explicit polynomial-evaluation problem `polyEvalModP 4099 54 4096` (`4099` prime,
`N = 4096`, `K = 54`, database size `4099 ^ 54 < 2 ^ 651`):
* Trivial pigeonhole only enforces `S ≥ 649` (`4099 ^ 54 < 2 ^ 651`).
* Siegel cell-sampling (`t = 2, r = 53`) only enforces `S ≥ 458`
  (`4096 * 53 * 52 < 54 * 458 * 457`).
* `polyEvalModP_twoProbe_quadratic_break_lb` proves **`1366 ≤ S`**, strictly beating both! -/
example {S : ℕ} (P : NonAdaptiveStaticScheme (Fin 54 → ZMod 4099) (Fin 4096) Bool S 1 2)
    (hsol : P.Solves (polyEvalModP 4099 54 4096)) :
    1366 ≤ S ∧ 4099 ^ 54 < 2 ^ 651 ∧ 4096 * 53 * 52 < 54 * 458 * 457 := by
  have : Fact (Nat.Prime 4099) := ⟨by norm_num⟩
  have hlog : Nat.log 2 4096 = 12 := by decide
  have hlb := polyEvalModP_twoProbe_quadratic_break_lb (p := 4099) (K := 54) (N := 4096)
    (by decide : 4096 ≤ 4099) P hsol (by omega)
  refine ⟨by omega, ?_, by decide⟩
  have h18 : (4099 : ℕ) ^ 18 < 2 ^ 217 := by norm_num
  calc (4099 : ℕ) ^ 54 = (4099 ^ 18) ^ 3 := by rw [← pow_mul]
    _ < (2 ^ 217) ^ 3 := Nat.pow_lt_pow_left h18 (by decide)
    _ = 2 ^ 651 := by rw [← pow_mul]

/-- **Quadratic-break separation at `t = 4` (`k = 2`) for `1`-Fourier-resilient `w = 1`
non-adaptive decoders via Siegenthaler:**
on `pointQueryProblem 10000` (`N = 10000` queries, only `10001` databases):
* Trivial pigeonhole only enforces `S ≥ 14` (`10001 ≤ 2 ^ 14`).
* Naive degree-4 linearization (`static_cellProbe_degree_linearization_lb`) only enforces `S ≥ 24`
  (`10000 ≤ monomialCount 24 4 = 12951`).
* `static_cellProbe_resilient_quadratic_break_lb` proves **`141 ≤ S`** for every `1`-Fourier-
  resilient `4`-probe non-adaptive `1`-bit scheme solving `pointQueryProblem 10000`, strictly
  beating both! -/
example {S : ℕ} (P : NonAdaptiveStaticScheme (Fin 10001) (Fin 10000) Bool S 1 4)
    (hsol : P.Solves (pointQueryProblem 10000))
    (hres : ∀ q : Fin 10000,
      IsFourierResilient (fun x : BitString S => P.tableMap (boolToMem x) q) 1) :
    141 ≤ S ∧ 10001 ≤ 2 ^ 14 ∧ 10000 ≤ monomialCount 24 4 := by
  have hlb := static_cellProbe_resilient_quadratic_break_lb (k := 2) (by decide)
    (pointQueryProblem_hasFullAffineSpan 10000) P hsol hres
  have hmon : monomialCount S 2 = 1 + S + S.choose 2 := by
    simp [monomialCount, Finset.sum_range_succ]
  have hS : 141 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hle140 : S ≤ 140 := by omega
    have h1 : S.choose 2 ≤ (140 : ℕ).choose 2 := Nat.choose_le_choose 2 hle140
    have h2 : (140 : ℕ).choose 2 = 9730 := by rw [Nat.choose_two_right]
    omega
  refine ⟨hS, by decide, ?_⟩
  simp only [monomialCount, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  decide

/-- Explicit 3-coordinate dependency set for `sampleLocalMap3`. -/
def sampleLocalMap3Deps (j : Fin 518) : Finset (Fin 4) :=
  {⟨j.val % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩,
   ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩}

/-- Concrete `3`-local map witness `BitString 4 → BitString 518` (cycling 3-variable Goldreich
predicates `x_a ^^ (x_b && x_c)`). -/
def sampleLocalMap3 : LocalMap 4 518 3 where
  toFun x j :=
    xor (x ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩)
      (x ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ &&
        x ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩)
  deps := sampleLocalMap3Deps
  card_deps_le j :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp))))
  dependsOn j x₁ x₂ hagree := by
    have h0 := hagree ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ (by simp [sampleLocalMap3Deps])
    have h1 := hagree ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ (by simp [sampleLocalMap3Deps])
    have h2 := hagree ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ (by simp [sampleLocalMap3Deps])
    simp only [h0, h1, h2]

/-- Concrete `4`-local map witness `BitString 4 → BitString 2060` built from
`sampleFourBitResilient`. -/
def sampleLocalMap4 : LocalMap 4 2060 4 where
  toFun x _ := sampleFourBitResilient x
  deps _ := Finset.univ
  card_deps_le _ := by simp
  dependsOn _ x₁ x₂ hagree := by
    congr 1
    funext i
    exact hagree i (Finset.mem_univ i)

/-- Concrete instantiation of `localPRG_barrier_t3` and `localPRG_barrier_t4` on explicit
`LocalMap` witnesses at `n = 4`. -/
example :
    ∃ J : Finset (Fin 518), J.Nonempty ∧ (1 : ℝ) / 128 ≤ linearTestBias sampleLocalMap3.toFun J :=
  localPRG_barrier_t3 sampleLocalMap3 (by decide)

example :
    ∃ J : Finset (Fin 2060), J.Nonempty ∧ (1 : ℝ) / 512 ≤ linearTestBias sampleLocalMap4.toFun J :=
  localPRG_barrier_t4 sampleLocalMap4 (by decide)

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.LocalPRGCellProbe
