/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.BlockTiling
public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Params
public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Program
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Asymptotics
import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.BlockPacking
import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.TablePrecomp
import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.TileAndRemainder
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Masek–Paterson Four-Russians Sub-Quadratic Edit Distance on the Word RAM

This module formalizes the Four-Russians sub-quadratic edit-distance algorithm of
[Masek and Paterson][MasekPaterson1980] on the canonical standard-basis
Word RAM (`Cslib.WordRAM`, `Basis.standard`), computing the exact canonical unit-cost Levenshtein
distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` over a finite alphabet `Fin σ`.

## Mathematical structure

1. **Differential `{-1, 0, +1}` DP step-vector invariant & `t × t` block tiling**
   (`Subquadratic.BlockTiling`): pure combinatorial differential invariant and exact `t × t`
   block-tiling equivalence `blockTiledEditDist_eq_editDist`.
2. **Parameters, instances, memory layout, and width certificates** (`Subquadratic.Params`):
   `alphabetBits`, `blockSize`, `workspaceBound`, `subquadraticEditDistSteps`,
   `FinAlphabetInstance`, `FinAlphabetPair`, and logarithmic word-width bounds.
3. **Uniform deterministic 38-register Word-RAM program** (`Subquadratic.Program`, with phase
   verification in the private leaves `Subquadratic.TablePrecomp`, `Subquadratic.BlockPacking`, and
   `Subquadratic.TileAndRemainder`): single fixed width-blind, `rand`-free `Program .standard 38`
   (`fourRussiansEditDistProgram`) computing `editDist Costs.unit x y` in `R[0]`.
4. **Sub-quadratic running time** (`Subquadratic.Asymptotics` and the headline theorems below):
   for any fixed finite alphabet `Fin σ`, all addresses and register values fit in logarithmic word
   width `w = O(log (m + n))`, and the end-to-end instruction bound
   `subquadraticEditDistSteps σ m n` satisfies `O(N² / (log N)²)` (`N = max m n`), hence `o(n²)`
   and strictly below `n²` for all sufficiently large `n`.

## Honest scope

* The algorithm operates on the uniform deterministic standard-basis Word RAM (`Basis.standard`)
  at logarithmic word width `w = Ω(log (m + n + σ))`, rather than the multi-tape Turing machine
  model with rational edit weights of [Masek and Paterson][MasekPaterson1980].
* The `O(n² / (log n)²)` asymptotic speedup holds for any fixed finite alphabet `Fin σ` (with
  constant depending polynomially on `σ` and `(log(3σ))²`).
* Paper-level citation: the full text of [MasekPaterson1980] was not locally inspected, so no
  internal theorem or page locators are claimed.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist`: exact `t × t` block-tiled
  unit-cost edit-distance evaluator.
* `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetInstance`,
  `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetPair`: finite-alphabet unit-cost edit-distance
  instances and their Word-RAM encodings and decidable word-width predicates.
* `Cslib.Algorithms.WordRAM.EditDistance.alphabetBits`,
  `Cslib.Algorithms.WordRAM.EditDistance.blockSize`,
  `Cslib.Algorithms.WordRAM.EditDistance.workspaceBound`,
  `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps`: Four-Russians parameters and
  end-to-end instruction count bound.
* `Cslib.Algorithms.WordRAM.EditDistance.fourRussiansEditDistProgram`: single fixed 38-register
  standard-basis Word-RAM program outputting `editDist Costs.unit` in `R[0]`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.blockTiledEditDist_eq_editDist`: exact recovery of
  canonical `editDist Costs.unit x y` by `t × t` block tiling.
* `Cslib.Algorithms.WordRAM.EditDistance.not_readsWidth_fourRussiansEditDistProgram`,
  `Cslib.Algorithms.WordRAM.EditDistance.isRandFree_fourRussiansEditDistProgram`: the compiled
  program is width-oblivious and deterministic (`rand`-free).
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_fourRussiansEditDist`,
  `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_fourRussiansEditDist`,
  `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_fourRussiansEditDist_fixed`,
  `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInTime_fourRussiansEditDist_fixed`:
  end-to-end Word-RAM correctness and instruction-bound certificates.
* `Cslib.Algorithms.WordRAM.EditDistance.subquadraticEditDistSteps_rect_le_div_log_sq`,
  `Cslib.Algorithms.WordRAM.EditDistance.tendsto_subquadraticEditDistSteps_div_sq_zero`,
  `Cslib.Algorithms.WordRAM.EditDistance.exists_subquadraticEditDistSteps_lt_sq`: explicit
  `O(N² / (log N)²)`, `o(n²)`, and eventual `< n²` bounds.
* `Cslib.Algorithms.WordRAM.EditDistance.uniformComputableInO_fourRussiansEditDist_div_log_sq`,
  `Cslib.Algorithms.WordRAM.EditDistance.exists_subquadratic_editDistance_wordRAM`: headline
  uniform sub-quadratic Word-RAM edit-distance theorems.

## References

* [R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*][WagnerFischer1974]
* [T. Hagerup, *Sorting and searching on the word RAM*][Hagerup1998]
* [W. J. Masek and M. S. Paterson, *A faster algorithm computing string edit
  distances*][MasekPaterson1980]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.WordRAM
open FourRussiansTiling
open FourRussiansReg
open FourRussiansCode

attribute [local wram_arith] baseBufHAddr baseTHAddr baseTVAddr baseUAddr baseVAddr baseHAddr
  baseHRowAddr memEndAddr workspaceBound

/-! ## Block-Tiled Evaluator and Equivalence -/

/-- Pure Four-Russians `t × t` block-tiled edit-distance evaluator for any `t ≥ 1` and alphabet
`Fin σ` (`σ ≥ 1`). -/
@[expose] def blockTiledEditDist (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (ht : 1 ≤ t)
    (x y : List (Fin σ)) : ℕ :=
  let P := x.length / t
  let Q := colBlocks t y.length
  let yPad := padTarget σ hσ t y
  let uBlocks : Fin P → Fin t → Fin σ := fun p r =>
    x[p.val * t + r.val]'(by
      have h1 : (p.val + 1) * t ≤ P * t := Nat.mul_le_mul_right t p.isLt
      have h2 : P * t ≤ x.length := Nat.div_mul_le_self x.length t
      have h3 := r.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega)
  let vBlocks : Fin Q → Fin t → Fin σ := fun q c =>
    yPad[q.val * t + c.val]'(by
      have hlen : yPad.length = Q * t := by
        dsimp only [yPad, Q, padTarget]
        rw [List.length_append, List.length_replicate]
        have := le_colBlocks_mul (n := y.length) ht
        omega
      have h1 : (q.val + 1) * t ≤ Q * t := Nat.mul_le_mul_right t q.isLt
      have h2 := c.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega)
  let hAfterBlocks := tileAllBlockRows uBlocks vBlocks P le_rfl
  let hUnpacked : Fin y.length → ℕ := fun j =>
    let q : Fin Q := ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
      (lt_of_lt_of_le j.isLt (le_colBlocks_mul ht))⟩
    let c : Fin t := ⟨j.val % t, Nat.mod_lt _ ht⟩
    hAfterBlocks q c
  let hFinal := sweepRemainderRows x y (P * t) hUnpacked (x.length - P * t) (by
    have : P * t ≤ x.length := Nat.div_mul_le_self x.length t
    omega)
  x.length + (∑ j : Fin y.length, hFinal j) - y.length

/-- **Full block-tiling equivalence:** For every finite alphabet `Fin σ` (`σ ≥ 1`), every block
size `t ≥ 1`, and all words `x, y : List (Fin σ)`, `blockTiledEditDist` computes the exact
canonical unit-cost Levenshtein distance `editDist Costs.unit x y`. -/
theorem blockTiledEditDist_eq_editDist (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (ht : 1 ≤ t)
    (x y : List (Fin σ)) :
    blockTiledEditDist σ hσ t ht x y = editDist Costs.unit x y := by
  unfold blockTiledEditDist
  dsimp only
  set P := x.length / t
  set Q := colBlocks t y.length
  set yPad := padTarget σ hσ t y
  have hP : P * t ≤ x.length := Nat.div_mul_le_self x.length t
  have hQ : yPad.length = Q * t := length_padTarget hσ ht y
  have hblocks := tileAllBlockRows_eq_diffs (x := x) (yPad := yPad) hP hQ
    (fun (p : Fin P) (r : Fin t) => x[p.val * t + r.val]'(by stride_omega))
    (fun _ _ => rfl)
    (fun (q : Fin Q) (c : Fin t) => yPad[q.val * t + c.val]'(by stride_omega))
    (fun _ _ => rfl)
    P le_rfl
  have hunpack : ∀ j : Fin y.length,
      tileAllBlockRows
        (fun (p : Fin P) (r : Fin t) => x[p.val * t + r.val]'(by stride_omega))
        (fun (q : Fin Q) (c : Fin t) => yPad[q.val * t + c.val]'(by stride_omega))
        P le_rfl
        ⟨j.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
          (lt_of_lt_of_le j.isLt (le_colBlocks_mul ht))⟩
        ⟨j.val % t, Nat.mod_lt _ ht⟩ = horizDiff x y (P * t) j.val := by
    intro j
    rw [hblocks, Nat.div_add_mod']
    exact horizDiff_padTarget hσ x y j.isLt
  have hrem := sweepRemainderRows_eq_diffs x y (P * t) _ hunpack (x.length - P * t) (by omega)
  rw [editDist_eq_sum_horizDiff x y]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun k => horizDiff x y x.length k) y.length]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrem j, show P * t + (x.length - P * t) = x.length by omega]

/-! ## Sub-Quadratic `O(N² / (log N)²)` Asymptotics -/

/-- **Rectangular `O(N² / (log N)²)` step bound (`N = max m n`):** For every alphabet size
`σ : ℕ`, there is an explicit constant `C > 0` such that `subquadraticEditDistSteps σ m n ≤
C · N² / (log N)²` for all `m, n` with `N = max m n ≥ 4`. -/
theorem subquadraticEditDistSteps_rect_le_div_log_sq {σ : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 4 ≤ max m n →
      (subquadraticEditDistSteps σ m n : ℝ) ≤
        C * ((max m n : ℕ) : ℝ) ^ 2 / (Real.log ((max m n : ℕ) : ℝ)) ^ 2 := by
  let b := alphabetBits σ
  let C : ℝ := 1216 * (b : ℝ) ^ 2 + 3680 * (σ : ℝ) ^ 2 + 5700
  refine ⟨C, by positivity, fun m n hN4 => ?_⟩
  set N := max m n
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (Real.log_pos hN1)
  have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    have h := log_pow_le_nat 2 (by decide) hN1.le
    norm_num at h
    exact h
  have hN_div : (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  obtain ⟨hlog_le_8bt, ht_upper⟩ := blockSize_log_bounds hN4
  have hterm1 := blockGridTerm_le_div_log_sq hN4 hlog_le_8bt hN_div
  have hterm2 := remainderTerm_le_div_log_sq hN4 ht_upper
  have hterm3 := linearTerm_le_div_log_sq (σ := σ) hN4 hN_div
  have hcast : (subquadraticEditDistSteps σ m n : ℝ) =
      19 * ((m / blockSize σ m n : ℕ) : ℝ) * (colBlocks (blockSize σ m n) n : ℝ) +
        21 * (blockSize σ m n : ℝ) * (n : ℝ) +
        (220 * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460) := by
    simp only [subquadraticEditDistSteps, colBlocks, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  have hsum : (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 +
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 +
      (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
      C * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    dsimp only [C]
    ring
  rw [hcast, ← hsum]
  exact add_le_add (add_le_add hterm1 hterm2) hterm3

/-- **Explicit `O(n² / log n)` step bound:** Immediate corollary of the `O(n² / (log n)²)` bound
for every alphabet size `σ : ℕ`. -/
private theorem subquadraticEditDistSteps_le_div_log {σ : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 4,
      (subquadraticEditDistSteps σ n n : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  obtain ⟨C, hC, hrect⟩ := subquadraticEditDistSteps_rect_le_div_log_sq (σ := σ)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hbound : (subquadraticEditDistSteps σ n n : ℝ) ≤
      C * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    simpa only [max_self] using hrect n n (by simpa only [max_self] using hn)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := exp_one_le_four.trans hn4
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  calc (subquadraticEditDistSteps σ n n : ℝ)
      ≤ C * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := hbound
    _ ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
        gcongr
        nlinarith

/-- **Strict sub-quadratic asymptotics (`o(n²)`):** For every alphabet size `σ : ℕ`,
`subquadraticEditDistSteps σ n n / n² → 0` as `n → ∞`. -/
theorem tendsto_subquadraticEditDistSteps_div_sq_zero {σ : ℕ} :
    Filter.Tendsto (fun n : ℕ => (subquadraticEditDistSteps σ n n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_le_div_log (σ := σ)
  have hlog_top : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hn_sq_pos]
  calc (subquadraticEditDistSteps σ n n : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.log (n : ℝ) := hbound n hn
    _ = C / Real.log (n : ℝ) * (n : ℝ) ^ 2 := by ring

/-- **Eventually strictly beats `n²`:** For every alphabet size `σ : ℕ`, there exists `N₀`
such that `subquadraticEditDistSteps σ n n < n²` for all `n ≥ N₀`. -/
theorem exists_subquadraticEditDistSteps_lt_sq {σ : ℕ} :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps σ n n < n ^ 2 := by
  have htend := tendsto_subquadraticEditDistSteps_div_sq_zero (σ := σ)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (subquadraticEditDistSteps σ n n : ℝ) / (n : ℝ) ^ 2 < 1 :=
    (Filter.Tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1) htend)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have h1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hlt := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_lt_one hnsq_pos] at hlt
  exact_mod_cast hlt

/-! ## End-to-End Word-RAM Execution and Computability Certificates -/

private theorem init_mem_src (I : FinAlphabetInstance) {i : ℕ} (hi : i < I.src.length) :
    (Data.init I.encode : Data 38).mem (4 + i) = (I.src[i]'hi).val := by
  rw [← List.getElem_map Fin.val]
  exact Data.init_mem_slice (r := 38) I.encode [I.sigma, I.src.length, I.tgt.length]
    (I.src.map Fin.val) (I.tgt.map Fin.val)
    (by simp [FinAlphabetInstance.encode])
    (by simpa using hi)

private theorem init_mem_tgt (I : FinAlphabetInstance) {j : ℕ} (hj : j < I.tgt.length) :
    (Data.init I.encode : Data 38).mem (4 + I.src.length + j) = (I.tgt[j]'hj).val := by
  rw [← List.getElem_map Fin.val]
  exact Data.init_mem_slice (r := 38) I.encode
    ([I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val) (I.tgt.map Fin.val) []
    (by simp [FinAlphabetInstance.encode])
    (by simpa using hj)

/-- End-to-end structured execution of `fourRussiansEditDistCode` from `Data.init I.encode`,
recovering `editDist Costs.unit I.src I.tgt` in `regAns` (`R[0]`) within
`subquadraticEditDistSteps I.sigma |x| |y| - 1` instructions. -/
private theorem exec_fourRussiansEditDistCode {w : ℕ} (I : FinAlphabetInstance)
    (hw : I.FitsWidth w) :
    ∃ xf, ExecWithin w fourRussiansEditDistCode (.init I.encode) xf
        (subquadraticEditDistSteps I.sigma I.src.length I.tgt.length - 1) ∧
      xf.regs regAns = editDist Costs.unit I.src I.tgt := by
  let σ := I.sigma
  let hσ := I.sigma_pos
  let m := I.src.length
  let n := I.tgt.length
  let t := blockSize σ m n
  obtain ⟨x₁, he₁, hm₁, hl₁⟩ := exec_setupCode I hw
  obtain ⟨x₂, he₂, hl₂, hm₂_in, hm₂_tab⟩ := exec_buildTablesCode hσ hw hl₁
  have hx₂_src : ∀ i (hi : i < m), x₂.mem (4 + i) = (I.src[i]'hi).val := fun i hi => by
    rw [hm₂_in _ (by wram_omega), hm₁]
    exact init_mem_src I hi
  have hx₂_tgt : ∀ j (hj : j < n), x₂.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hm₂_in _ (by wram_omega), hm₁]
    exact init_mem_tgt I hj
  obtain ⟨x₃, he₃, hl₃, hm₃_low, hm₃_u⟩ := exec_packUCode I hw hl₂ hx₂_src
  have hx₃_tgt : ∀ j (hj : j < n), x₃.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hm₃_low _ (by wram_omega)]
    exact hx₂_tgt j hj
  obtain ⟨x₄, he₄, hl₄, hm₄_low, hm₄_v⟩ := exec_packVCode I hw hl₃ hx₃_tgt
  obtain ⟨x₅, he₅, hl₅, hm₅_low, hm₅_h0⟩ := exec_initHCode hσ hw hl₄
  have _ : 0 ≤ m / t := Nat.zero_le _
  have hx₅_tab : TablesLoaded σ hσ m n x₅.mem := by
    intro uC vC hInC vInC hu hv hh hvi
    have hlt : flatBlockIdx σ t uC vC hInC vInC < tableSize σ m n := flatBlockIdx_lt hu hv hh hvi
    have hlo (a : ℕ) (ha : a < baseUAddr σ m n) : x₅.mem a = x₂.mem a := by
      rw [hm₅_low a (by wram_omega), hm₄_low a (by wram_omega), hm₃_low a ha]
    rw [hlo _ (by wram_omega), hlo _ (by wram_omega)]
    exact hm₂_tab uC vC hInC vInC hu hv hh hvi
  have hx₅_u : ∀ p < m / t, x₅.mem (baseUAddr σ m n + p) = srcBlockCode I p := fun p hp => by
    rw [hm₅_low _ (by wram_omega), hm₄_low _ (by wram_omega)]
    exact hm₃_u p hp
  have hx₅_v : ∀ q < colBlocks t n, x₅.mem (baseVAddr σ m n + q) = tgtBlockCode I q :=
    fun q hq => by
      rw [hm₅_low _ (by wram_omega)]
      exact hm₄_v q hq
  obtain ⟨x₆, he₆, hl₆, hm₆_low, hm₆_H⟩ := exec_tileBlocksCode I hw hl₅ hx₅_tab hx₅_u hx₅_v hm₅_h0
  obtain ⟨x₇, he₇, hl₇, hm₇_low, hm₇_row⟩ := exec_unpackHCode I hw hl₆ hm₆_H
  have hlo₇ (a : ℕ) (ha : a < baseBufHAddr m n) : x₇.mem a = x₂.mem a := by
    rw [hm₇_low a (by wram_omega), hm₆_low a (by wram_omega), hm₅_low a (by wram_omega),
      hm₄_low a (by wram_omega), hm₃_low a (by wram_omega)]
  have hx₇_src : ∀ i (hi : i < m), x₇.mem (4 + i) = (I.src[i]'hi).val := fun i hi => by
    rw [hlo₇ _ (by wram_omega)]
    exact hx₂_src i hi
  have hx₇_tgt : ∀ j (hj : j < n), x₇.mem (4 + m + j) = (I.tgt[j]'hj).val := fun j hj => by
    rw [hlo₇ _ (by wram_omega)]
    exact hx₂_tgt j hj
  obtain ⟨xf, he₈, hres⟩ := exec_remainderAndSumCode I hw hl₇ hx₇_src hx₇_tgt hm₇_row
  have hbound :
      (4 * Nat.log 2 (m + n + 2) + 4 * Nat.log 2 (3 * σ) + 5 * t + 45) +
      ((76 * (tableSize σ m n * t ^ 2) + 3) +
      ((20 * m + 3) +
      ((10 * m + 31 * n + 23) +
      ((5 * n + 4) +
      ((19 * (m / t) * colBlocks t n + 9 * m + 3) +
      ((8 * m + 25 * n + 19) +
      (21 * t * n + 9 * m + 15 * n + 28))))))) ≤
      subquadraticEditDistSteps σ m n - 1 := by
    have hlg1 : Nat.log 2 (m + n + 2) ≤ m + n + 2 := Nat.log_le_self 2 _
    have hlg2 : Nat.log 2 (3 * σ) ≤ 3 * σ := Nat.log_le_self 2 _
    have ht_le : t ≤ m + n + 2 := blockSize_le_add σ m n
    have hSt2 : tableSize σ m n * t ^ 2 ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_mul_sq_le hσ m n
    have hsig : σ ≤ σ ^ 2 := by nlinarith
    unfold subquadraticEditDistSteps colBlocks
    dsimp only [t, σ, m, n] at hlg1 hlg2 ht_le hSt2 hsig ⊢
    omega
  exact ⟨xf, (he₁.seq (he₂.seq (he₃.seq (he₄.seq (he₅.seq (he₆.seq (he₇.seq he₈))))))).mono hbound,
    hres⟩

/-- **End-to-end Word-RAM correctness and step bound (`FinAlphabetInstance`):** The single fixed
width-oblivious deterministic program `fourRussiansEditDistProgram` computes canonical
`editDist Costs.unit I.src I.tgt` in at most `subquadraticEditDistSteps I.sigma |x| |y|`
instructions (including `halt`) at every fitting word width. -/
theorem computesInTime_fourRussiansEditDist :
    fourRussiansEditDistProgram.ComputesInTime (fun _ => FinAlphabetInstance.encode)
      (fun I _ => subquadraticEditDistSteps I.sigma I.src.length I.tgt.length)
      FinAlphabetInstance.FitsWidth (fun I => editDist Costs.unit I.src I.tgt) := by
  refine (fourRussiansEditDistCode.computesInTime_program regAns
    (time := fun (I : FinAlphabetInstance) _ =>
      subquadraticEditDistSteps I.sigma I.src.length I.tgt.length - 1) ?_).mono
    ?_ (fun _ _ h => h)
  · intro I w hw _
    exact exec_fourRussiansEditDistCode I hw
  · intro I _
    unfold subquadraticEditDistSteps
    dsimp only
    omega

/-- Uniform Word-RAM computability of finite-alphabet unit-cost edit distance in
`subquadraticEditDistSteps` instructions, bundling logarithmic width admissibility. -/
theorem uniformComputableInTime_fourRussiansEditDist :
    UniformComputableInTime .standard
      (fun I : FinAlphabetInstance => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetInstance.encode)
      (fun I _ => subquadraticEditDistSteps I.sigma I.src.length I.tgt.length)
      FinAlphabetInstance.FitsWidth :=
  ⟨38, fourRussiansEditDistProgram, computesInTime_fourRussiansEditDist,
    FinAlphabetInstance.inputAdmissible⟩

/-- **Fixed-alphabet Word-RAM correctness and step bound:** For any fixed alphabet size `σ : ℕ`,
`fourRussiansEditDistProgram` computes `editDist Costs.unit I.src I.tgt` on `FinAlphabetPair σ`
at logarithmic word width `fixedLogWidth σ |x| |y| = O(log(|x| + |y|))` within
`subquadraticEditDistSteps σ |x| |y|` instructions. -/
theorem computesInTime_fourRussiansEditDist_fixed (σ : ℕ) :
    fourRussiansEditDistProgram.ComputesInTime
      (fun _ (I : FinAlphabetPair σ) => I.encode)
      (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w)
      (fun I => editDist Costs.unit I.src I.tgt) := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · refine (fourRussiansEditDistCode.computesInTime_program regAns
      (time := fun I _ => subquadraticEditDistSteps 0 I.src.length I.tgt.length - 1) ?_).mono
      (fun _ _ => le_rfl) (fun _ _ h => h)
    rintro ⟨src, tgt⟩ w hw _
    cases src with
    | cons a _ => exact Fin.elim0 a
    | nil =>
      cases tgt with
      | cons b _ => exact Fin.elim0 b
      | nil =>
        have hfit5 : Fits w 5 :=
          (fits_of_lt_pow (by decide : 5 < (0 + 0 + 2 + 1) ^ (0 + 4))).mono hw
        have hm1 : (Data.init (FinAlphabetPair.encode (⟨[], []⟩ : FinAlphabetPair 0)) :
            Data 38).mem 1 = 0 := by simp [FinAlphabetPair.encode]
        have hm2 : (Data.init (FinAlphabetPair.encode (⟨[], []⟩ : FinAlphabetPair 0)) :
            Data 38).mem 2 = 0 := by simp [FinAlphabetPair.encode]
        have hm3 : (Data.init (FinAlphabetPair.encode (⟨[], []⟩ : FinAlphabetPair 0)) :
            Data 38).mem 3 = 0 := by simp [FinAlphabetPair.encode]
        refine WP.exists_execWithin ?_
        wram_exec * [fourRussiansEditDistCode, setupCode, setupPart1Code, log2LoopCode,
          hm1, hm2, hm3]
        refine WP.loop_iter (by wram_simp [Cond.holds_lt]) ?_
        wram_exec *
        refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
        wram_exec * [log2LoopCode]
        refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
        wram_exec * [setupPart2Code, powLoopCode]
        refine WP.loop_iter (by wram_simp [Cond.holds_lt]) ?_
        wram_exec *
        refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
        wram_exec * [buildTablesCode]
        repeat
          refine WP.loop_exit (by wram_simp [Cond.holds_lt]) ?_
          wram_exec * [packUCode, packVCode, packBlocksCode, initHCode, tileBlocksCode,
            unpackHCode, remainderAndSumCode]
        wram_simp
        rfl
  · exact computesInTime_fourRussiansEditDist.recode (FinAlphabetPair.toInstance hσ)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl)
      (fun I _ hw => FinAlphabetPair.fitsWidth_of_fixedLogWidth hσ I hw)

/-- Uniform Word-RAM computability for any fixed finite alphabet `Fin σ` at logarithmic word
width `O(log(|x| + |y|))`. -/
theorem uniformComputableInTime_fourRussiansEditDist_fixed (σ : ℕ) :
    UniformComputableInTime .standard
      (fun I : FinAlphabetPair σ => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetPair.encode)
      (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) :=
  ⟨38, fourRussiansEditDistProgram, computesInTime_fourRussiansEditDist_fixed σ,
    FinAlphabetPair.inputAdmissible_fixed⟩

/-- **Uniform `O(N² / (log N)²)` Word-RAM computability (`UniformComputableInO`):** For every
fixed finite alphabet `Fin σ`, unit-cost Levenshtein edit distance is uniformly
computable on the standard Word RAM in `O(⌈(max |x| |y|)² / max 1 (log (max |x| |y|))²⌉₊)`
instructions at logarithmic word width `O(log(|x| + |y|))`. -/
theorem uniformComputableInO_fourRussiansEditDist_div_log_sq (σ : ℕ) :
    UniformComputableInO .standard
      (fun I : FinAlphabetPair σ => editDist Costs.unit I.src I.tgt)
      (fun _ => FinAlphabetPair.encode)
      (fun I => max I.src.length I.tgt.length)
      (fun n _ => ⌈(n : ℝ) ^ 2 / max 1 ((Real.log (n : ℝ)) ^ 2)⌉₊)
      (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) := by
  obtain ⟨C, hC, hbound⟩ := subquadraticEditDistSteps_rect_le_div_log_sq (σ := σ)
  refine ⟨fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length,
    uniformComputableInTime_fourRussiansEditDist_fixed σ,
    ⌈C⌉₊, max 4 ⌈Real.exp 1⌉₊, Nat.ceil_pos.mpr hC, ?_⟩
  intro I w hN _
  set N := max I.src.length I.tgt.length
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans hN
  have hNe : ⌈Real.exp 1⌉₊ ≤ N := (le_max_right 4 _).trans hN
  have hexp_le : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hNe)
  have hlog_ge_one : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hmax : max 1 ((Real.log (N : ℝ)) ^ 2) = (Real.log (N : ℝ)) ^ 2 :=
    max_eq_right (by nlinarith)
  have hNcast : (N : ℝ) = max (I.src.length : ℝ) (I.tgt.length : ℝ) := by simp [N]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  rw [← hNcast, hmax]
  calc (subquadraticEditDistSteps σ I.src.length I.tgt.length : ℝ)
      ≤ C * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := hbound I.src.length I.tgt.length hN4
    _ = C * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by ring
    _ ≤ (⌈C⌉₊ : ℝ) * (⌈(N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2⌉₊ : ℝ) :=
        mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _)
          (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)

/-- **Headline Masek–Paterson Four-Russians Sub-Quadratic Edit Distance on Canonical Word RAM:**
For every fixed finite alphabet `Fin σ`, there exists a single fixed, width-oblivious,
deterministic (`rand`-free) standard-basis Word-RAM program computing canonical unit-cost
Levenshtein distance `editDist Costs.unit I.src I.tgt` at logarithmic word width
`O(log(|x| + |y|))` in `O((max |x| |y|)² / (log (max |x| |y|))²)` instructions (strictly `o(n²)`
and strictly below `n²` for all sufficiently large equal-length strings). -/
theorem exists_subquadratic_editDistance_wordRAM (σ : ℕ) :
    ∃ (k : ℕ) (prog : Program .standard k),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesInTime (fun _ (I : FinAlphabetPair σ) => I.encode)
        (fun I _ => subquadraticEditDistSteps σ I.src.length I.tgt.length)
        (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w)
        (fun I => editDist Costs.unit I.src I.tgt) ∧
      InputAdmissible (fun _ (I : FinAlphabetPair σ) => I.encode)
        (fun I w => FinAlphabetPair.fixedLogWidth σ I.src.length I.tgt.length ≤ w) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 4 ≤ max m n →
        (subquadraticEditDistSteps σ m n : ℝ) ≤
          C * ((max m n : ℕ) : ℝ) ^ 2 / (Real.log ((max m n : ℕ) : ℝ)) ^ 2) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, subquadraticEditDistSteps σ n n < n ^ 2) :=
  ⟨38, fourRussiansEditDistProgram,
    not_readsWidth_fourRussiansEditDistProgram,
    isRandFree_fourRussiansEditDistProgram,
    computesInTime_fourRussiansEditDist_fixed σ,
    FinAlphabetPair.inputAdmissible_fixed,
    subquadraticEditDistSteps_rect_le_div_log_sq,
    exists_subquadraticEditDistSteps_lt_sq⟩

end Cslib.Algorithms.WordRAM.EditDistance
