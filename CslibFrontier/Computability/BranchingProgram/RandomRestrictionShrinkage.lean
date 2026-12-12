/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.FormulaCompilation
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Restriction Shrinkage and Andreev Bounds for Branching Programs

This module proves **original** random-restriction shrinkage (`Γ_BP = 1`), sink-canonical Shannon
counting, and worst-case / average-case `Ω(ε² N² / log² N)` Andreev lower bounds for deterministic
Boolean branching programs (`BranchingProgram`), building on partial-assignment restriction
(`BranchingProgram.Restriction`) and `bpQuerySize` (`BranchingProgram.FormulaCompilation`):

1. **Random-restriction shrinkage (`Γ_BP = 1`) and `parity` sharpness** (branching-program
   counterpart to De Morgan formula shrinkage [Subbotovskaya1961], [Jukna, Chapter 6][Jukna2012]):
   * Exact product `R_p` shrinkage (`rpExpect_branchCount_restrict`, `rpExpect_bpQuerySize_le`) and
     pure-`ℕ` uniform fixed-`k` extension shrinkage (`sum_extensions_branchCount_restrict`,
     `exists_withFree_bpQuerySize_mul_le`).
   * Exact sharpness on `parity n` (`n ≤ bpQuerySize (parity n) ≤ 2 * n`,
     `mul_le_rpExpect_bpQuerySize_parity`), pinning the shrinkage exponent `Γ_BP = 1`.
2. **Sink-canonical Shannon counting and worst-case / average-case `Ω(ε² N² / log² N)` Andreev
   lower bounds** (original branching-program adaptation of Andreev's block-parity method
   [Andreev1987], cf. [Jukna, Section 6.2][Jukna2012] for formulas and
   [Jukna, Section 15.1][Jukna2012] for Nechiporuk's worst-case `Ω(n² / log² n)` branching-program
   bound):
   * Sink-canonical counting (`card_bpQuerySize_le`) yields a pure-`ℕ` Shannon hard function
     (`exists_hard_function_bpQuerySize`: for `b ≥ 1`, `∃ h, 2 ^ b < 4 * b * bpQuerySize h`).
   * Under `1`-free-variable-per-block parity restriction, the surviving query count depends only on
     the block coordinate selection `t` (independent of the truth table `h` and fixed bits `z`).
     Selecting the minimum-query `t₀` gives:
     - **Universal reduction** (`bpQuerySize_mul_le_bpQuerySize_andreev`):
       `bpQuerySize h * m ≤ bpQuerySize (andreev b m)` for all `b, m : ℕ`.
     - **Worst-case bound** (`pow_two_le_mul_bpQuerySize_andreev_div`): for `b ≥ 1`,
       `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, `N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`.
     - **Average-case bound** (`sq_mul_two_pow_le_of_agree_andreev_bp`,
       `branchCount_ge_mul_sq_div_log_sq_of_agree_andreev`): via [Hoeffding1963] without a Markov
       `1 / ε` loss, `ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount` whenever
       `8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b` and `P` agrees with `andreev b m` on at least
       a `1 / 2 + ε` fraction of inputs.

All results in this module concern deterministic branching programs (`BranchingProgram`) measured by
query-node count `BranchingProgram.branchCount` (where `size = branchCount + 2` after sink
compression). They are original library formalizations and do not claim an external cited endpoint.

## Main results

* `Cslib.BranchingPrograms.rpExpect_branchCount_restrict`,
  `Cslib.BranchingPrograms.rpExpect_bpQuerySize_le`,
  `Cslib.BranchingPrograms.sum_extensions_branchCount_restrict`,
  `Cslib.BranchingPrograms.exists_withFree_bpQuerySize_mul_le`: `R_p` and fixed-`k`
  random-restriction shrinkage (`Γ_BP = 1`).
* `Cslib.BranchingPrograms.card_free_le_bpQuerySize_parity_restrict`,
  `Cslib.BranchingPrograms.le_bpQuerySize_parity`,
  `Cslib.BranchingPrograms.bpQuerySize_parity_le`,
  `Cslib.BranchingPrograms.mul_le_rpExpect_bpQuerySize_parity`: exact sharpness on `parity n`.
* `Cslib.BranchingPrograms.card_bpQuerySize_le`,
  `Cslib.BranchingPrograms.exists_hard_function_bpQuerySize`: sink-canonical Shannon counting.
* `Cslib.BranchingPrograms.bpQuerySize_mul_le_bpQuerySize_andreev`,
  `Cslib.BranchingPrograms.pow_two_le_mul_bpQuerySize_andreev_div`: worst-case `Ω(N² / log² N)`
  Andreev lower bound for deterministic branching programs.
* `Cslib.BranchingPrograms.sq_mul_two_pow_le_of_agree_andreev_bp`,
  `Cslib.BranchingPrograms.branchCount_ge_mul_sq_div_log_sq_of_agree_andreev`: average-case
  `Ω(ε² N² / log² N)` Andreev lower bound for deterministic branching programs.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 6 and 15][Jukna2012]
* [B. A. Subbotovskaya, *Realizations of linear functions by formulas*][Subbotovskaya1961]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset Function

/-! ### Section 1: Random-Restriction Shrinkage (`Γ_BP = 1`) and `parity` Sharpness -/

section ShrinkageAndParity

variable {n : ℕ}

/-- Marginal probability that coordinate `i` is left free under `R_p` equals `p`. -/
private theorem sum_rpWeight_indicator_none (p : ℝ) (i : Fin n) :
    ∑ ρ : PartialAssignment (Fin n),
      (if ρ i = none then rpWeight p ρ else 0) = p := by
  simpa [rpProb, Finset.sum_filter] using rpProb_all_free_eq_pow p {i}

/-- **Exact `R_p` random-restriction shrinkage for deterministic branching programs (`Γ_BP = 1`)**:
the expected surviving query count under `R_p` equals `p * P.branchCount`. -/
theorem rpExpect_branchCount_restrict (P : BranchingProgram (Fin n) Bool) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) =
      p * (P.branchCount : ℝ) := by
  have hexpand : ∀ ρ : PartialAssignment (Fin n),
      rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) =
        ∑ i : Fin n, (#(P.queriesIn {i}) : ℝ) * (if ρ i = none then rpWeight p ρ else 0) := by
    intro ρ
    have hfree : univ.filter (fun i : Fin n => i ∈ ρ.free) = ρ.free := by
      ext i
      simp
    rw [P.branchCount_restrict ρ, P.card_queriesIn_eq_sum ρ.free, Nat.cast_sum, Finset.mul_sum,
      ← hfree, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PartialAssignment.mem_free]
    split_ifs <;> ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ ρ : PartialAssignment (Fin n),
        (#(P.queriesIn {i}) : ℝ) * (if ρ i = none then rpWeight p ρ else 0)
      = ∑ i : Fin n, (#(P.queriesIn {i}) : ℝ) *
          ∑ ρ : PartialAssignment (Fin n), (if ρ i = none then rpWeight p ρ else 0) :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin n, (#(P.queriesIn {i}) : ℝ) * p :=
        Finset.sum_congr rfl fun i _ => by rw [sum_rpWeight_indicator_none p i]
    _ = p * (P.branchCount : ℝ) := by
        rw [← Finset.sum_mul, P.branchCount_eq_sum_card_queriesIn, Nat.cast_sum, mul_comm]

/-- Semantic `R_p` shrinkage: `𝔼_{R_p}[bpQuerySize (f ∘ ρ.fill)] ≤ p * bpQuerySize f`. -/
theorem rpExpect_bpQuerySize_le (f : BooleanFunction n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (f ∘ ρ.fill) : ℝ) ≤
      p * (bpQuerySize f : ℝ) := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  calc ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (f ∘ ρ.fill) : ℝ)
      ≤ ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) := by
        refine Finset.sum_le_sum fun ρ _ =>
          mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
        exact_mod_cast bpQuerySize_le (funext fun x => by rw [P.eval_restrict, hP]; rfl)
    _ = p * (P.branchCount : ℝ) := rpExpect_branchCount_restrict P p
    _ = p * (bpQuerySize f : ℝ) := by rw [hq]

/-- **Exact fixed-`k` uniform random-restriction shrinkage for branching programs** (pure `ℕ`,
branching-program counterpart to Subbotovskaya's formula shrinkage). -/
theorem sum_extensions_branchCount_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) (ρ₀ : PartialAssignment ι) (k : ℕ) :
    (∑ ρ ∈ ρ₀.extensions k, (P.restrict ρ).branchCount) * #ρ₀.free =
      k * (P.restrict ρ₀).branchCount * #(ρ₀.extensions k) := by
  have hexpand : ∀ ρ ∈ ρ₀.extensions k,
      (P.restrict ρ).branchCount =
        ∑ i ∈ ρ₀.free, if i ∈ ρ.free then #(P.queriesIn {i}) else 0 := by
    intro ρ hρ
    have hsub := (PartialAssignment.mem_extensions.1 hρ).1.free_subset
    rw [P.branchCount_restrict ρ, P.card_queriesIn_eq_sum ρ.free, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.sum_mul,
    P.branchCount_restrict ρ₀, P.card_queriesIn_eq_sum ρ₀.free, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_right_comm,
    PartialAssignment.card_filter_extensions_mem_free ρ₀ k hi]
  ring

/-- Existential fixed-`k` shrinkage for `bpQuerySize`: for `k ≤ n`, some partial assignment with
`k` free bits satisfies `bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f`. -/
theorem exists_withFree_bpQuerySize_mul_le (f : BooleanFunction n) {k : ℕ} (hkn : k ≤ n) :
    ∃ ρ ∈ PartialAssignment.withFree (Fin n) k,
      bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  have hcard_pos : 0 < #(PartialAssignment.withFree (Fin n) k) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hkn) (by positivity)
  have hsum := sum_extensions_branchCount_restrict P .empty k
  rw [PartialAssignment.free_empty, Finset.card_univ, Fintype.card_fin,
    P.branchCount_restrict .empty, PartialAssignment.free_empty, BranchingProgram.queriesIn,
    P.nodes.card_queriesIn_univ] at hsum
  obtain ⟨ρ, hρ, hρ_le⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.1 hcard_pos)
    (show ∑ ρ ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ).branchCount * n ≤
        ∑ _ρ ∈ PartialAssignment.withFree (Fin n) k, k * P.branchCount by
      rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_comm _ (k * P.branchCount)]
      exact hsum.le)
  refine ⟨ρ, hρ, ?_⟩
  have hbp : bpQuerySize (f ∘ ρ.fill) ≤ (P.restrict ρ).branchCount :=
    bpQuerySize_le (funext fun x => by rw [P.eval_restrict, hP]; rfl)
  calc bpQuerySize (f ∘ ρ.fill) * n ≤ (P.restrict ρ).branchCount * n := Nat.mul_le_mul_right n hbp
    _ ≤ k * P.branchCount := hρ_le
    _ = k * bpQuerySize f := by rw [hq]

/-- Every free coordinate of `parity n ∘ ρ.fill` is essential, giving
`#ρ.free ≤ bpQuerySize (parity n ∘ ρ.fill)`. -/
theorem card_free_le_bpQuerySize_parity_restrict (ρ : PartialAssignment (Fin n)) :
    #ρ.free ≤ bpQuerySize (parity n ∘ ρ.fill) := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq (parity n ∘ ρ.fill)
  rw [← hq]
  calc #ρ.free = ∑ _i ∈ ρ.free, 1 := by simp
    _ ≤ ∑ i ∈ ρ.free, #(P.queriesIn {i}) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnone : ρ i = none := PartialAssignment.mem_free.1 hi
        refine P.one_le_card_queriesIn_of_essential hP (x := fun _ => false) (a := true) ?_
        simp only [Function.comp_apply, PartialAssignment.fill_update_of_eq_none hnone]
        rw [show true = !(ρ.fill (fun _ => false) i) by simp [hnone], parity_update_not]
        cases parity n (ρ.fill fun _ => false) <;> decide
    _ = #(P.queriesIn ρ.free) := (P.card_queriesIn_eq_sum ρ.free).symm
    _ ≤ P.branchCount := P.card_queriesIn_le_branchCount ρ.free

/-- `n ≤ bpQuerySize (parity n)`. -/
theorem le_bpQuerySize_parity (n : ℕ) : n ≤ bpQuerySize (parity n) := by
  simpa [Function.comp_def] using card_free_le_bpQuerySize_parity_restrict (n := n) .empty

/-- Direct `2 * n`-query layered branching program computing `parity n` (and `!parity n`). -/
private def parityNodesAux : (n : ℕ) → BranchingProgram.Nodes (Fin n) Bool (2 * n + 2)
  | 0 => BranchingProgram.Nodes.twoSink (Fin 0)
  | n + 1 =>
    let Q := (parityNodesAux n).rename Fin.castSucc
    let q0 : BranchingProgram.Nodes (Fin (n + 1)) Bool (2 * n + 3) :=
      Q.node (.branch (Fin.last n) fun a =>
        if a then ⟨2 * n + 1, by omega⟩ else ⟨2 * n, by omega⟩)
    q0.node (.branch (Fin.last n) fun a =>
      if a then ⟨2 * n, by omega⟩ else ⟨2 * n + 1, by omega⟩)

private theorem parity_last_xor {m : ℕ} (x : BitString (m + 1)) :
    parity (m + 1) x = (x (Fin.last m) ^^ parity m fun i => x i.castSucc) := by
  have hx : x = Fin.snoc (fun i : Fin m => x i.castSucc) (x (Fin.last m)) := by
    funext i
    induction i using Fin.lastCases <;> simp
  conv_lhs => rw [hx]
  rw [parity_snoc, Bool.xor_comm]

private theorem parityNodesAux_spec :
    ∀ (n : ℕ),
      (parityNodesAux n).branchCount = 2 * n ∧
      (∀ x : BitString n,
        (parityNodesAux n).eval x ⟨2 * n, by omega⟩ = parity n x ∧
        (parityNodesAux n).eval x ⟨2 * n + 1, by omega⟩ = !(parity n x))
  | 0 => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | n + 1 => by
    obtain ⟨hq, hev⟩ := parityNodesAux_spec n
    refine ⟨?_, fun x => ?_⟩
    · simp only [parityNodesAux, BranchingProgram.Nodes.branchCount,
        BranchingProgram.Nodes.branchCount_rename, hq]
      omega
    · have ih := hev (fun i => x i.castSucc)
      have hcast0 : (⟨2 * n, by omega⟩ : Fin (2 * n + 2)).castSucc =
          (⟨2 * n, by omega⟩ : Fin (2 * n + 3)) := rfl
      have hcast1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)).castSucc =
          (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 3)) := rfl
      have hlast0 : (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 2)) =
          (Fin.last (2 * n + 2)).castSucc := Fin.ext (by simp; omega)
      have hlast1 : (⟨2 * (n + 1) + 1, by omega⟩ : Fin (2 * (n + 1) + 2)) =
          Fin.last (2 * n + 3) := Fin.ext (by simp; omega)
      rw [hlast0, hlast1]
      constructor
      · dsimp only [parityNodesAux]
        rw [BranchingProgram.Nodes.eval_node_castSucc,
          BranchingProgram.Nodes.eval_node_last_branch, parity_last_xor]
        cases x (Fin.last n)
        · simpa [Function.comp_def] using ih.1
        · simpa [Function.comp_def, Bool.true_xor] using ih.2
      · dsimp only [parityNodesAux]
        rw [BranchingProgram.Nodes.eval_node_last_branch, parity_last_xor]
        cases x (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, ← hcast1,
            BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_rename]
          simpa [Function.comp_def] using ih.2
        · simp only [↓reduceIte, ← hcast0,
            BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_rename]
          simpa [Function.comp_def, Bool.true_xor] using ih.1

/-- `bpQuerySize (parity n) ≤ 2 * n`. -/
theorem bpQuerySize_parity_le (n : ℕ) : bpQuerySize (parity n) ≤ 2 * n := by
  let P : BranchingProgram (Fin n) Bool :=
    { nodes := parityNodesAux n, start := ⟨2 * n, by omega⟩ }
  have hspec := parityNodesAux_spec n
  calc bpQuerySize (parity n) ≤ P.branchCount :=
        bpQuerySize_le (funext fun x => (hspec.2 x).1)
    _ = 2 * n := hspec.1

/-- **Exact sharpness of `Γ_BP = 1` on `parity n`**: under `R_p`, the expected branching-program
query size of `parity n ∘ ρ.fill` is at least `p * n` (and at most `2 * p * n`). -/
theorem mul_le_rpExpect_bpQuerySize_parity (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (n : ℝ) ≤
      ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (parity n ∘ ρ.fill) : ℝ) := by
  have hexp_free :
      ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (#ρ.free : ℝ) = p * (n : ℝ) := by
    have hcard : ∀ ρ : PartialAssignment (Fin n),
        rpWeight p ρ * (#ρ.free : ℝ) =
          ∑ i : Fin n, if ρ i = none then rpWeight p ρ else 0 := by
      intro ρ
      have hf : (#ρ.free : ℝ) = ∑ i : Fin n, if ρ i = none then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      rw [hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    simp_rw [hcard]
    rw [Finset.sum_comm]
    simp_rw [sum_rpWeight_indicator_none p]
    simp [mul_comm]
  rw [← hexp_free]
  refine Finset.sum_le_sum fun ρ _ =>
    mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
  exact_mod_cast card_free_le_bpQuerySize_parity_restrict ρ

end ShrinkageAndParity

/-! ### Section 2: Sink-Canonical Branching-Program Shannon Counting -/

section ShannonCounting

/-- Step table of a canonical `q`-query sink-compressed branching program on `Fin b`: each query
node `j : Fin q` specifies a variable in `Fin b` and two earlier targets in `Fin (j + 2)`. -/
private abbrev CanonSteps (b q : ℕ) : Type :=
  (j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2)

/-- Canonical encoding of a `q`-query sink-compressed branching program on `Fin b`, pairing its step
table with a start index in `Fin (q + 2)`. -/
private abbrev CanonBP (b q : ℕ) : Type :=
  CanonSteps b q × Fin (q + 2)

/-- Recursively decode a `CanonSteps b q` table into `BranchingProgram.Nodes (Fin b) Bool (q + 2)`
above the canonical two-sink base. -/
private def CanonSteps.toNodes {b : ℕ} :
    {q : ℕ} → CanonSteps b q → BranchingProgram.Nodes (Fin b) Bool (q + 2)
  | 0, _ => BranchingProgram.Nodes.twoSink (Fin b)
  | q + 1, s =>
    let (coord, onFalse, onTrue) := s (Fin.last q)
    (CanonSteps.toNodes (fun j : Fin q => s j.castSucc)).node
      (.branch coord fun a => if a then onTrue else onFalse)

/-- Decode a `CanonBP b q` into a deterministic branching program on `Fin b`. -/
private def CanonBP.toBP {b q : ℕ} (c : CanonBP b q) : BranchingProgram (Fin b) Bool :=
  ⟨c.1.toNodes, c.2⟩

/-- Upper bound on the number of `CanonBP b q` encodings. -/
private theorem card_canonBP_le (b q : ℕ) :
    Fintype.card (CanonBP b q) ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Fintype.card_pi]
  refine Nat.mul_le_mul_left (q + 2) ?_
  calc ∏ j : Fin q, Fintype.card (Fin b × Fin (j.val + 2) × Fin (j.val + 2))
      = ∏ j : Fin q, (b * ((j.val + 2) * (j.val + 2))) :=
        Finset.prod_congr rfl fun j _ => by simp [Fintype.card_prod, Fintype.card_fin]
    _ ≤ ∏ _j : Fin q, (b * (q + 2) ^ 2) := by
        refine Finset.prod_le_prod fun j _ => ?_
        rw [sq]
        have hj : j.val + 2 ≤ q + 2 := by omega
        exact Nat.mul_le_mul_left b (Nat.mul_le_mul hj hj)
    _ = (b * (q + 2) ^ 2) ^ q := by simp

/-- Extending a canonical step table with one dummy query node preserves evaluation on all earlier
nodes. -/
private def padSteps {b : ℕ} (hb : 1 ≤ b) {m : ℕ} (s : CanonSteps b m) :
    ∀ {q : ℕ}, m ≤ q → CanonSteps b q
  | 0, h => (Nat.le_zero.1 h) ▸ s
  | q + 1, h =>
    if hmq : m = q + 1 then hmq ▸ s
    else
      let prev := padSteps hb s (by omega : m ≤ q)
      Fin.lastCases (⟨0, hb⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) prev

private theorem eval_padSteps {b : ℕ} (hb : 1 ≤ b) {m : ℕ} (s : CanonSteps b m) :
    ∀ {q : ℕ} (h : m ≤ q) (x : BitString b) (v : Fin (m + 2)),
      (padSteps hb s h).toNodes.eval x (v.castLE (by omega)) = s.toNodes.eval x v
  | 0, h, x, v => by
    obtain rfl : m = 0 := Nat.le_zero.1 h
    rfl
  | q + 1, h, x, v => by
    dsimp only [padSteps]
    split_ifs with hmq
    · subst hmq
      rfl
    · have ih := eval_padSteps hb s (by omega : m ≤ q) x v
      have hcast : v.castLE (by omega : m + 2 ≤ q + 1 + 2) =
          (v.castLE (by omega : m + 2 ≤ q + 2)).castSucc := rfl
      rw [hcast]
      simp only [CanonSteps.toNodes, Fin.lastCases_castSucc,
        BranchingProgram.Nodes.eval_node_castSucc]
      exact ih

/-- Compile any node table `P : Nodes (Fin b) Bool k` directly into an evaluation-equivalent
`CanonSteps b P.branchCount` table together with a node index map. -/
private def nodesToCanon {b : ℕ} :
    {k : ℕ} → (P : BranchingProgram.Nodes (Fin b) Bool k) →
      CanonSteps b P.branchCount × (Fin k → Fin (P.branchCount + 2))
  | _, .empty => (fun j => j.elim0, Fin.elim0)
  | _, .node P (.sink bit) =>
    ((nodesToCanon P).1, Fin.lastCases (BranchingProgram.Nodes.sinkIdx bit) (nodesToCanon P).2)
  | _, .node P (.branch i next) =>
    (Fin.lastCases (i, (nodesToCanon P).2 (next false), (nodesToCanon P).2 (next true))
        (nodesToCanon P).1,
      Fin.lastCases (Fin.last (P.branchCount + 2)) fun u => ((nodesToCanon P).2 u).castSucc)

private theorem CanonSteps.toNodes_lastCases {b m : ℕ}
    (step : Fin b × Fin (m + 2) × Fin (m + 2)) (s : CanonSteps b m) :
    CanonSteps.toNodes (fun j : Fin (m + 1) => Fin.lastCases step s j) =
      s.toNodes.node (.branch step.1 fun a => if a then step.2.2 else step.2.1) := by
  simp only [CanonSteps.toNodes, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem nodesToCanon_spec {b : ℕ} :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (Fin b) Bool k),
      (∀ x bit, (nodesToCanon P).1.toNodes.eval x (BranchingProgram.Nodes.sinkIdx bit) = bit) ∧
      (∀ x v, (nodesToCanon P).1.toNodes.eval x ((nodesToCanon P).2 v) = P.eval x v)
  | _, .empty =>
    ⟨fun x bit => BranchingProgram.Nodes.eval_twoSink_sinkIdx x bit, fun _ v => v.elim0⟩
  | _, .node P (.sink bit) => by
    obtain ⟨hsink, hev⟩ := nodesToCanon_spec P
    dsimp only [nodesToCanon, BranchingProgram.Nodes.branchCount]
    refine ⟨hsink, fun x v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, BranchingProgram.Nodes.eval_node_last_sink]
      exact hsink x bit
    | cast u =>
      rw [Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
      exact hev x u
  | _, .node P (.branch i next) => by
    obtain ⟨hsink, hev⟩ := nodesToCanon_spec P
    dsimp only [nodesToCanon, BranchingProgram.Nodes.branchCount]
    rw [CanonSteps.toNodes_lastCases]
    refine ⟨fun x bit => ?_, fun x v => ?_⟩
    · have hs : (BranchingProgram.Nodes.sinkIdx (m := P.branchCount + 1) bit) =
          (BranchingProgram.Nodes.sinkIdx (m := P.branchCount) bit).castSucc := by
        cases bit <;> rfl
      rw [hs, BranchingProgram.Nodes.eval_node_castSucc]
      exact hsink x bit
    · induction v using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last, BranchingProgram.Nodes.eval_node_last_branch,
          BranchingProgram.Nodes.eval_node_last_branch]
        cases hx : x i <;> simpa [hx] using hev x (next _)
      | cast u =>
        rw [Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc,
          BranchingProgram.Nodes.eval_node_castSucc]
        exact hev x u

/-- **Branching-program function counting**: at most `(q + 2) * (b * (q + 2) ^ 2) ^ q` distinct
`b`-bit Boolean functions have branching-program query size at most `q`. -/
theorem card_bpQuerySize_le {b q : ℕ} (hb : 1 ≤ b) :
    #{f : BooleanFunction b | bpQuerySize f ≤ q} ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := by
  have hsub : (univ.filter fun f : BooleanFunction b => bpQuerySize f ≤ q) ⊆
      univ.image (fun c : CanonBP b q => c.toBP.eval) := by
    intro f hf
    obtain ⟨P, hP, hPq⟩ := exists_bp_eval_eq_branchCount_eq f
    have hle : P.nodes.branchCount ≤ q := hPq.le.trans (Finset.mem_filter.1 hf).2
    let c : CanonBP b q :=
      (padSteps hb (nodesToCanon P.nodes).1 hle,
        ((nodesToCanon P.nodes).2 P.start).castLE (by omega))
    refine Finset.mem_image.2 ⟨c, mem_univ c, funext fun x => ?_⟩
    rw [← hP]
    exact (eval_padSteps hb _ hle x _).trans ((nodesToCanon_spec P.nodes).2 x P.start)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (by simpa [Finset.card_univ] using card_canonBP_le b q))

/-- Elementary power-of-2 cap on the counting bound: whenever `q + 2 ≤ 2 ^ b`,
`(q + 2) * (b * (q + 2) ^ 2) ^ q ≤ 2 ^ (b + 3 * b * q)`. -/
private theorem canonBP_bound_le_two_pow {b q : ℕ} (hq : q + 2 ≤ 2 ^ b) :
    (q + 2) * (b * (q + 2) ^ 2) ^ q ≤ 2 ^ (b + 3 * b * q) := by
  have hb : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  calc (q + 2) * (b * (q + 2) ^ 2) ^ q
      ≤ 2 ^ b * (2 ^ b * (2 ^ b) ^ 2) ^ q := by gcongr
    _ = 2 ^ b * (2 ^ (3 * b)) ^ q := by ring
    _ = 2 ^ (b + 3 * b * q) := by rw [← pow_mul, ← pow_add]

private theorem four_mul_lt_two_pow {b : ℕ} (hb : 5 ≤ b) : 4 * b < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- **Pure-`ℕ` Shannon existence of a hard Boolean function for branching programs**:
for every `b ≥ 1`, there exists `h : BooleanFunction b` with `2 ^ b < 4 * b * bpQuerySize h`. -/
theorem exists_hard_function_bpQuerySize {b : ℕ} (hb : 1 ≤ b) :
    ∃ h : BooleanFunction b, 2 ^ b < 4 * b * bpQuerySize h := by
  by_cases hb5 : 5 ≤ b
  · have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb5
    set q := 2 ^ b / (4 * b)
    have h4bq : 4 * b * q ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) (4 * b)
    have hq2 : q + 2 ≤ 2 ^ b := by nlinarith
    have hexp : b + 3 * b * q < 2 ^ b := by nlinarith
    have hcard :
        #{f : BooleanFunction b | bpQuerySize f ≤ q} < Fintype.card (BooleanFunction b) := by
      calc #{f : BooleanFunction b | bpQuerySize f ≤ q}
          ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := card_bpQuerySize_le hb
        _ ≤ 2 ^ (b + 3 * b * q) := canonBP_bound_le_two_pow hq2
        _ < 2 ^ (2 ^ b) := Nat.pow_lt_pow_right (by decide) hexp
        _ = Fintype.card (BooleanFunction b) := by simp [BooleanFunction, BitString]
    obtain ⟨h, -, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := univ.filter fun f : BooleanFunction b => bpQuerySize f ≤ q) (t := univ)
      (by simpa [Finset.card_univ] using hcard)
    have hgt : q < bpQuerySize h := Nat.lt_of_not_ge (by simpa using hh)
    have hdiv : 2 ^ b < 4 * b * (q + 1) := by
      simpa [q] using Nat.lt_mul_div_succ (2 ^ b) (by omega : 0 < 4 * b)
    exact ⟨h, lt_of_lt_of_le hdiv (Nat.mul_le_mul_left (4 * b) hgt)⟩
  · have hlt : 2 ^ b < 4 * b * b := by
      rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl | rfl <;> decide
    exact ⟨parity b, hlt.trans_le (Nat.mul_le_mul_left (4 * b) (le_bpQuerySize_parity b))⟩

end ShannonCounting

/-! ### Section 3: 1-Per-Block Shrinkage and Worst- and Average-Case Andreev Bounds -/

section AndreevBranchingProgram

/-- Number of query nodes in `P : BranchingProgram (Fin (2 ^ b + b * m)) Bool` reading one of the
`b` selected block variables `andreevBlockVar b m j (t j)`. Depends only on `P` and `t`. -/
private def blockQueryCount {b m : ℕ} (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (t : Fin b → Fin m) : ℕ :=
  ∑ j : Fin b, #(P.queriesIn {andreevBlockVar b m j (t j)})

/-- Partial assignment on Andreev's `2 ^ b + b * m` inputs fixing the truth-table prefix to `h`,
leaving coordinate `(j, t j)` free in each block `j`, and fixing all other block bits to `z`. -/
private def andreevBlockRestrict {b m : ℕ} (h : BooleanFunction b) (t : Fin b → Fin m)
    (z : BitString (b * m)) : PartialAssignment (Fin (2 ^ b + b * m)) :=
  Fin.addCases
    (fun idx => some (h ((BitString.equivFin b).symm idx)))
    (fun u => if u ∈ Fin.prodGraph t then none else some (z u))

private theorem free_andreevBlockRestrict {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) :
    (andreevBlockRestrict h t z).free =
      univ.image (fun j : Fin b => andreevBlockVar b m j (t j)) := by
  ext w
  simp only [PartialAssignment.mem_free, Finset.mem_image, mem_univ, true_and]
  induction w using Fin.addCases with
  | left idx =>
    simp only [andreevBlockRestrict, Fin.addCases_left, reduceCtorEq, false_iff, not_exists]
    intro j hj
    fin_index [andreevBlockVar]
  | right u =>
    simp only [andreevBlockRestrict, Fin.addCases_right, andreevBlockVar]
    constructor
    · intro hnone
      by_cases hu : u ∈ Fin.prodGraph t
      · exact ⟨(finProdFinEquiv.symm u).1, by
          rw [← (Fin.mem_prodGraph_iff t u).1 hu, Prod.mk.eta, Equiv.apply_symm_apply]⟩
      · simp [hu] at hnone
    · rintro ⟨j, hj⟩
      have hu : u = finProdFinEquiv (j, t j) := (Fin.natAdd_injective _ _ hj).symm
      simp [hu, Fin.mem_prodGraph_iff]

private theorem andreevBlockVar_diag_injective {b m : ℕ} (t : Fin b → Fin m) :
    Function.Injective (fun j : Fin b => andreevBlockVar b m j (t j)) :=
  fun _ _ h => (Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.natAdd_injective _ _ h))).1

/-- Restrict `P` to the `b`-bit Boolean function `u ↦ P(h, blockEmbed t z u)` (`b ≥ 1`). -/
private def restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) :
    BranchingProgram (Fin b) Bool :=
  let proj : Fin (2 ^ b + b * m) → Fin b :=
    Fin.addCases (fun _ => ⟨0, hb⟩) (fun u => (finProdFinEquiv.symm u).1)
  ((P.restrict (andreevBlockRestrict h t z)).rename proj).flipCoords (blockRestParity t z)

private theorem eval_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    (restrictBlock hb P h t z).eval x =
      P.eval (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h)
        (blockEmbed t z x)) := by
  simp only [restrictBlock, BranchingProgram.eval_flipCoords, BranchingProgram.eval_rename,
    BranchingProgram.eval_restrict]
  congr 1
  funext w
  induction w using Fin.addCases with
  | left idx =>
    simp [andreevBlockRestrict, PartialAssignment.fill, Fin.append_left]
  | right u =>
    simp only [andreevBlockRestrict, PartialAssignment.fill, Fin.addCases_right, Fin.append_right,
      blockEmbed, Finset.piecewise, Function.comp_apply]
    by_cases hu : u ∈ Fin.prodGraph t <;> simp [hu]

private theorem branchCount_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) :
    (restrictBlock hb P h t z).branchCount = blockQueryCount P t := by
  dsimp only [restrictBlock]
  rw [BranchingProgram.branchCount_flipCoords, BranchingProgram.branchCount_rename,
    BranchingProgram.branchCount_restrict, free_andreevBlockRestrict,
    BranchingProgram.card_queriesIn_eq_sum]
  rw [Finset.sum_image (fun _ _ _ _ h => andreevBlockVar_diag_injective t h)]
  rfl

/-- Exact `1`-per-block average query count:
`m * ∑ t, blockQueryCount P t ≤ m ^ b * P.branchCount`. -/
private theorem mul_sum_blockQueryCount_le {b m : ℕ}
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) :
    m * ∑ t : Fin b → Fin m, blockQueryCount P t ≤ m ^ b * P.branchCount := by
  unfold blockQueryCount
  rw [Finset.sum_comm, Finset.mul_sum]
  have hper_block : ∀ j : Fin b,
      m * ∑ t : Fin b → Fin m, #(P.queriesIn {andreevBlockVar b m j (t j)}) =
        m ^ b * ∑ r : Fin m, #(P.queriesIn {andreevBlockVar b m j r}) := by
    intro j
    let e : (Fin b → Fin m) ≃ Fin m × ({k : Fin b // k ≠ j} → Fin m) :=
      Equiv.piSplitAt j (fun _ => Fin m)
    rw [← Fintype.sum_equiv e.symm
      (fun p => #(P.queriesIn {andreevBlockVar b m j (e.symm p j)})) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ r : Fin m,
        (∑ g : {k : Fin b // k ≠ j} → Fin m,
          #(P.queriesIn {andreevBlockVar b m j (e.symm (r, g) j)})) =
        m ^ (b - 1) * #(P.queriesIn {andreevBlockVar b m j r}) := by
      intro r
      have hev : ∀ g, e.symm (r, g) j = r := fun g => by simp [e]
      simp_rw [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin, smul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hpow : m * m ^ (b - 1) = m ^ b := by
      have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)
      rw [← pow_succ', Nat.sub_add_cancel hb]
    rw [← mul_assoc, hpow]
  rw [Finset.sum_congr rfl fun j _ => hper_block j, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left (m ^ b) ?_
  have hinj : Function.Injective (fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2) :=
    fun _ _ h => finProdFinEquiv.injective (Fin.natAdd_injective _ _ h)
  calc ∑ j : Fin b, ∑ r : Fin m, #(P.queriesIn {andreevBlockVar b m j r})
      = ∑ p : Fin b × Fin m, #(P.queriesIn {andreevBlockVar b m p.1 p.2}) :=
        (Fintype.sum_prod_type fun p : Fin b × Fin m =>
          #(P.queriesIn {andreevBlockVar b m p.1 p.2})).symm
    _ = ∑ w ∈ univ.image (fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2),
          #(P.queriesIn {w}) :=
        (Finset.sum_image (f := fun w => #(P.queriesIn {w}))
          (g := fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2)
          fun _ _ _ _ h => hinj h).symm
    _ = #(P.queriesIn (univ.image fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2)) :=
        (P.card_queriesIn_eq_sum _).symm
    _ ≤ P.branchCount := P.card_queriesIn_le_branchCount _

/-- Existence of a `1`-per-block selection `t` with `blockQueryCount P t * m ≤ P.branchCount`. -/
private theorem exists_blockQueryCount_mul_le {b m : ℕ} (hm : 1 ≤ m)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) :
    ∃ t : Fin b → Fin m, blockQueryCount P t * m ≤ P.branchCount := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (show
      ∑ t : Fin b → Fin m, blockQueryCount P t * m ≤
        ∑ _t : Fin b → Fin m, P.branchCount by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    exact mul_sum_blockQueryCount_le P)
  exact ⟨t, ht⟩

/-- **Universal worst-case Andreev branching-program reduction**: for every `b, m : ℕ` and
`h : BooleanFunction b`, `bpQuerySize h * m ≤ bpQuerySize (andreev b m)`. -/
theorem bpQuerySize_mul_le_bpQuerySize_andreev {b m : ℕ}
    (h : BooleanFunction b) : bpQuerySize h * m ≤ bpQuerySize (andreev b m) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hconst : h = fun _ => h (fun i => i.elim0) :=
      funext fun x => congrArg h (Subsingleton.elim x _)
    have h0 : bpQuerySize h = 0 := by
      rw [hconst]
      exact bpQuerySize_const _
    simp [h0]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨P, hP, hPq⟩ := exists_bp_eval_eq_branchCount_eq (andreev b m)
      obtain ⟨t, ht⟩ := exists_blockQueryCount_mul_le hm P
      let Q := restrictBlock hb P h t (fun _ => false)
      have hQeval : Q.eval = h := funext fun x => by
        rw [eval_restrictBlock hb P h t _ x, hP, andreev_append_blockEmbed]
      have hQbp : bpQuerySize h ≤ blockQueryCount P t := by
        rw [← branchCount_restrictBlock hb P h t (fun _ => false)]
        exact bpQuerySize_le hQeval
      calc bpQuerySize h * m ≤ blockQueryCount P t * m := Nat.mul_le_mul_right m hQbp
        _ ≤ P.branchCount := ht
        _ = bpQuerySize (andreev b m) := hPq

/-- **Worst-case `Ω(N² / log² N)` Andreev lower bound for deterministic branching programs**
(original adaptation of Andreev's block-parity method [Andreev1987] to branching programs):
for every `b ≥ 1` with `m = 2 ^ b / b` and `N = 2 ^ b + b * m`,
`N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`. -/
theorem pow_two_le_mul_bpQuerySize_andreev_div {b : ℕ} (hb : 1 ≤ b) :
    (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := by
  obtain ⟨h, hh⟩ := exists_hard_function_bpQuerySize hb
  have hred := bpQuerySize_mul_le_bpQuerySize_andreev (m := 2 ^ b / b) h
  have hN : 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b := by
    have := Nat.mul_div_le (2 ^ b) b
    omega
  have hbm : 2 ^ b ≤ 2 * (b * (2 ^ b / b)) := by
    have hdiv_pos : 1 ≤ 2 ^ b / b := Nat.div_pos (Nat.le_of_lt Nat.lt_two_pow_self) hb
    have hb_le : b ≤ b * (2 ^ b / b) := Nat.le_mul_of_pos_right b hdiv_pos
    have hrem := Nat.div_add_mod (2 ^ b) b
    have hmod := Nat.mod_lt (2 ^ b) hb
    omega
  calc (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ (2 * 2 ^ b) ^ 2 := Nat.pow_le_pow_left hN 2
    _ = 4 * (2 ^ b * 2 ^ b) := by ring
    _ ≤ 4 * (2 ^ b * (2 * (b * (2 ^ b / b)))) := by gcongr
    _ = 8 * b * (2 ^ b * (2 ^ b / b)) := by ring
    _ ≤ 8 * b * (4 * b * bpQuerySize h * (2 ^ b / b)) := by gcongr
    _ = 32 * b ^ 2 * (bpQuerySize h * (2 ^ b / b)) := by ring
    _ ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := Nat.mul_le_mul_left _ hred

/-! ### Section 4: Average-Case `Ω(ε² N² / log² N)` Andreev Lower Bound -/

/-- Exact uniformity of `blockEmbed`: summing `φ (blockEmbed t z u)` over `(z, u)` hits every
`y : BitString (b * m)` exactly `2 ^ b` times. -/
private theorem sum_sum_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (φ : BitString (b * m) → ℝ) :
    ∑ z : BitString (b * m), ∑ u : BitString b, φ (blockEmbed t z u) =
      2 ^ b * ∑ y : BitString (b * m), φ y := by
  have hinj : Function.Injective fun p : BitString (b * m) × BitString b =>
      (blockEmbed t p.1 p.2, fun j : Fin b => p.1 (finProdFinEquiv (j, t j))) := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain ⟨hy, hv⟩ := Prod.mk.inj h
    have hz : z = z' := funext fun i => by
      by_cases hi : i ∈ Fin.prodGraph t
      · have hti := (Fin.mem_prodGraph_iff t i).1 hi
        have := congrFun hv (finProdFinEquiv.symm i).1
        rwa [← hti, Prod.mk.eta, Equiv.apply_symm_apply] at this
      · simpa [blockEmbed, Finset.piecewise_eq_of_notMem _ _ _ hi] using congrFun hy i
    subst hz
    refine Prod.ext rfl (funext fun j => ?_)
    have hmem : finProdFinEquiv (j, t j) ∈ Fin.prodGraph t := by simp [Fin.mem_prodGraph_iff]
    have hyj := congrFun hy (finProdFinEquiv (j, t j))
    simp only [blockEmbed, Finset.piecewise_eq_of_mem _ _ _ hmem, Equiv.symm_apply_apply] at hyj
    exact Bool.xor_left_inj.1 hyj
  rw [← Fintype.sum_prod_type' (fun z u => φ (blockEmbed t z u)),
    Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj)
      _ (fun q => φ q.1) fun _ => rfl,
    Fintype.sum_prod_type' (fun y (_ : BitString b) => φ y)]
  simp [Finset.mul_sum, BitString]

/-- Exact uniformity of the block embedding for any branching program `P` and any fixed
block selection `t : Fin b → Fin m`. -/
private theorem sum_sum_agree_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) (t : Fin b → Fin m) :
    ∑ z : BitString (b * m), ∑ h : BooleanFunction b,
        (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ) =
      (2 ^ b : ℝ) * (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ) := by
  let enc := (BitString.equivFin b).arrowCongr (Equiv.refl Bool)
  rw [Finset.sum_comm]
  have hstep (h : BooleanFunction b) :
      ∑ z : BitString (b * m), ∑ u : BitString b,
          (if (restrictBlock hb P h t z).eval u = h u then (1 : ℝ) else 0) =
        (2 ^ b : ℝ) * ∑ y : BitString (b * m),
          if P.eval (Fin.append (enc h) y) = andreev b m (Fin.append (enc h) y) then 1 else 0 := by
    rw [← sum_sum_blockEmbed t]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by
      rw [eval_restrictBlock hb P h t z u, andreev_append_blockEmbed h t z u]
  simp_rw [← Finset.sum_boole (R := ℝ), hstep, ← Finset.mul_sum]
  congr 1
  rw [← (Fin.appendEquiv (2 ^ b) (b * m)).sum_comp, Fintype.sum_prod_type]
  exact Fintype.sum_equiv enc _ _ fun _ => rfl

/-- **Finite average-case Andreev branching-program bound** (original; uses [Hoeffding1963]):
if `P` agrees with `andreev b m` on at least a `1 / 2 + ε` fraction of all `2 ^ (2 ^ b + b * m)`
inputs (`b ≥ 1`, `m ≥ 1`, `ε > 0`), then for `q := P.branchCount / m`:
`ε ^ 2 * 2 ^ b / 2 ≤ Real.log (2 / ε) + Real.log ((q + 2) * (b * (q + 2) ^ 2) ^ q)`. -/
theorem sq_mul_two_pow_le_of_agree_andreev_bp {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) {ε : ℝ} (hε : 0 < ε)
    (hagree :
      (1 / 2 + ε) * (2 ^ (2 ^ b + b * m) : ℝ) ≤
        (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ)) :
    ε ^ 2 * (2 ^ b : ℝ) / 2 ≤
      Real.log (2 / ε) +
        Real.log ((((P.branchCount / m + 2) *
          (b * (P.branchCount / m + 2) ^ 2) ^ (P.branchCount / m) : ℕ) : ℝ)) := by
  obtain ⟨t₀, ht₀⟩ := exists_blockQueryCount_mul_le hm P
  set q := P.branchCount / m
  have hq_le : blockQueryCount P t₀ ≤ q := (Nat.le_div_iff_mul_le hm).2 ht₀
  let ag (z : BitString (b * m)) (h : BooleanFunction b) : ℝ :=
    (#{u : BitString b | (restrictBlock hb P h t₀ z).eval u = h u} : ℝ)
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (show
      ∑ _z : BitString (b * m), (1 / 2 + ε) * (2 ^ (2 ^ b) : ℝ) * (2 ^ b : ℝ) ≤
        ∑ z : BitString (b * m), ∑ h : BooleanFunction b, ag z h by
    rw [sum_sum_agree_restrictBlock hb P t₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card (BitString (b * m)) : ℝ) = (2 ^ (b * m) : ℝ) by simp [BitString]]
    calc _ = (2 ^ b : ℝ) * ((1 / 2 + ε) * (2 ^ (2 ^ b + b * m) : ℝ)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hagree (by positivity))
  set τ : ℝ := (2 ^ b : ℝ) / 2 + ε / 2 * (2 ^ b : ℝ)
  let Good : Finset (BooleanFunction b) := univ.filter fun h => τ ≤ ag z₀ h
  have hGood_card : (ε / 2) * (2 ^ (2 ^ b) : ℝ) ≤ (#Good : ℝ) := by
    have hsum : ∑ h : BooleanFunction b, ag z₀ h ≤
        ∑ h : BooleanFunction b, (τ + if h ∈ Good then (2 ^ b : ℝ) else 0) :=
      Finset.sum_le_sum fun h _ => by
        by_cases hh : h ∈ Good
        · have hle : ag z₀ h ≤ (2 ^ b : ℝ) := by
            simpa [ag, BitString] using (Nat.cast_le (α := ℝ)).2
              (Finset.card_le_univ {u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u})
          simp only [hh, ↓reduceIte]
          linarith [show (0 : ℝ) ≤ τ by positivity]
        · simp only [hh, ↓reduceIte, add_zero]
          exact le_of_not_ge fun hge => hh (Finset.mem_filter.2 ⟨mem_univ _, hge⟩)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
      show (Fintype.card (BooleanFunction b) : ℝ) = (2 ^ (2 ^ b) : ℝ) by
        simp [BooleanFunction, BitString]] at hsum
    have h2b : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
    dsimp only [τ] at hsum
    nlinarith
  set M : ℝ := (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)
  have hGood_upper :
      (#Good : ℝ) ≤ M * ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
    let Pool : Finset (BooleanFunction b) := univ.filter fun g => bpQuerySize g ≤ q
    have hcard_le : (#Good : ℝ) ≤ ∑ g ∈ Pool,
        (#{h : BooleanFunction b | τ ≤ (#{u : BitString b | g u = h u} : ℝ)} : ℝ) := by
      exact_mod_cast (Finset.card_le_card (t := Pool.biUnion fun g =>
          univ.filter fun h : BooleanFunction b => τ ≤ (#{u : BitString b | g u = h u} : ℝ))
        fun h hh => Finset.mem_biUnion.2 ⟨(restrictBlock hb P h t₀ z₀).eval,
          Finset.mem_filter.2 ⟨mem_univ _,
            (bpQuerySize_le rfl).trans ((branchCount_restrictBlock hb P h t₀ z₀).le.trans hq_le)⟩,
          Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hh).2⟩⟩).trans
        Finset.card_biUnion_le
    have hexp_eq : 2 * (ε / 2 * (2 ^ b : ℝ)) ^ 2 / (2 ^ b : ℝ) = ε ^ 2 * (2 ^ b : ℝ) / 2 := by
      have : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
      field_simp
    refine hcard_le.trans ((Finset.sum_le_sum fun g _ => by
      simpa [BitString, τ, hexp_eq] using
        BitString.card_filter_add_le_card_agree_le g (t := ε / 2 * (2 ^ b : ℝ))
          (by positivity)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by dsimp only [Pool, M]; exact_mod_cast card_bpQuerySize_le (b := b) (q := q) hb)
      (by positivity)
  have hcancel : ε / 2 ≤ M * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2)) := by
    nlinarith [hGood_card.trans hGood_upper, show (0 : ℝ) < (2 ^ (2 ^ b) : ℝ) by positivity]
  have hlog := Real.log_le_log (by positivity) hcancel
  rw [Real.log_mul (Nat.cast_pos.2 (by positivity)).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [show Real.log (2 / ε) = -Real.log (ε / 2) by rw [← Real.log_inv, inv_div]]
  linarith

/-- **Explicit `Ω(ε² N² / log² N)` average-case Andreev lower bound for deterministic branching
programs** (original): for every `b : ℕ` with `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, and `ε > 0`
satisfying `8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b`, every deterministic branching program `P`
agreeing with `andreev b m` on at least a `1 / 2 + ε` fraction of all inputs satisfies
`ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount`. -/
theorem branchCount_ge_mul_sq_div_log_sq_of_agree_andreev {b : ℕ}
    (P : BranchingProgram (Fin (2 ^ b + b * (2 ^ b / b))) Bool)
    {ε : ℝ} (hε0 : 0 < ε)
    (hregime : 8 * (Real.log (2 / ε) + (b : ℝ)) ≤ ε ^ 2 * (2 ^ b : ℝ))
    (hagree :
      (1 / 2 + ε) * (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) ≤
        (#{w : BitString (2 ^ b + b * (2 ^ b / b)) |
          P.eval w = andreev b (2 ^ b / b) w} : ℝ)) :
    ε ^ 2 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 2 / (96 * (b : ℝ) ^ 2) ≤
      (P.branchCount : ℝ) := by
  have hε1 : ε ≤ 1 / 2 := by
    have hcard_le : (#{w : BitString (2 ^ b + b * (2 ^ b / b)) |
        P.eval w = andreev b (2 ^ b / b) w} : ℝ) ≤ (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) := by
      simpa [BitString] using (Nat.cast_le (α := ℝ)).2 (Finset.card_le_univ
        {w : BitString (2 ^ b + b * (2 ^ b / b)) | P.eval w = andreev b (2 ^ b / b) w})
    have h2pos : (0 : ℝ) < (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) := by positivity
    nlinarith
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hb : 5 ≤ b := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 2 / ε := (le_div_iff₀ hε0).2 (by linarith)
    have hlog4 : (1 : ℝ) ≤ Real.log (2 / ε) :=
      (by rw [Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_gt_d9] :
        (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ))).trans (Real.log_le_log (by positivity) h4)
    have h32 : 32 * (1 + b) ≤ 2 ^ b := by
      exact_mod_cast (show (32 : ℝ) * (1 + (b : ℝ)) ≤ (2 ^ b : ℝ) by
        nlinarith [hregime, hlog4, hε2, show (0 : ℝ) < (2 ^ b : ℝ) by positivity])
    by_contra hlt
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  have hm : 1 ≤ 2 ^ b / b := Nat.div_pos (by omega) (by omega)
  set q := P.branchCount / (2 ^ b / b)
  have hN_le : ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ≤ 2 * (2 ^ b : ℝ) := by
    have := Nat.mul_div_le (2 ^ b) b
    exact_mod_cast (show 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b by omega)
  have hbm : (2 ^ b : ℝ) ≤ 2 * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ)) := by
    have := Nat.div_add_mod (2 ^ b) b
    have := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    exact_mod_cast (show 2 ^ b ≤ 2 * (b * (2 ^ b / b)) by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((2 ^ b / b : ℕ) : ℝ) := by positivity
  have hq_lower : ε ^ 2 * (2 ^ b : ℝ) / (12 * (b : ℝ)) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    by_cases hq2 : q + 2 ≤ 2 ^ b
    · have hmain := sq_mul_two_pow_le_of_agree_andreev_bp (by omega) hm P hε0 hagree
      have hlog_cap : Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
          ((b : ℝ) + 3 * (b : ℝ) * (q : ℝ)) * Real.log 2 := by
        simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using
          (Real.log_le_log (Nat.cast_pos.2 (by positivity))
            (by exact_mod_cast canonBP_bound_le_two_pow hq2 :
              (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b + 3 * b * q))).trans_eq
            (Real.log_pow 2 _)
      nlinarith [hmain, hregime, hlog_cap, Real.log_two_lt_d9,
        show (0 : ℝ) ≤ (b : ℝ) + 3 * (b : ℝ) * (q : ℝ) by positivity,
        show (0 : ℝ) ≤ ε ^ 2 * (2 ^ b : ℝ) by positivity]
    · have hq_big : (2 ^ b : ℝ) ≤ 2 * (q : ℝ) := by
        exact_mod_cast (show 2 ^ b ≤ 2 * q by omega)
      cast_nlinarith [hb, hq_big, hε2]
  calc ε ^ 2 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 2 / (96 * (b : ℝ) ^ 2)
      ≤ ε ^ 2 * (2 * (2 ^ b : ℝ)) ^ 2 / (96 * (b : ℝ) ^ 2) := by gcongr
    _ = ε ^ 2 * (2 ^ b : ℝ) * (2 ^ b : ℝ) / (24 * (b : ℝ) ^ 2) := by ring
    _ ≤ ε ^ 2 * (2 ^ b : ℝ) * (2 * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ))) / (24 * (b : ℝ) ^ 2) := by
        gcongr
    _ = (ε ^ 2 * (2 ^ b : ℝ) / (12 * (b : ℝ))) * ((2 ^ b / b : ℕ) : ℝ) := by
        field_simp
        ring
    _ ≤ (q : ℝ) * ((2 ^ b / b : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq_lower hm_pos.le
    _ ≤ (P.branchCount : ℝ) := by exact_mod_cast Nat.div_mul_le_self P.branchCount (2 ^ b / b)

-- Concrete non-vacuity check of `branchCount_ge_mul_sq_div_log_sq_of_agree_andreev` at `b = 10`,
-- `ε = 1 / 2`: the regime guard holds and the resulting query lower bound exceeds `100`.
private example :
    8 * (Real.log (2 / (1 / 2 : ℝ)) + (10 : ℝ)) ≤ (1 / 2 : ℝ) ^ 2 * (2 ^ 10 : ℝ) ∧
    (100 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * ((2 ^ 10 + 10 * (2 ^ 10 / 10) : ℕ) : ℝ) ^ 2 /
      (96 * (10 : ℝ) ^ 2) := by
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
    have h4 : (2 : ℝ) / (1 / 2) = 2 ^ (2 : ℕ) := by ring
    rw [h4, Real.log_pow]
    ring
  have hlog2 := Real.log_two_lt_d9
  have hN : ((2 ^ 10 + 10 * (2 ^ 10 / 10) : ℕ) : ℝ) = 2044 := by
    exact_mod_cast (show 2 ^ 10 + 10 * (2 ^ 10 / 10) = 2044 by decide)
  rw [hlog4, hN]
  constructor <;> linarith

end AndreevBranchingProgram

end Cslib.BranchingPrograms
