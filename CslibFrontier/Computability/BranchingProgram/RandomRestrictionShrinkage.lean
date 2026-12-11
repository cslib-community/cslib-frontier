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
import Mathlib.Tactic.NormNum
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
     (`exists_hard_function_bpQuerySize`: for `b ≥ 5`, `∃ h, 2 ^ b < 4 * b * bpQuerySize h`).
   * Under `1`-free-variable-per-block parity restriction, the surviving query count depends only on
     the block coordinate selection `t` (independent of the truth table `h` and fixed bits `z`).
     Selecting the minimum-query `t₀` gives:
     - **Universal reduction** (`bpQuerySize_mul_le_bpQuerySize_andreev`):
       `bpQuerySize h * m ≤ bpQuerySize (andreev b m)` for all `b, m : ℕ`.
     - **Worst-case bound** (`pow_two_le_mul_bpQuerySize_andreev_div`): for `b ≥ 5`,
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
  let e : PartialAssignment (Fin n) ≃ Option Bool × ({j : Fin n // j ≠ i} → Option Bool) :=
    Equiv.piSplitAt i (fun _ => Option Bool)
  have hweight : ∀ q : Option Bool × ({j : Fin n // j ≠ i} → Option Bool),
      rpWeight p (e.symm q) =
        rpCoordWeight p q.1 * ∏ j : {j : Fin n // j ≠ i}, rpCoordWeight p (q.2 j) := by
    intro ⟨a, g⟩
    unfold rpWeight
    rw [← Finset.mul_prod_erase univ (fun j => rpCoordWeight p (e.symm (a, g) j)) (mem_univ i)]
    congr 1
    · simp [e]
    · rw [← Finset.prod_coe_sort (univ.erase i) (fun j => rpCoordWeight p (e.symm (a, g) j))]
      refine Fintype.prod_equiv
        { toFun := fun x => ⟨x.val, (Finset.mem_erase.1 x.property).1⟩
          invFun := fun j => ⟨j.val, Finset.mem_erase.2 ⟨j.property, mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun x => ?_
      have hne : x.val ≠ i := (Finset.mem_erase.1 x.property).1
      exact congrArg (rpCoordWeight p) (by simp [e, hne])
  rw [← Fintype.sum_equiv e.symm
    (fun q => if e.symm q i = none then rpWeight p (e.symm q) else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have h1 : ∀ a : Option Bool,
      (∑ g : {j : Fin n // j ≠ i} → Option Bool,
        if e.symm (a, g) i = none then rpWeight p (e.symm (a, g)) else 0) =
      if a = none then p else 0 := by
    intro a
    have ha : ∀ g, e.symm (a, g) i = a := fun g => by simp [e]
    simp_rw [ha]
    split_ifs with hnone
    · subst hnone
      simp_rw [hweight, ← Finset.mul_sum]
      have hprod : ∑ g : {j : Fin n // j ≠ i} → Option Bool,
          ∏ j : {j : Fin n // j ≠ i}, rpCoordWeight p (g j) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => sum_rpCoordWeight p
      rw [hprod, mul_one]
      rfl
    · simp
  simp_rw [h1]
  rw [Fintype.sum_option]
  simp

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

/-- Counting lemma: among `ρ₀.extensions k`, the fraction of extensions leaving a given
`i ∈ ρ₀.free` free is `k / #ρ₀.free`. -/
private theorem card_filter_extensions_mem_free (ρ₀ : PartialAssignment (Fin n)) {k : ℕ}
    {i : Fin n} (hi : i ∈ ρ₀.free) :
    #((ρ₀.extensions k).filter fun ρ => i ∈ ρ.free) * #ρ₀.free = k * #(ρ₀.extensions k) := by
  have hsum_card :
      ∑ j ∈ ρ₀.free, #((ρ₀.extensions k).filter fun ρ => j ∈ ρ.free) =
        k * #(ρ₀.extensions k) := by
    calc ∑ j ∈ ρ₀.free, #((ρ₀.extensions k).filter fun ρ => j ∈ ρ.free)
        = ∑ j ∈ ρ₀.free, ∑ ρ ∈ ρ₀.extensions k, if j ∈ ρ.free then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ ρ ∈ ρ₀.extensions k, ∑ j ∈ ρ₀.free, if j ∈ ρ.free then 1 else 0 := Finset.sum_comm
      _ = ∑ _ρ ∈ ρ₀.extensions k, k := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρ
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 hext.free_subset, hcard]
      _ = k * #(ρ₀.extensions k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap_mem : ∀ {a b : Fin n}, a ∈ ρ₀.free → b ∈ ρ₀.free →
      ∀ ρ ∈ (ρ₀.extensions k).filter (fun ρ => a ∈ ρ.free),
        (ρ ∘ Equiv.swap a b : PartialAssignment (Fin n)) ∈
          (ρ₀.extensions k).filter (fun ρ => b ∈ ρ.free) := by
    intro a b ha hb ρ hρ
    rw [Finset.mem_filter, PartialAssignment.mem_extensions] at hρ ⊢
    refine ⟨⟨fun u bit hu => ?_, ?_⟩, ?_⟩
    · by_cases hua : u = a
      · subst hua
        simp [PartialAssignment.mem_free.1 ha] at hu
      · by_cases hub : u = b
        · subst hub
          simp [PartialAssignment.mem_free.1 hb] at hu
        · simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hua hub] using hρ.1.1 u bit hu
    · have hfree : PartialAssignment.free (ρ ∘ Equiv.swap a b) =
          ρ.free.map (Equiv.swap a b).toEmbedding := by
        ext u
        simp only [PartialAssignment.mem_free, Function.comp_apply, Finset.mem_map,
          Equiv.coe_toEmbedding]
        refine ⟨fun hu => ⟨Equiv.swap a b u, hu, by simp⟩, ?_⟩
        rintro ⟨v, hv, rfl⟩
        simpa using hv
      rw [hfree, Finset.card_map, hρ.1.2]
    · simp [PartialAssignment.mem_free, PartialAssignment.mem_free.1 hρ.2]
  have heq : ∀ j ∈ ρ₀.free,
      #((ρ₀.extensions k).filter fun ρ => j ∈ ρ.free) =
        #((ρ₀.extensions k).filter fun ρ => i ∈ ρ.free) := by
    intro j hj
    refine Finset.card_bij (fun ρ _ => (ρ ∘ Equiv.swap j i : PartialAssignment (Fin n)))
      (hswap_mem hj hi) ?_ ?_
    · intro ρ₁ _ ρ₂ _ h
      funext u
      simpa [Function.comp_apply] using congrFun h (Equiv.swap j i u)
    · intro ρ hρ
      refine ⟨(ρ ∘ Equiv.swap j i : PartialAssignment (Fin n)), ?_, funext fun u => by simp⟩
      simpa [Equiv.swap_comm] using hswap_mem hi hj ρ hρ
  rw [← hsum_card, Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Exact fixed-`k` uniform random-restriction shrinkage for branching programs** (pure `ℕ`,
branching-program counterpart to Subbotovskaya's formula shrinkage). -/
theorem sum_extensions_branchCount_restrict (P : BranchingProgram (Fin n) Bool)
    (ρ₀ : PartialAssignment (Fin n)) (k : ℕ) :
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
    card_filter_extensions_mem_free ρ₀ hi]
  ring

/-- Existential fixed-`k` shrinkage for `bpQuerySize`: for `k ≤ n`, some partial assignment with
`k` free bits satisfies `bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f`. -/
theorem exists_withFree_bpQuerySize_mul_le (f : BooleanFunction n) {k : ℕ} (hkn : k ≤ n) :
    ∃ ρ ∈ PartialAssignment.withFree (Fin n) k,
      bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  have hfree0 : #(PartialAssignment.empty : PartialAssignment (Fin n)).free = n := by
    simp [PartialAssignment.free]
  have hext_eq : (PartialAssignment.empty : PartialAssignment (Fin n)).extensions k =
      PartialAssignment.withFree (Fin n) k := by
    ext ρ
    simp
  have hcard_pos : 0 < #(PartialAssignment.withFree (Fin n) k) := by
    rw [← hext_eq, PartialAssignment.card_extensions, hfree0]
    exact Nat.mul_pos (Nat.choose_pos hkn) (by positivity)
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image (PartialAssignment.withFree (Fin n) k)
    (fun ρ => (P.restrict ρ).branchCount) (Finset.card_pos.1 hcard_pos)
  refine ⟨ρ, hρ, ?_⟩
  have hsum := sum_extensions_branchCount_restrict P .empty k
  rw [hext_eq, hfree0, P.branchCount_restrict .empty] at hsum
  have hfree_univ : (PartialAssignment.empty : PartialAssignment (Fin n)).free = univ := by
    ext i
    simp
  rw [hfree_univ, BranchingProgram.queriesIn, P.nodes.card_queriesIn_univ] at hsum
  have hle_sum :
      #(PartialAssignment.withFree (Fin n) k) * (P.restrict ρ).branchCount ≤
        ∑ ρ' ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ').branchCount := by
    calc _ = ∑ _ ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ).branchCount := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hmin
  have hmul :
      #(PartialAssignment.withFree (Fin n) k) * ((P.restrict ρ).branchCount * n) ≤
        #(PartialAssignment.withFree (Fin n) k) * (k * P.branchCount) := by
    calc _ = (#(PartialAssignment.withFree (Fin n) k) * (P.restrict ρ).branchCount) * n := by ring
      _ ≤ (∑ ρ' ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ').branchCount) * n :=
          Nat.mul_le_mul_right n hle_sum
      _ = k * P.branchCount * #(PartialAssignment.withFree (Fin n) k) := hsum
      _ = #(PartialAssignment.withFree (Fin n) k) * (k * P.branchCount) := by ring
  have hq' : (P.restrict ρ).branchCount * n ≤ k * P.branchCount :=
    Nat.le_of_mul_le_mul_left hmul hcard_pos
  have hbp : bpQuerySize (f ∘ ρ.fill) ≤ (P.restrict ρ).branchCount :=
    bpQuerySize_le (funext fun x => by rw [P.eval_restrict, hP]; rfl)
  calc bpQuerySize (f ∘ ρ.fill) * n ≤ (P.restrict ρ).branchCount * n := Nat.mul_le_mul_right n hbp
    _ ≤ k * P.branchCount := hq'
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
        refine P.one_le_card_queriesIn_of_essential hP (x := fun _ => false) ?_
        have hupd : ρ.fill (Function.update (fun _ : Fin n => false) i true) =
            Function.update (ρ.fill (fun _ => false)) i (!(ρ.fill (fun _ => false) i)) := by
          funext j
          by_cases hji : j = i
          · subst hji
            simp [PartialAssignment.fill_of_eq_none hnone]
          · simp [PartialAssignment.fill, Function.update_of_ne hji]
        simp only [Function.comp_apply, Bool.not_false, hupd, parity_update_not]
        cases parity n (ρ.fill fun _ => false) <;> decide
    _ = #(P.queriesIn ρ.free) := (P.card_queriesIn_eq_sum ρ.free).symm
    _ ≤ P.branchCount := P.card_queriesIn_le_branchCount ρ.free

/-- `n ≤ bpQuerySize (parity n)`. -/
theorem le_bpQuerySize_parity (n : ℕ) : n ≤ bpQuerySize (parity n) := by
  have h := card_free_le_bpQuerySize_parity_restrict (n := n) .empty
  simpa [PartialAssignment.free, Function.comp_def] using h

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
  | 0, h => by
    obtain rfl : m = 0 := Nat.le_zero.1 h
    exact s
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
for every `b ≥ 5`, there exists `h : BooleanFunction b` with `2 ^ b < 4 * b * bpQuerySize h`. -/
theorem exists_hard_function_bpQuerySize {b : ℕ} (hb : 5 ≤ b) :
    ∃ h : BooleanFunction b, 2 ^ b < 4 * b * bpQuerySize h := by
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  set q := 2 ^ b / (4 * b)
  have h4bq : 4 * b * q ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) (4 * b)
  have hq2 : q + 2 ≤ 2 ^ b := by nlinarith
  have hexp : b + 3 * b * q < 2 ^ b := by nlinarith
  have hcard : #{f : BooleanFunction b | bpQuerySize f ≤ q} < Fintype.card (BooleanFunction b) := by
    calc #{f : BooleanFunction b | bpQuerySize f ≤ q}
        ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := card_bpQuerySize_le (by omega)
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

end ShannonCounting

/-! ### Section 3: 1-Per-Block Shrinkage and Worst- and Average-Case Andreev Bounds -/

section AndreevBranchingProgram

/-- The `b`-element free variable set selecting coordinate `(j, t j)` in each block `j : Fin b`. -/
private def blockFreeSet {b m : ℕ} (t : Fin b → Fin m) : Finset (Fin (b * m)) :=
  univ.image fun j : Fin b => finProdFinEquiv (j, t j)

/-- Parity of the fixed bits `z` in block `j` outside the selected live coordinate `t j`. -/
private def blockRestParity {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m)) (j : Fin b) :
    Bool :=
  parityOn (univ.erase (t j)) (fun r : Fin m => z (finProdFinEquiv (j, r)))

/-- Parity-inverting block embedding: sets coordinate `(j, t j)` to
`x j ^^ blockRestParity t z j` and every other coordinate to `z`, so that block `j` has exact
parity `x j`. -/
private def blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) : BitString (b * m) :=
  (blockFreeSet t).piecewise
    (fun u => x (finProdFinEquiv.symm u).1 ^^ blockRestParity t z (finProdFinEquiv.symm u).1) z

private theorem mem_blockFreeSet_iff {b m : ℕ} (t : Fin b → Fin m) (u : Fin (b * m)) :
    u ∈ blockFreeSet t ↔ (finProdFinEquiv.symm u).2 = t (finProdFinEquiv.symm u).1 := by
  simp only [blockFreeSet, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨j, rfl⟩; simp,
    fun h => ⟨(finProdFinEquiv.symm u).1, by rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]⟩⟩

private theorem parity_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) (j : Fin b) :
    parity m (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) = x j := by
  rw [parity, parityOn_eq_xor_erase (mem_univ (t j))]
  have hat : blockEmbed t z x (finProdFinEquiv (j, t j)) = (x j ^^ blockRestParity t z j) := by
    have hmem : finProdFinEquiv (j, t j) ∈ blockFreeSet t := mem_image.2 ⟨j, mem_univ j, rfl⟩
    simp [blockEmbed, Finset.piecewise, hmem]
  have hrest :
      parityOn (univ.erase (t j)) (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) =
        blockRestParity t z j := by
    unfold blockRestParity
    simp only [parityOn_eq_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hnot : finProdFinEquiv (j, r) ∉ blockFreeSet t := by
      rw [mem_blockFreeSet_iff]
      simpa using ne_of_mem_erase hr
    simp [blockEmbed, Finset.piecewise, hnot]
  rw [hat, hrest, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem sum_sum_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (φ : BitString (b * m) → ℝ) :
    ∑ z : BitString (b * m), ∑ u : BitString b, φ (blockEmbed t z u) =
      2 ^ b * ∑ y : BitString (b * m), φ y := by
  have hinj : Function.Injective fun p : BitString (b * m) × BitString b =>
      (blockEmbed t p.1 p.2, fun j : Fin b => p.1 (finProdFinEquiv (j, t j))) := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain ⟨hy, hv⟩ := Prod.mk.inj h
    have hz : z = z' := funext fun i => by
      by_cases hi : i ∈ blockFreeSet t
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
        exact congrFun hv j
      · simpa [blockEmbed, Finset.piecewise_eq_of_notMem _ _ _ hi] using congrFun hy i
    subst hz
    refine Prod.ext rfl (funext fun j => ?_)
    have hfree : finProdFinEquiv (j, t j) ∈ blockFreeSet t := mem_image.2 ⟨j, mem_univ j, rfl⟩
    have hyj := congrFun hy (finProdFinEquiv (j, t j))
    simp only [blockEmbed, Finset.piecewise_eq_of_mem _ _ _ hfree, Equiv.symm_apply_apply] at hyj
    exact Bool.xor_left_inj.1 hyj
  have hbij := Finite.injective_iff_bijective.1 hinj
  calc ∑ z : BitString (b * m), ∑ u : BitString b, φ (blockEmbed t z u)
      = ∑ p : BitString (b * m) × BitString b, φ (blockEmbed t p.1 p.2) :=
        (Fintype.sum_prod_type' (fun z u => φ (blockEmbed t z u))).symm
    _ = ∑ q : BitString (b * m) × BitString b, φ q.1 :=
        Fintype.sum_bijective _ hbij _ _ fun _ => rfl
    _ = ∑ y : BitString (b * m), ∑ _v : BitString b, φ y :=
        Fintype.sum_prod_type' (fun y (_ : BitString b) => φ y)
    _ = 2 ^ b * ∑ y : BitString (b * m), φ y := by
        simp [Finset.mul_sum, BitString]

private theorem andreev_append_blockEmbed {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    andreev b m
        (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x)) =
      h x := by
  unfold andreev
  have hpar : (fun j => parity m fun r =>
      (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x))
        (andreevBlockVar b m j r)) = x := funext fun j => by
    simpa [andreevBlockVar, Fin.append] using parity_blockEmbed t z x j
  rw [hpar]
  simp [andreevTableIndex, Fin.append]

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
    (fun u => if u ∈ blockFreeSet t then none else some (z u))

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
      by_cases hu : u ∈ blockFreeSet t
      · obtain ⟨j, rfl⟩ := by simpa [blockFreeSet] using hu
        exact ⟨j, rfl⟩
      · simp [hu] at hnone
    · rintro ⟨j, hj⟩
      have hu : u = finProdFinEquiv (j, t j) := (Fin.natAdd_injective _ _ hj).symm
      subst hu
      have hmem : finProdFinEquiv (j, t j) ∈ blockFreeSet t :=
        Finset.mem_image.2 ⟨j, mem_univ j, rfl⟩
      simp [hmem]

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
    by_cases hu : u ∈ blockFreeSet t <;> simp [hu]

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
  obtain ⟨t, -, hmin⟩ := Finset.exists_min_image (univ : Finset (Fin b → Fin m))
    (blockQueryCount P) Finset.univ_nonempty
  refine ⟨t, ?_⟩
  have hle : m ^ b * blockQueryCount P t ≤ ∑ t' : Fin b → Fin m, blockQueryCount P t' := by
    calc _ = ∑ _t' : Fin b → Fin m, blockQueryCount P t := by simp [Finset.sum_const]
      _ ≤ _ := Finset.sum_le_sum fun t' _ => hmin t' (mem_univ t')
  have hmul : m ^ b * (blockQueryCount P t * m) ≤ m ^ b * P.branchCount := by
    calc _ = m * (m ^ b * blockQueryCount P t) := by ring
      _ ≤ m * ∑ t' : Fin b → Fin m, blockQueryCount P t' := Nat.mul_le_mul_left m hle
      _ ≤ m ^ b * P.branchCount := mul_sum_blockQueryCount_le P
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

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
for every `b ≥ 5` with `m = 2 ^ b / b` and `N = 2 ^ b + b * m`,
`N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`. -/
theorem pow_two_le_mul_bpQuerySize_andreev_div {b : ℕ} (hb : 5 ≤ b) :
    (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := by
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  obtain ⟨h, hh⟩ := exists_hard_function_bpQuerySize hb
  have hred := bpQuerySize_mul_le_bpQuerySize_andreev (m := 2 ^ b / b) h
  have hN : 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b := by
    have := Nat.mul_div_le (2 ^ b) b
    omega
  have hbm : 2 ^ b ≤ 2 * (b * (2 ^ b / b)) := by
    have hrem := Nat.div_add_mod (2 ^ b) b
    have hmod := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    omega
  calc (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ (2 * 2 ^ b) ^ 2 := Nat.pow_le_pow_left hN 2
    _ = 4 * (2 ^ b * 2 ^ b) := by ring
    _ ≤ 4 * (2 ^ b * (2 * (b * (2 ^ b / b)))) := by gcongr
    _ = 8 * b * (2 ^ b * (2 ^ b / b)) := by ring
    _ ≤ 8 * b * (4 * b * bpQuerySize h * (2 ^ b / b)) := by gcongr
    _ = 32 * b ^ 2 * (bpQuerySize h * (2 ^ b / b)) := by ring
    _ ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := Nat.mul_le_mul_left _ hred

/-! ### Section 4: Average-Case `Ω(ε² N² / log² N)` Andreev Lower Bound -/

/-- Exact uniformity of the block embedding for any branching program `P` and any fixed
block selection `t : Fin b → Fin m`. -/
private theorem sum_sum_agree_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) (t : Fin b → Fin m) :
    ∑ z : BitString (b * m), ∑ h : BooleanFunction b,
        (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ) =
      (2 ^ b : ℝ) * (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ) := by
  let enc : BooleanFunction b ≃ BitString (2 ^ b) :=
    (BitString.equivFin b).arrowCongr (Equiv.refl Bool)
  let e : BooleanFunction b × BitString (b * m) ≃ BitString (2 ^ b + b * m) :=
    { toFun := fun p => Fin.append (enc p.1) p.2
      invFun := fun w =>
        (enc.symm fun idx => w (Fin.castAdd (b * m) idx), fun u => w (Fin.natAdd (2 ^ b) u))
      left_inv := fun ⟨_, _⟩ => by ext x <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => funext fun i => by
        induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right] }
  rw [Finset.sum_comm]
  have hper_h (h : BooleanFunction b) :
      ∑ z : BitString (b * m),
          (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ) =
        (2 ^ b : ℝ) *
          (#{y : BitString (b * m) | P.eval (Fin.append (enc h) y) =
            andreev b m (Fin.append (enc h) y)} : ℝ) := by
    calc _ = ∑ z : BitString (b * m), ∑ u : BitString b,
            (if P.eval (Fin.append (enc h) (blockEmbed t z u)) =
                andreev b m (Fin.append (enc h) (blockEmbed t z u))
              then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [eval_restrictBlock hb P h t z u, andreev_append_blockEmbed h t z u]
          split_ifs <;> simp
      _ = (2 ^ b : ℝ) * ∑ y : BitString (b * m),
            (if P.eval (Fin.append (enc h) y) =
              andreev b m (Fin.append (enc h) y) then (1 : ℝ) else 0) :=
          sum_sum_blockEmbed t fun y =>
            if P.eval (Fin.append (enc h) y) = andreev b m (Fin.append (enc h) y)
            then (1 : ℝ) else 0
      _ = _ := by
          rw [Finset.card_filter, Nat.cast_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [hper_h, ← Finset.mul_sum]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_equiv e
    (fun p => if P.eval (e p) = andreev b m (e p) then (1 : ℝ) else 0) _
    (fun _ => by split_ifs <;> simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => by simp [e]

/-- Hoeffding tail for a fixed `b`-bit function `g`: at most an `exp (-ε² 2^b / 2)` fraction of
all truth tables `h : BooleanFunction b` agree with `g` on at least `1 / 2 + ε / 2` of inputs. -/
private theorem card_truthTables_agree_ge_le {b : ℕ} (g : BooleanFunction b) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (#{h : BooleanFunction b |
        (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} : ℝ) ≤
      2 ^ (2 ^ b) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2)) := by
  let σ : BooleanFunction b ≃ BooleanFunction b :=
    { toFun := fun h u => (h u == g u)
      invFun := fun k u => (k u == g u)
      left_inv := fun h => funext fun u => by dsimp only; cases h u <;> cases g u <;> rfl
      right_inv := fun k => funext fun u => by dsimp only; cases k u <;> cases g u <;> rfl }
  have huniv : (#(univ : Finset (BitString b)) : ℝ) = (2 ^ b : ℝ) := by simp [BitString]
  have hagree_σ (h : BooleanFunction b) :
      (#{u ∈ (univ : Finset (BitString b)) | σ h u = true} : ℝ) =
        (#{u : BitString b | g u = h u} : ℝ) := by
    congr 1
    congr 1
    ext u
    simp only [Finset.mem_filter, mem_univ, true_and, σ, Equiv.coe_fn_mk, beq_iff_eq]
    exact eq_comm
  have hbij :
      #{h : BooleanFunction b |
          (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} =
      #{k : BooleanFunction b |
          (ε / 2 * (2 ^ b : ℝ)) ≤
            (#{u ∈ (univ : Finset (BitString b)) | k u = true} : ℝ) -
              (#(univ : Finset (BitString b)) : ℝ) / 2} := by
    refine Finset.card_bij (fun h _ => σ h)
      (fun h hh => by
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [hagree_σ, huniv]
        linarith [hh.2])
      (fun _ _ _ _ h => σ.injective h)
      (fun k hk => ⟨σ.symm k, by
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨mem_univ _, ?_⟩
        have h' := hagree_σ (σ.symm k)
        rw [σ.apply_symm_apply] at h'
        linarith [hk.2, huniv, h'], σ.apply_symm_apply k⟩)
  rw [hbij]
  have hhoef := card_filter_le_card_filter_sub_half_le (univ : Finset (BitString b))
    Finset.univ_nonempty true (t := ε / 2 * (2 ^ b : ℝ)) (by positivity)
  have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hexp_eq : 2 * (ε / 2 * (2 ^ b : ℝ)) ^ 2 / (2 ^ b : ℝ) = ε ^ 2 * (2 ^ b : ℝ) / 2 := by
    field_simp
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, BitString, huniv, hexp_eq]
    using hhoef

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
  have htotal : (1 / 2 + ε) * (2 ^ (b * m) : ℝ) * (2 ^ (2 ^ b) : ℝ) * (2 ^ b : ℝ) ≤
      ∑ z : BitString (b * m), ∑ h : BooleanFunction b, ag z h := by
    rw [sum_sum_agree_restrictBlock hb P t₀]
    calc _ = (2 ^ b : ℝ) * ((1 / 2 + ε) * (2 ^ (2 ^ b + b * m) : ℝ)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hagree (by positivity)
  obtain ⟨z₀, -, hz₀_max⟩ := Finset.exists_max_image (univ : Finset (BitString (b * m)))
    (fun z => ∑ h : BooleanFunction b, ag z h) Finset.univ_nonempty
  have hz₀ : (1 / 2 + ε) * (2 ^ (2 ^ b) : ℝ) * (2 ^ b : ℝ) ≤ ∑ h : BooleanFunction b, ag z₀ h := by
    have hle : ∑ z : BitString (b * m), ∑ h : BooleanFunction b, ag z h ≤
        (2 ^ (b * m) : ℝ) * ∑ h : BooleanFunction b, ag z₀ h := by
      calc _ ≤ ∑ _z : BitString (b * m), ∑ h : BooleanFunction b, ag z₀ h :=
            Finset.sum_le_sum fun z _ => hz₀_max z (mem_univ z)
        _ = _ := by simp [Finset.sum_const, BitString]
    have h2bm : (0 : ℝ) < (2 ^ (b * m) : ℝ) := by positivity
    nlinarith
  let Good : Finset (BooleanFunction b) :=
    univ.filter fun h => (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ ag z₀ h
  have hGood_card : (ε / 2) * (2 ^ (2 ^ b) : ℝ) ≤ (#Good : ℝ) := by
    have hsplit : ∑ h : BooleanFunction b, ag z₀ h ≤
        (#Good : ℝ) * (2 ^ b : ℝ) + (2 ^ (2 ^ b) : ℝ) * ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun h => (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ ag z₀ h)]
      refine add_le_add ?_ ?_
      · calc ∑ h ∈ Good, ag z₀ h ≤ ∑ _h ∈ Good, (2 ^ b : ℝ) := Finset.sum_le_sum fun h _ => by
              have hle : #{u : BitString b | (restrictBlock hb P h t₀ z₀).eval u = h u} ≤
                  Fintype.card (BitString b) := Finset.card_le_univ _
              simpa [ag, BitString] using (Nat.cast_le (α := ℝ)).2 hle
          _ = (#Good : ℝ) * (2 ^ b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ h ∈ univ.filter (fun h => ¬ (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ ag z₀ h), ag z₀ h
            ≤ ∑ _h ∈ univ.filter (fun h => ¬ (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ ag z₀ h),
                ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) :=
              Finset.sum_le_sum fun _ hh => le_of_not_ge (Finset.mem_filter.1 hh).2
          _ ≤ ∑ _h : BooleanFunction b, ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity
          _ = (2 ^ (2 ^ b) : ℝ) * ((1 / 2 + ε / 2) * (2 ^ b : ℝ)) := by
              simp [Finset.sum_const, BooleanFunction, BitString]
    have h2b : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
    nlinarith
  let Pool : Finset (BooleanFunction b) := univ.filter fun g => bpQuerySize g ≤ q
  have hGood_sub : Good ⊆ Pool.biUnion fun g =>
      univ.filter fun h : BooleanFunction b =>
        (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ) := by
    intro h hh
    refine Finset.mem_biUnion.2
      ⟨(restrictBlock hb P h t₀ z₀).eval, Finset.mem_filter.2 ⟨mem_univ _, ?_⟩,
        Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hh).2⟩⟩
    exact (bpQuerySize_le rfl).trans ((branchCount_restrictBlock hb P h t₀ z₀).le.trans hq_le)
  set M : ℝ := (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)
  have hGood_upper :
      (#Good : ℝ) ≤ M * ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
    have hcard_le : (#Good : ℝ) ≤ ∑ g ∈ Pool,
        (#{h : BooleanFunction b |
          (1 / 2 + ε / 2) * (2 ^ b : ℝ) ≤ (#{u : BitString b | g u = h u} : ℝ)} : ℝ) := by
      exact_mod_cast (Finset.card_le_card hGood_sub).trans Finset.card_biUnion_le
    calc (#Good : ℝ) ≤ ∑ _g ∈ Pool, ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) :=
          hcard_le.trans (Finset.sum_le_sum fun g _ => card_truthTables_agree_ge_le g hε.le)
      _ = (#Pool : ℝ) * ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [M]
          exact_mod_cast card_bpQuerySize_le (b := b) (q := q) hb
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 < (q + 2) * (b * (q + 2) ^ 2) ^ q := by positivity
    exact_mod_cast this
  have h22b : (0 : ℝ) < (2 ^ (2 ^ b) : ℝ) := by positivity
  have hcancel : ε / 2 ≤ M * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2)) := by
    have := hGood_card.trans hGood_upper
    nlinarith
  have hexp_le : Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ (2 / ε) * M := by
    rw [Real.exp_neg] at hcancel
    have hpos_exp := Real.exp_pos (ε ^ 2 * (2 ^ b : ℝ) / 2)
    have h1 : (ε / 2) * Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ M := by
      simpa [mul_assoc, inv_mul_cancel₀ hpos_exp.ne'] using
        mul_le_mul_of_nonneg_right hcancel hpos_exp.le
    have h2 : Real.exp (ε ^ 2 * (2 ^ b : ℝ) / 2) ≤ M / (ε / 2) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < ε / 2)).2 (by linarith)
    exact h2.trans_eq (by field_simp)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp, Real.log_mul (by positivity) hM_pos.ne'] at hlog

/-- **Explicit `Ω(ε² N² / log² N)` average-case Andreev lower bound for deterministic branching
programs** (original): for every `b ≥ 5` with `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, and `ε > 0`
satisfying `8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b`, every deterministic branching program `P`
agreeing with `andreev b m` on at least a `1 / 2 + ε` fraction of all inputs satisfies
`ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount`. -/
theorem branchCount_ge_mul_sq_div_log_sq_of_agree_andreev {b : ℕ} (hb : 5 ≤ b)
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
      have hnat : #{w : BitString (2 ^ b + b * (2 ^ b / b)) |
          P.eval w = andreev b (2 ^ b / b) w} ≤
          Fintype.card (BitString (2 ^ b + b * (2 ^ b / b))) := Finset.card_le_univ _
      simpa [BitString] using (Nat.cast_le (α := ℝ)).2 hnat
    have h2pos : (0 : ℝ) < (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) := by positivity
    nlinarith
  have h4b : 4 * b < 2 ^ b := four_mul_lt_two_pow hb
  have hm : 1 ≤ 2 ^ b / b := Nat.div_pos (by omega) (by omega)
  set q := P.branchCount / (2 ^ b / b)
  have hN_le : ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ≤ 2 * (2 ^ b : ℝ) := by
    have hmul := Nat.mul_div_le (2 ^ b) b
    exact_mod_cast (show 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b by omega)
  have hbm : (2 ^ b : ℝ) ≤ 2 * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ)) := by
    have hdiv := Nat.div_add_mod (2 ^ b) b
    have hmod := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    exact_mod_cast (show 2 ^ b ≤ 2 * (b * (2 ^ b / b)) by omega)
  have hq_mul : (q : ℝ) * ((2 ^ b / b : ℕ) : ℝ) ≤ (P.branchCount : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self P.branchCount (2 ^ b / b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((2 ^ b / b : ℕ) : ℝ) := by positivity
  have hq_lower : ε ^ 2 * (2 ^ b : ℝ) / (12 * (b : ℝ)) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    by_cases hq2 : q + 2 ≤ 2 ^ b
    · have hmain := sq_mul_two_pow_le_of_agree_andreev_bp (by omega) hm P hε0 hagree
      have hcap : ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (b + 3 * b * q) := by
        exact_mod_cast canonBP_bound_le_two_pow hq2
      have hpos : (0 : ℝ) < (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ) := by
        have : 0 < (q + 2) * (b * (q + 2) ^ 2) ^ q := by positivity
        exact_mod_cast this
      have hlog_cap : Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
          ((b : ℝ) + 3 * (b : ℝ) * (q : ℝ)) * Real.log 2 := by
        have h1 := (Real.log_le_log hpos hcap).trans_eq (Real.log_pow 2 _)
        simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using h1
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlog_bound : Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
          (b : ℝ) + 3 * (b : ℝ) * (q : ℝ) := by
        have hbq_nn : (0 : ℝ) ≤ (b : ℝ) + 3 * (b : ℝ) * (q : ℝ) := by positivity
        nlinarith [hlog_cap, hlog2_le, hbq_nn]
      have hcomb : ε ^ 2 * (2 ^ b : ℝ) / 2 ≤
          Real.log (2 / ε) + ((b : ℝ) + 3 * (b : ℝ) * (q : ℝ)) :=
        hmain.trans (add_le_add le_rfl hlog_bound)
      have hcomm : (q : ℝ) * (12 * (b : ℝ)) = 4 * (3 * (b : ℝ) * (q : ℝ)) := by ring
      have hpos_rhs : (0 : ℝ) ≤ ε ^ 2 * (2 ^ b : ℝ) := by positivity
      linarith only [hcomb, hregime, hcomm, hpos_rhs]
    · have hq_big : (2 ^ b : ℝ) ≤ 2 * (q : ℝ) := by
        exact_mod_cast (show 2 ^ b ≤ 2 * q by omega)
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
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
    _ ≤ (P.branchCount : ℝ) := hq_mul

end AndreevBranchingProgram

end Cslib.BranchingPrograms
