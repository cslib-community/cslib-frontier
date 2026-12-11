/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.BranchingProgram.Nechiporuk
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCircuitCounting
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.SqrtLog.Shifted
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nečiporuk lower bounds, width-`w` / `k`-pass `#BP-SAT`, and `E^NP` transfer corollaries

This module develops four unconditional branching-program results and one Williams-pipeline `E^NP`
transfer corollary family on the canonical `Cslib.BranchingPrograms` (`BranchingProgram`,
`MonoidProgram`) and `Turing.MultiTapeTM` models:

1. **Nečiporuk's theorem for finite-monoid programs** (`card_subfunctions_le_pow_monoidProgram`,
   `mul_le_length_monoidProgram_elementDistinctness`): fixing all inputs outside a variable block
   `B` collapses the `ℓ_B + 1` maximal outside instruction runs into a tuple in `M ^ (ℓ_B + 1)`,
   yielding `m * (m - 1) * t ≤ ⌈log₂ |M|⌉ * (P.toList.length + m)` on `elementDistinctness` (an
   `Ω(n² / log n)` length lower bound for Barrington `Perm (Fin 5)` and `SL₂(𝔽₄)` programs).
2. **Nečiporuk's `Ω(n² / log² n)` theorem for general deterministic `BranchingProgram`s**
   (`card_subfunctions_le_pow_branchingProgram`,
   `mul_le_size_mul_clog_branchingProgram_elementDistinctness`, [Nechiporuk1966],
   [Jukna, Theorem 15.1][Jukna2012]): collapsing outside-`B` paths yields at most
   `(s_B + 2) ^ (2 * s_B + 1)` subfunctions on a block queried by `s_B` nodes, giving
   `m * (m - 1) * t ≤ (2 * P.size + m) * ⌈log₂ (P.size + 2)⌉` on `elementDistinctness`.
3. **Canonical `WidthBPInstance` (`enc_structure`) and native `MultiTapeTM` polynomial-space exact
   `#SAT`** (`compileWidthBP`, `exists_widthBP_sharpSatCounter`): closed-form De Morgan circuit
   compilation with `O(w * ⌈log₂(w + 2)⌉ * (L + 1))` gates feeds directly into
   `ContractionCounting.exists_booleanCircuitSatCounter` [OpenAI2026ETH].
4. **Multi-pass (`k`-pass) ordered width-`w` branching programs**
   (`exists_kPassOBDD_polyTime_sharpSatCounter`, `two_pow_le_width_pow_of_kPassOrdered_dotProduct`):
   a native `MultiTapeTM` polynomial-time exact `#SAT` counter for every fixed pass count `k` and
   width bound `w`, paired with an unconditional `2 ^ m ≤ (max 1 P.width) ^ (2 * k)` width lower
   bound on `BitString.dotProduct` via Lindsey's lemma (`card_mul_le_two_pow_of_dotProduct_eq`).
5. **`E^NP` all-width transfer corollaries (dominated by Part 1)**
   (`exists_mem_ENP_frequently_widthBP_length_gt`,
   `exists_mem_ENP_frequently_end_program_length_gt`,
   `exists_mem_ENP_frequently_end_computes_length_gt`): transferring
   `Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` via `compileWidthBP`
   gives `L ∈ ENP encBits` with `w * ⌈log₂ w⌉ * (length + 1) > ε * N * √(log₂ N)` infinitely often
   for all widths `w ≥ 2` [Williams2010], [Williams2014]. These corollaries follow internally from
   `ContractionCounting.exists_circuitSatCounter_sizeBudget` /
   `ContractionCounting.exists_modelCounter` (implementing the `¬ETH` fast contraction-counting
   algorithm of the non-peer-reviewed manuscript [OpenAI2026ETH]), and as lower bounds are strictly
   dominated by Part 1's root-free elementary Nečiporuk bound
   `mul_le_length_monoidProgram_elementDistinctness` (which yields a quadratic-order bound on
   `elementDistinctness` in `P` for every `Function.End (Fin w)`); they are retained solely for the
   `E^NP`-transfer pipeline.

## Main definitions

* `Cslib.BranchingPrograms.WidthBPStep`, `Cslib.BranchingPrograms.encWidthBPStep`,
  `Cslib.BranchingPrograms.WidthBPInstance`, `Cslib.BranchingPrograms.encWidthBPInstance`:
  canonical encoded layered width-`w` branching programs (`numInputs` and `width` in unary).
* `Cslib.BranchingPrograms.WidthBPInstance.eval`, `WidthBPInstance.satCount`,
  `WidthBPInstance.ofMonoidProgram`: total evaluation, exact `#SAT` count, and faithful bridge from
  single-start-state `MonoidProgram`s over `Function.End (Fin w)`.
* `Cslib.BranchingPrograms.splitPasses`, `WidthBPInstance.IsKPassOrdered`: greedy non-decreasing
  pass decomposition and `k`-pass orderedness predicate.
* `Cslib.BranchingPrograms.compileWidthBP`: polynomial-time De Morgan circuit compiler of size
  `O(w * ⌈log₂(w + 2)⌉ * (L + 1))`.

## Main results

* `Cslib.BranchingPrograms.card_subfunctions_le_pow_monoidProgram`,
  `Cslib.BranchingPrograms.mul_le_length_monoidProgram_elementDistinctness`: Nečiporuk lower bound
  for finite-monoid programs.
* `Cslib.BranchingPrograms.card_subfunctions_le_pow_branchingProgram`,
  `Cslib.BranchingPrograms.sum_clog_card_subfunctions_le_detBP`,
  `Cslib.BranchingPrograms.mul_le_size_mul_clog_branchingProgram_elementDistinctness`: Nečiporuk
  `Ω(n² / log² n)` lower bound for general deterministic branching programs.
* `Cslib.BranchingPrograms.exists_widthBP_sharpSatCounter`: native `MultiTapeTM` polynomial-space
  exact `#SAT` for width-`w` branching programs.
* `Cslib.BranchingPrograms.exists_kPassOBDD_polyTime_sharpSatCounter`: native `MultiTapeTM`
  polynomial-time exact `#SAT` for `k`-pass ordered width-`w` branching programs.
* `Cslib.BranchingPrograms.two_pow_le_width_pow_of_kPassOrdered_dotProduct`: exponential
  `2 ^ (m / (2 * k))` width lower bound for `k`-pass ordered programs computing `dotProduct`.
* `Cslib.BranchingPrograms.exists_mem_ENP_frequently_widthBP_length_gt`,
  `Cslib.BranchingPrograms.exists_mem_ENP_frequently_end_program_length_gt`,
  `Cslib.BranchingPrograms.exists_mem_ENP_frequently_end_computes_length_gt`: `E^NP`-transfer
  corollaries of `compileWidthBP` and `exists_mem_ENP_frequently_lt_circuitComplexity` (following
  from `ContractionCounting.exists_circuitSatCounter_sizeBudget` /
  `ContractionCounting.exists_modelCounter` in the non-peer-reviewed manuscript [OpenAI2026ETH],
  and strictly dominated as lower bounds by Part 1's root-free elementary `elementDistinctness`
  bound `mul_le_length_monoidProgram_elementDistinctness`).

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of
  NC¹*][BarringtonTherien1988]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Theorem 15.1][Jukna2012]
* [E. I. Nechiporuk, *On a Boolean function*][Nechiporuk1966]
* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (non-peer-reviewed manuscript)
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
* [R. Williams, *Non-uniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Filter

/-! ### Part 1: Nečiporuk's theorem for finite-monoid programs (`Ω(n² / log n)`) -/

section MonoidNechiporuk

private def outsideSegs {n : ℕ} {M : Type*} [Monoid M] (B : Finset (Fin n)) (z : BitString n) :
    List (Instruction (Fin n) Bool M) → M × List M
  | [] => (1, [])
  | I :: l =>
    let p := outsideSegs B z l
    if I.var ∈ B then (1, p.1 :: p.2) else (I.eval z * p.1, p.2)

private theorem length_outsideSegs {n : ℕ} {M : Type*} [Monoid M] (B : Finset (Fin n))
    (z : BitString n) (l : List (Instruction (Fin n) Bool M)) :
    (outsideSegs B z l).2.length = l.countP fun I => decide (I.var ∈ B) := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    simp only [outsideSegs, List.countP_cons]
    by_cases hI : I.var ∈ B
    · simp only [hI, ↓reduceIte, decide_true, List.length_cons, ih]
    · simp only [hI, ↓reduceIte, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]

private def evalWithSegs {n : ℕ} {M : Type*} [Monoid M] (B : Finset (Fin n)) (x : BitString n) :
    List (Instruction (Fin n) Bool M) → M × List M → M
  | [], (m₀, _) => m₀
  | I :: l, (m₀, ms) =>
    if I.var ∈ B then
      match ms with
      | [] => m₀ * I.eval x
      | m₁ :: ms' => m₀ * I.eval x * evalWithSegs B x l (m₁, ms')
    else
      evalWithSegs B x l (m₀, ms)

private theorem evalWithSegs_mul_left {n : ℕ} {M : Type*} [Monoid M] (B : Finset (Fin n))
    (x : BitString n) (l : List (Instruction (Fin n) Bool M)) (g m₀ : M) (ms : List M) :
    evalWithSegs B x l (g * m₀, ms) = g * evalWithSegs B x l (m₀, ms) := by
  induction l generalizing m₀ ms with
  | nil => rfl
  | cons I l ih =>
    simp only [evalWithSegs]
    split_ifs with hI
    · cases ms with
      | nil => exact mul_assoc g m₀ (I.eval x)
      | cons m₁ ms' => dsimp only; rw [mul_assoc g m₀ (I.eval x), mul_assoc g]
    · exact ih m₀ ms

private theorem evalWithSegs_outsideSegs {n : ℕ} {M : Type*} [Monoid M] (B : Finset (Fin n))
    (x z : BitString n) (l : List (Instruction (Fin n) Bool M)) :
    evalWithSegs B x l (outsideSegs B z l) = (l.map (·.eval (B.piecewise x z))).prod := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    simp only [outsideSegs, evalWithSegs, List.map_cons, List.prod_cons]
    by_cases hI : I.var ∈ B
    · simp only [hI, ↓reduceIte, one_mul]
      rw [ih]
      have hev : I.eval (B.piecewise x z) = I.eval x := by
        simp only [Instruction.eval, Finset.piecewise_eq_of_mem _ _ _ hI]
      rw [hev]
    · simp only [hI, ↓reduceIte]
      rw [evalWithSegs_mul_left, ih]
      have hev : I.eval (B.piecewise x z) = I.eval z := by
        simp only [Instruction.eval, Finset.piecewise_eq_of_notMem _ _ _ hI]
      rw [hev]

/-- **Nečiporuk's lemma for finite-monoid programs**: if `P : MonoidProgram (Fin n) Bool M`
decides `f` over a finite monoid `M`, then on any variable block `B` queried by `ℓ_B` instructions
of `P`, `#(BitString.subfunctions f B) ≤ |M| ^ (ℓ_B + 1)`. -/
theorem card_subfunctions_le_pow_monoidProgram {n : ℕ} {M : Type*} [Monoid M] [Fintype M]
    (P : MonoidProgram (Fin n) Bool M) {S : Set M} {f : BooleanFunction n}
    (hP : P.Decides S f) (B : Finset (Fin n)) :
    #(BitString.subfunctions f B) ≤
      Fintype.card M ^ ((P.toList.countP fun I => decide (I.var ∈ B)) + 1) := by
  classical
  let ℓ := P.toList.countP fun I => decide (I.var ∈ B)
  let tup : BitString n → (Fin (ℓ + 1) → M) := fun z i =>
    let p := outsideSegs B z P.toList
    Fin.cases p.1 (fun j => p.2[j.val]'(j.isLt.trans_eq (length_outsideSegs B z P.toList).symm)) i
  let decode : (Fin (ℓ + 1) → M) → BooleanFunction n := fun t x =>
    let segs : M × List M := (t 0, List.ofFn fun j : Fin ℓ => t j.succ)
    decide (evalWithSegs B x P.toList segs ∈ S)
  have hdecode (z : BitString n) :
      decode (tup z) = fun x => f (B.piecewise x z) := by
    funext x
    have hsegs :
        (tup z 0, List.ofFn fun j : Fin ℓ => tup z j.succ) = outsideSegs B z P.toList := by
      refine Prod.ext rfl ?_
      refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
      · rw [List.length_ofFn, length_outsideSegs]
      · simp only [List.getElem_ofFn, tup, Fin.cases_succ]
    simp only [decode, hsegs, evalWithSegs_outsideSegs, ← MonoidProgram.eval_eq_prod]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hP]
  have hsub : BitString.subfunctions f B ⊆ univ.image decode := by
    intro g hg
    obtain ⟨z, rfl⟩ := BitString.mem_subfunctions.1 hg
    exact mem_image.2 ⟨tup z, mem_univ _, hdecode z⟩
  calc #(BitString.subfunctions f B)
      ≤ #(univ.image decode) := card_le_card hsub
    _ ≤ #(univ : Finset (Fin (ℓ + 1) → M)) := card_image_le
    _ = Fintype.card M ^ (ℓ + 1) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]

private theorem sum_countP_disjoint {α ι : Type*} [DecidableEq α] (l : List α) (s : Finset ι)
    {Y : ι → Finset α} (hY : (s : Set ι).PairwiseDisjoint Y) :
    ∑ i ∈ s, l.countP (fun a => decide (a ∈ Y i)) ≤ l.length := by
  induction l with
  | nil => simp only [List.countP_nil, sum_const_zero, List.length_nil, le_rfl]
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsum :
        ∑ i ∈ s, (l.countP (fun x => decide (x ∈ Y i)) + if decide (a ∈ Y i) then 1 else 0) =
          (∑ i ∈ s, l.countP (fun x => decide (x ∈ Y i))) +
            ∑ i ∈ s, if a ∈ Y i then 1 else 0 := by
      rw [sum_add_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by simp only [decide_eq_true_eq]
    have hhit : (∑ i ∈ s, if a ∈ Y i then 1 else 0) ≤ 1 := by
      rw [← card_filter]
      refine card_le_one.2 fun i hi j hj => ?_
      by_contra hij
      have hdisj := hY (mem_filter.1 hi).1 (mem_filter.1 hj).1 hij
      exact Finset.disjoint_left.1 hdisj (mem_filter.1 hi).2 (mem_filter.1 hj).2
    rw [hsum]
    exact Nat.add_le_add ih hhit

/-- **Unconditional `Ω(n² / log n)` finite-monoid / Barrington length lower bound on Element
Distinctness**: for `m ≤ 2 ^ t` and any finite monoid `M`, every program over `M` deciding
`elementDistinctness m (t + t)` satisfies
`m * (m - 1) * t ≤ Nat.clog 2 (Fintype.card M) * (P.toList.length + m)`.
At `t = ⌈log₂ m⌉` (`n = 2 m ⌈log₂ m⌉`) and `M = Equiv.Perm (Fin 5)` (`⌈log₂ 120⌉ = 7`), this gives
length `≥ m * (m - 1) * ⌈log₂ m⌉ / 7 - m = Ω(n² / log₂ n)`. -/
theorem mul_le_length_monoidProgram_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    {M : Type*} [Monoid M] [Fintype M] (P : MonoidProgram (Fin (m * (t + t))) Bool M)
    {S : Set M} (hP : P.Decides S (elementDistinctness m (t + t))) :
    m * (m - 1) * t ≤ Nat.clog 2 (Fintype.card M) * (P.toList.length + m) := by
  let c := Nat.clog 2 (Fintype.card M)
  have hblk (j : Fin m) :
      t * (m - 1) ≤ c * ((P.toList.countP fun I => decide (I.var ∈ blockBits (t + t) j)) + 1) := by
    have h1 := two_pow_le_card_subfunctions_elementDistinctness hm j
    have h2 := card_subfunctions_le_pow_monoidProgram P hP (blockBits (t + t) j)
    have h3 : Fintype.card M ≤ 2 ^ c := Nat.le_pow_clog one_lt_two _
    have hpow : 2 ^ (t * (m - 1)) ≤
        2 ^ (c * ((P.toList.countP fun I => decide (I.var ∈ blockBits (t + t) j)) + 1)) := by
      let ℓ := P.toList.countP fun I => decide (I.var ∈ blockBits (t + t) j)
      calc 2 ^ (t * (m - 1))
          ≤ Fintype.card M ^ (ℓ + 1) := h1.trans h2
        _ ≤ (2 ^ c) ^ (ℓ + 1) := Nat.pow_le_pow_left h3 _
        _ = 2 ^ (c * (ℓ + 1)) := (pow_mul 2 c _).symm
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 hpow
  have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (blockBits (t + t)) :=
    pairwiseDisjoint_blockBits (t + t)
  have hsum_len :
      ∑ j : Fin m, P.toList.countP (fun I => decide (I.var ∈ blockBits (t + t) j)) ≤
        P.toList.length := by
    have h := sum_countP_disjoint (P.toList.map Instruction.var) univ hdisj
    rw [List.length_map] at h
    simpa only [List.countP_map, Function.comp_def] using h
  calc m * (m - 1) * t
      = ∑ _j : Fin m, t * (m - 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ ∑ j : Fin m,
          c * ((P.toList.countP fun I => decide (I.var ∈ blockBits (t + t) j)) + 1) :=
        sum_le_sum fun j _ => hblk j
    _ = c * ((∑ j : Fin m, P.toList.countP fun I => decide (I.var ∈ blockBits (t + t) j)) + m) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]
    _ ≤ c * (P.toList.length + m) := Nat.mul_le_mul_left c (Nat.add_le_add_right hsum_len m)

end MonoidNechiporuk

/-! ### Part 2: Nečiporuk's `Ω(n² / log² n)` bound for general deterministic `BranchingProgram`s -/

section BranchingProgramNechiporuk

private theorem last_notMem_map_castSucc {k : ℕ} (s : Finset (Fin k)) :
    Fin.last k ∉ s.map Fin.castSuccEmb := by
  intro h
  obtain ⟨u, -, hu⟩ := Finset.mem_map.1 h
  exact Fin.castSucc_ne_last u hu

private theorem disjoint_queriesIn {ι α : Type*} [DecidableEq ι] {B₁ B₂ : Finset ι}
    (hdisj : Disjoint B₁ B₂) :
    ∀ {k : ℕ} (N : BranchingProgram.Nodes ι α k),
      Disjoint (N.queriesIn B₁) (N.queriesIn B₂)
  | _, .empty => by
    simp only [BranchingProgram.Nodes.queriesIn_empty, Finset.disjoint_empty_left]
  | _ + 1, .node N step => by
    have ih := disjoint_queriesIn hdisj N
    have hmap : Disjoint ((N.queriesIn B₁).map Fin.castSuccEmb)
        ((N.queriesIn B₂).map Fin.castSuccEmb) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.1 hv₁
      obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_map.1 hv₂
      have hEq : u₁ = u₂ := Fin.castSuccEmb.injective heq.symm
      exact Finset.disjoint_left.1 ih hu₁ (hEq ▸ hu₂)
    cases step with
    | sink _ => exact hmap
    | branch i _ =>
      rw [BranchingProgram.Nodes.queriesIn_node_branch,
        BranchingProgram.Nodes.queriesIn_node_branch]
      by_cases h1 : i ∈ B₁
      · have h2 : i ∉ B₂ := Finset.disjoint_left.1 hdisj h1
        simp only [h1, h2, ↓reduceIte, Finset.disjoint_insert_left]
        exact ⟨last_notMem_map_castSucc _, hmap⟩
      · by_cases h2 : i ∈ B₂
        · simp only [h1, h2, ↓reduceIte, Finset.disjoint_insert_right]
          exact ⟨last_notMem_map_castSucc _, hmap⟩
        · simp only [h1, h2, ↓reduceIte]
          exact hmap

private theorem queriesIn_eq_biUnion_singleton {ι α : Type*} [DecidableEq ι] (B : Finset ι) :
    ∀ {k : ℕ} (N : BranchingProgram.Nodes ι α k),
      N.queriesIn B = B.biUnion fun i => N.queriesIn {i}
  | _, .empty => by
    ext v
    simp only [BranchingProgram.Nodes.queriesIn_empty, Finset.notMem_empty, Finset.mem_biUnion,
      and_false, exists_false]
  | k + 1, .node N step => by
    have ih := queriesIn_eq_biUnion_singleton B N
    cases step with
    | sink _ =>
      ext v
      simp only [BranchingProgram.Nodes.queriesIn_node_sink, Finset.mem_map, Finset.mem_biUnion, ih]
      exact ⟨fun ⟨u, ⟨i, hi, hu⟩, hEq⟩ => ⟨i, hi, u, hu, hEq⟩,
        fun ⟨i, hi, u, hu, hEq⟩ => ⟨u, ⟨i, hi, hu⟩, hEq⟩⟩
    | branch j _ =>
      ext v
      induction v using Fin.lastCases with
      | last =>
        simp only [BranchingProgram.Nodes.queriesIn_node_branch, Finset.mem_biUnion]
        constructor
        · intro hv
          by_cases hj : j ∈ B
          · refine ⟨j, hj, ?_⟩
            simp only [Finset.mem_singleton, ↓reduceIte, Finset.mem_insert_self]
          · simp only [hj, ↓reduceIte] at hv
            exact (last_notMem_map_castSucc _ hv).elim
        · rintro ⟨i, hi, hv⟩
          by_cases hji : j = i
          · subst hji
            simp only [hi, ↓reduceIte, Finset.mem_insert_self]
          · simp only [Finset.mem_singleton, hji, ↓reduceIte] at hv
            exact (last_notMem_map_castSucc _ hv).elim
      | cast u =>
        have hne : u.castSucc ≠ Fin.last k := Fin.castSucc_ne_last u
        simp only [BranchingProgram.Nodes.queriesIn_node_branch, Finset.mem_biUnion]
        have hmem_map (S : Finset ι) :
            u.castSucc ∈ (if j ∈ S then insert (Fin.last k) ((N.queriesIn S).map Fin.castSuccEmb)
              else (N.queriesIn S).map Fin.castSuccEmb) ↔ u ∈ N.queriesIn S := by
          split_ifs
          · simp only [Finset.mem_insert, hne, false_or, Finset.mem_map]
            exact ⟨fun ⟨w, hw, hEq⟩ => Fin.castSuccEmb.injective hEq ▸ hw,
              fun hu => ⟨u, hu, rfl⟩⟩
          · simp only [Finset.mem_map]
            exact ⟨fun ⟨w, hw, hEq⟩ => Fin.castSuccEmb.injective hEq ▸ hw,
              fun hu => ⟨u, hu, rfl⟩⟩
        rw [hmem_map B, ih, Finset.mem_biUnion]
        exact ⟨fun ⟨i, hi, hu⟩ => ⟨i, hi, (hmem_map {i}).2 hu⟩,
          fun ⟨i, hi, hu⟩ => ⟨i, hi, (hmem_map {i}).1 hu⟩⟩

/-- The set of nodes of `P` that query a variable in `B`. -/
abbrev BranchingProgram.queryNodesIn {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B : Finset (Fin n)) : Finset (Fin P.size) :=
  P.nodes.queriesIn B

/-- Disjoint variable blocks have disjoint query-node sets in any deterministic branching
program `P`. -/
theorem BranchingProgram.disjoint_queryNodesIn {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    {B₁ B₂ : Finset (Fin n)} (hdisj : Disjoint B₁ B₂) :
    Disjoint (P.queryNodesIn B₁) (P.queryNodesIn B₂) :=
  disjoint_queriesIn hdisj P.nodes

/-- Disjoint variable blocks partition the query nodes of `P`:
`∑ j ∈ s, #(P.queryNodesIn (B j)) ≤ P.size`. -/
theorem BranchingProgram.sum_card_queryNodesIn_le_size {n : ℕ} {ι : Type*}
    {s : Finset ι} {B : ι → Finset (Fin n)} (hdisj : (s : Set ι).PairwiseDisjoint B)
    (P : BranchingProgram (Fin n) Bool) :
    ∑ j ∈ s, #(P.queryNodesIn (B j)) ≤ P.size :=
  BranchingProgram.Nodes.sum_card_queriesIn_le hdisj P.nodes

/-- The number of query nodes of `P` in `B` is the sum of its single-variable query counts over
`B`. -/
theorem BranchingProgram.card_queryNodesIn_eq_sum_singleton {n : ℕ}
    (P : BranchingProgram (Fin n) Bool) (B : Finset (Fin n)) :
    #(P.queryNodesIn B) = ∑ i ∈ B, #(P.queryNodesIn {i}) := by
  rw [BranchingProgram.queryNodesIn, queriesIn_eq_biUnion_singleton B P.nodes,
    card_biUnion fun _ _ _ _ hne => P.disjoint_queryNodesIn (Finset.disjoint_singleton.2 hne)]

/-- Appending a node to a nonempty sequence adds `1` to `#(queryNodesIn B)` iff the new node
queries a variable in `B`. -/
theorem BranchingProgram.card_queryNodesIn_node {n k : ℕ}
    (N : BranchingProgram.Nodes (Fin n) Bool (k + 1))
    (step : BranchingProgram.Step (Fin n) Bool (Fin (k + 1)))
    (s : Fin (k + 2)) (s' : Fin (k + 1)) (B : Finset (Fin n)) :
    #((BranchingProgram.mk (N.node step) s).queryNodesIn B) =
      #((BranchingProgram.mk N s').queryNodesIn B) +
        match step with | .sink _ => 0 | .branch i _ => if i ∈ B then 1 else 0 := by
  cases step with
  | sink _ =>
    simp only [BranchingProgram.queryNodesIn, BranchingProgram.Nodes.queriesIn_node_sink,
      Finset.card_map, Nat.add_zero]
  | branch i _ =>
    simp only [BranchingProgram.queryNodesIn, BranchingProgram.Nodes.queriesIn_node_branch]
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte,
        Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map]
    · simp only [hi, ↓reduceIte, Finset.card_map, Nat.add_zero]

/-- Base case of `card_queryNodesIn_node` on a single-node branching program. -/
theorem BranchingProgram.card_queryNodesIn_node_empty {n : ℕ}
    (step : BranchingProgram.Step (Fin n) Bool (Fin 0)) (s : Fin 1) (B : Finset (Fin n)) :
    #((BranchingProgram.mk (.node .empty step) s).queryNodesIn B) =
      match step with | .sink _ => 0 | .branch i _ => if i ∈ B then 1 else 0 := by
  cases step with
  | sink _ =>
    simp only [BranchingProgram.queryNodesIn, BranchingProgram.Nodes.queriesIn_node_sink,
      BranchingProgram.Nodes.queriesIn_empty, Finset.map_empty, Finset.card_empty]
  | branch i _ =>
    simp only [BranchingProgram.queryNodesIn, BranchingProgram.Nodes.queriesIn_node_branch,
      BranchingProgram.Nodes.queriesIn_empty, Finset.map_empty]
    by_cases hi : i ∈ B <;> simp [hi]

/-- **Nečiporuk's lemma for general deterministic `BranchingProgram`s** ([Nechiporuk1966],
[Jukna, Theorem 15.1][Jukna2012]): on any variable block `B` queried by `s_B` nodes of `P`,
`#(BitString.subfunctions P.eval B) ≤ (s_B + 2) ^ (2 * s_B + 1)`. -/
theorem card_subfunctions_le_pow_branchingProgram {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B : Finset (Fin n)) :
    #(BitString.subfunctions P.eval B) ≤
      (#(P.queryNodesIn B) + 2) ^ (2 * #(P.queryNodesIn B) + 1) :=
  card_subfunctions_le_of_branchingProgram P B

/-- **Nečiporuk's bound over disjoint blocks for deterministic `BranchingProgram`s**
([Nechiporuk1966], [Jukna, Theorem 15.1][Jukna2012]): for any family of pairwise-disjoint blocks
`B : ι → Finset (Fin n)`,
`∑ j ∈ s, ⌈log₂ #subfunctions(P.eval, B j)⌉ ≤ (2 * P.size + #s) * ⌈log₂ (P.size + 2)⌉`. -/
theorem sum_clog_card_subfunctions_le_detBP {n : ℕ} {ι : Type*}
    {s : Finset ι} {B : ι → Finset (Fin n)} (hdisj : (s : Set ι).PairwiseDisjoint B)
    (P : BranchingProgram (Fin n) Bool) :
    ∑ j ∈ s, Nat.clog 2 #(BitString.subfunctions P.eval (B j)) ≤
      (2 * P.size + #s) * Nat.clog 2 (P.size + 2) := by
  let c := Nat.clog 2 (P.size + 2)
  have hblk (j : ι) :
      Nat.clog 2 #(BitString.subfunctions P.eval (B j)) ≤
        (2 * #(P.queryNodesIn (B j)) + 1) * c := by
    have hle : #(P.queryNodesIn (B j)) + 2 ≤ 2 ^ c :=
      (Nat.add_le_add_right
        ((card_le_univ _).trans_eq (Fintype.card_fin P.size)) 2).trans
        (Nat.le_pow_clog one_lt_two _)
    refine Nat.clog_le_of_le_pow ?_
    calc #(BitString.subfunctions P.eval (B j))
        ≤ (#(P.queryNodesIn (B j)) + 2) ^ (2 * #(P.queryNodesIn (B j)) + 1) :=
            card_subfunctions_le_pow_branchingProgram P (B j)
      _ ≤ (2 ^ c) ^ (2 * #(P.queryNodesIn (B j)) + 1) := Nat.pow_le_pow_left hle _
      _ = 2 ^ ((2 * #(P.queryNodesIn (B j)) + 1) * c) := by rw [← pow_mul, mul_comm]
  have hsum_nodes := P.sum_card_queryNodesIn_le_size hdisj
  calc ∑ j ∈ s, Nat.clog 2 #(BitString.subfunctions P.eval (B j))
      ≤ ∑ j ∈ s, (2 * #(P.queryNodesIn (B j)) + 1) * c := sum_le_sum fun j _ => hblk j
    _ = (2 * (∑ j ∈ s, #(P.queryNodesIn (B j))) + #s) * c := by
        rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
    _ ≤ (2 * P.size + #s) * c :=
        Nat.mul_le_mul_right c (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsum_nodes) _)

/-- **Nečiporuk's `Ω(n² / log² n)` size lower bound for general deterministic `BranchingProgram`s**
([Nechiporuk1966], [Jukna, Theorem 15.1][Jukna2012]): for `m ≤ 2 ^ t`, every deterministic
branching program computing `elementDistinctness m (t + t)` satisfies
`m * (m - 1) * t ≤ (2 * P.size + m) * Nat.clog 2 (P.size + 2)`. -/
theorem mul_le_size_mul_clog_branchingProgram_elementDistinctness {m t : ℕ} (hm : m ≤ 2 ^ t)
    (P : BranchingProgram (Fin (m * (t + t))) Bool)
    (hP : ∀ x, P.eval x = elementDistinctness m (t + t) x) :
    m * (m - 1) * t ≤ (2 * P.size + m) * Nat.clog 2 (P.size + 2) := by
  have heq : P.eval = elementDistinctness m (t + t) := funext hP
  have hsum := sum_clog_card_subfunctions_le_detBP (s := univ)
    (pairwiseDisjoint_blockBits (t + t) (m := m)) P
  rw [heq, card_univ, Fintype.card_fin] at hsum
  calc m * (m - 1) * t
      = ∑ _j : Fin m, t * (m - 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ ∑ j : Fin m, Nat.clog 2 #(BitString.subfunctions (elementDistinctness m (t + t))
          (blockBits (t + t) j)) :=
        sum_le_sum fun j _ =>
          (Nat.clog_pow 2 (t * (m - 1)) one_lt_two).symm.trans_le
            (Nat.clog_mono_right 2 (two_pow_le_card_subfunctions_elementDistinctness hm j))
    _ ≤ (2 * P.size + m) * Nat.clog 2 (P.size + 2) := hsum

end BranchingProgramNechiporuk

/-! ### Part 3: Canonical `WidthBPInstance`, De Morgan compilation, and `#SAT` -/

section WidthBP

/-- One instruction of an encoded layered width-`w` branching program: query bit `var` and apply
transition table `mapFalse` (if `false`) or `mapTrue` (if `true`). -/
structure WidthBPStep where
  /-- Binary-encoded input variable index queried at this step. -/
  var : ℕ
  /-- Transition table when the queried bit is `false`. -/
  mapFalse : List ℕ
  /-- Transition table when the queried bit is `true`. -/
  mapTrue : List ℕ

instance : Inhabited WidthBPStep := ⟨⟨0, [], []⟩⟩

/-- Canonical field-tuple encoding of `WidthBPStep`. -/
enc_structure encWidthBPStep : WidthBPStep where
  var : encNat, mapFalse : (encList encNat), mapTrue : (encList encNat)

/-- Encoded layered width-`w` branching program instance: `numInputs` and `width` in unary,
`startState` in binary, `acceptStates` as a framed list of binary state indices, and `steps` as a
framed list of `WidthBPStep`s executed in order from `startState`. -/
structure WidthBPInstance where
  /-- Number of Boolean input bits (unary-encoded). -/
  numInputs : ℕ
  /-- State-space width `w` (unary-encoded). -/
  width : ℕ
  /-- Initial state index (reduced modulo `width`). -/
  startState : ℕ
  /-- List of accepting state indices. -/
  acceptStates : List ℕ
  /-- Sequence of transition steps executed from `startState`. -/
  steps : List WidthBPStep

instance : Inhabited WidthBPInstance := ⟨⟨0, 0, 0, [], []⟩⟩

/-- Canonical field-tuple encoding of `WidthBPInstance`. -/
enc_structure encWidthBPInstance : WidthBPInstance where
  numInputs : encUnary, width : encUnary, startState : encNat,
  acceptStates : (encList encNat), steps : (encList encWidthBPStep)

/-- Total bit lookup on `x : BitString n` (out-of-range indices read `false`). -/
@[expose] def evalVar {n : ℕ} (x : BitString n) (v : ℕ) : Bool :=
  if hv : v < n then x ⟨v, hv⟩ else false

/-- One state transition of a `WidthBPStep` modulo `w`. -/
@[expose] def WidthBPStep.nextState (w : ℕ) (st : WidthBPStep) (b : Bool) (s : ℕ) : ℕ :=
  (if b then st.mapTrue else st.mapFalse).getD s 0 % w

/-- State reached by executing `steps` from initial state `s₀` on input `x` modulo `w`. -/
@[expose] def evalWidthBPSteps {n : ℕ} (w : ℕ) (steps : List WidthBPStep) (x : BitString n)
    (s₀ : ℕ) : ℕ :=
  steps.foldl (fun s st => st.nextState w (evalVar x st.var) s) s₀

/-- Boolean evaluation of a `WidthBPInstance` on `x : BitString P.numInputs`: returns `false` if
`P.width = 0`, otherwise simulates `P.steps` from `P.startState % P.width` and accepts iff the
final state belongs to `P.acceptStates`. -/
@[expose] def WidthBPInstance.eval (P : WidthBPInstance) (x : BitString P.numInputs) : Bool :=
  if P.width = 0 then false
  else
    let fin := evalWidthBPSteps P.width P.steps x (P.startState % P.width)
    P.acceptStates.any (· == fin)

/-- Exact number of satisfying inputs of `P : WidthBPInstance`. -/
@[expose] def WidthBPInstance.satCount (P : WidthBPInstance) : ℕ :=
  #{x : BitString P.numInputs | P.eval x = true}

open Classical in
/-- Faithful bridge from a single-start-state `MonoidProgram (Fin n) Bool (Function.End (Fin w))`
to a `WidthBPInstance` of the same input arity, width, and length. Since `(f * g) s = f (g s)` in
`Function.End`, `P.toList` is reversed so the last instruction acts first. -/
@[expose] noncomputable def WidthBPInstance.ofMonoidProgram {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w)))
    (s₀ : Fin w) (A : Set (Fin w)) : WidthBPInstance where
  numInputs := n
  width := w
  startState := s₀.val
  acceptStates := (List.finRange w).filterMap fun s => if s ∈ A then some s.val else none
  steps := P.toList.reverse.map fun I =>
    { var := I.var.val
      mapFalse := (List.finRange w).map fun s => (I.select false s).val
      mapTrue := (List.finRange w).map fun s => (I.select true s).val }

@[simp] theorem WidthBPInstance.ofMonoidProgram_numInputs {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w)) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).numInputs = n := rfl

@[simp] theorem WidthBPInstance.ofMonoidProgram_width {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w)) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).width = w := rfl

@[simp] theorem WidthBPInstance.ofMonoidProgram_steps_length {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w)) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).steps.length = P.toList.length := by
  simp only [ofMonoidProgram, List.length_map, List.length_reverse]

private theorem evalWidthBPSteps_ofMonoidProgram {n w : ℕ} (x : BitString n)
    (l : List (Instruction (Fin n) Bool (Function.End (Fin w)))) (s₀ : Fin w) :
    evalWidthBPSteps w
        (l.reverse.map fun I =>
          { var := I.var.val
            mapFalse := (List.finRange w).map fun s => (I.select false s).val
            mapTrue := (List.finRange w).map fun s => (I.select true s).val })
        x s₀.val =
      ((l.map (·.eval x)).prod s₀).val := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    simp only [evalWidthBPSteps, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_cons]
    change WidthBPStep.nextState w _ (evalVar x I.var.val) (evalWidthBPSteps w _ x s₀.val) = _
    rw [ih]
    let cur : Fin w := (l.map (·.eval x)).prod s₀
    have hvar : evalVar x I.var.val = x I.var := by
      simp only [evalVar, I.var.isLt, ↓reduceDIte, Fin.eta]
    rw [hvar, WidthBPStep.nextState]
    cases hxi : x I.var with
    | false =>
      have hlen : cur.val < ((List.finRange w).map fun s => (I.select false s).val).length := by
        simp only [List.length_map, List.length_finRange, cur.isLt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_finRange]
      change (I.select false cur).val % w = (I.eval x cur).val
      rw [Instruction.eval, hxi, Nat.mod_eq_of_lt (I.select false cur).isLt]
    | true =>
      have hlen : cur.val < ((List.finRange w).map fun s => (I.select true s).val).length := by
        simp only [List.length_map, List.length_finRange, cur.isLt]
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_finRange]
      change (I.select true cur).val % w = (I.eval x cur).val
      rw [Instruction.eval, hxi, Nat.mod_eq_of_lt (I.select true cur).isLt]

/-- `WidthBPInstance.ofMonoidProgram P s₀ A` evaluates to `true` iff `P.eval x s₀ ∈ A`. -/
theorem WidthBPInstance.eval_ofMonoidProgram {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w))
    (x : BitString n) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).eval x = true ↔ P.eval x s₀ ∈ A := by
  classical
  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt s₀.isLt)
  simp only [WidthBPInstance.eval, ofMonoidProgram, hw, ↓reduceIte, Nat.mod_eq_of_lt s₀.isLt]
  rw [evalWidthBPSteps_ofMonoidProgram, ← MonoidProgram.eval_eq_prod]
  simp only [List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨a, ⟨s, hs⟩, hval⟩
    by_cases hmem : s ∈ A
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hs
      have heq : s = P.eval x s₀ := Fin.ext (hs.trans hval)
      rwa [← heq]
    · simp only [hmem, ↓reduceIte, reduceCtorEq] at hs
  · intro hmem
    exact ⟨(P.eval x s₀).val, ⟨P.eval x s₀, by simp only [hmem, ↓reduceIte]⟩, rfl⟩

/-! #### Closed-form De Morgan circuit compiler for `WidthBPInstance` -/

private def bpStepGateCount (w b : ℕ) : ℕ :=
  3 * w * b + 4 * b + 1

private def bpStateWire (n w b startMod t r : ℕ) : ℕ :=
  match t with
  | 0 => if startMod.testBit r then n + 1 else n
  | t' + 1 => n + (2 + t' * bpStepGateCount w b + b + 3 * w * b + 3 * r + 3)

private def bpNegGates (n w b startMod t : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range b).map fun r => (.not, [bpStateWire n w b startMod t r])

private def bpMintermGates (n w b startMod t base : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range w).flatMap fun s =>
    (List.range b).map fun r =>
      let mBase := base + b + s * b
      let prev := if r == 0 then n + 1 else n + mBase + r - 1
      let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
      (.and, [prev, lit])

private def bpEqWire (n b base s : ℕ) : ℕ :=
  if b == 0 then n + 1 else n + base + b + s * b + b - 1

private def bpTabGates (n w b base : ℕ) (tbl : List ℕ) (tabBase : ℕ) :
    List (Boolean.Op × List ℕ) :=
  (List.range b).flatMap fun r =>
    (List.range w).map fun s =>
      let rBase := tabBase + r * w
      let prev := if s == 0 then n else n + rBase + s - 1
      let bit := (tbl.getD s 0 % w).testBit r
      let rhs := if bit then bpEqWire n b base s else n
      (.or, [prev, rhs])

private def bpMuxGates (n w b base : ℕ) (st : WidthBPStep) : List (Boolean.Op × List ℕ) :=
  let varWire := if st.var < n then st.var else n
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  let notVarWire := n + muxBase
  (.not, [varWire]) ::
    (List.range b).flatMap fun r =>
      let wF := n + falseBase + r * w + w - 1
      let wT := n + trueBase + r * w + w - 1
      let mBase := muxBase + 1 + 3 * r
      [(.and, [varWire, wT]), (.and, [notVarWire, wF]), (.or, [n + mBase, n + mBase + 1])]

private def bpStepGates (n w b startMod : ℕ) (st : WidthBPStep) (t : ℕ) :
    List (Boolean.Op × List ℕ) :=
  let base := 2 + t * bpStepGateCount w b
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  bpNegGates n w b startMod t ++
    bpMintermGates n w b startMod t base ++
    bpTabGates n w b base st.mapFalse falseBase ++
    bpTabGates n w b base st.mapTrue trueBase ++
    bpMuxGates n w b base st

private def bpFinalGates (n w b startMod L : ℕ) (acc : List ℕ) : List (Boolean.Op × List ℕ) :=
  let fBase := 2 + L * bpStepGateCount w b
  let accBase := fBase + b + w * b
  bpNegGates n w b startMod L ++
    bpMintermGates n w b startMod L fBase ++
    (List.range w).map fun s =>
      let prev := if s == 0 then n else n + accBase + s - 1
      let rhs := if acc.any (· == s) then bpEqWire n b fBase s else n
      (.or, [prev, rhs])

private def compileWidthBPCode (P : WidthBPInstance) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let n := P.numInputs
  let w := P.width
  if w = 0 then
    ([(.const false, [])], [n])
  else
    let b := Nat.clog 2 w
    let startMod := P.startState % w
    let L := P.steps.length
    let fBase := 2 + L * bpStepGateCount w b
    let gates :=
      [(.const false, []), (.const true, [])] ++
        P.steps.zipIdx.flatMap (fun p => bpStepGates n w b startMod p.1 p.2) ++
        bpFinalGates n w b startMod L P.acceptStates
    let outWire := n + fBase + b + w * b + w - 1
    (gates, [outWire])

private theorem length_bpNegGates (n w b startMod t : ℕ) :
    (bpNegGates n w b startMod t).length = b := by
  simp only [bpNegGates, List.length_map, List.length_range]

private theorem length_bpMintermGates (n w b startMod t base : ℕ) :
    (bpMintermGates n w b startMod t base).length = w * b := by
  simp only [bpMintermGates, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul]

private theorem length_bpTabGates (n w b base : ℕ) (tbl : List ℕ) (tabBase : ℕ) :
    (bpTabGates n w b base tbl tabBase).length = b * w := by
  simp only [bpTabGates, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul]

private theorem length_bpMuxGates (n w b base : ℕ) (st : WidthBPStep) :
    (bpMuxGates n w b base st).length = 1 + 3 * b := by
  simp only [bpMuxGates, List.length_cons, List.length_flatMap, List.length_range, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

private theorem length_bpStepGates (n w b startMod : ℕ) (st : WidthBPStep) (t : ℕ) :
    (bpStepGates n w b startMod st t).length = bpStepGateCount w b := by
  simp only [bpStepGates, List.length_append, length_bpNegGates, length_bpMintermGates,
    length_bpTabGates, length_bpMuxGates, bpStepGateCount]
  ring

private theorem length_bpFinalGates (n w b startMod L : ℕ) (acc : List ℕ) :
    (bpFinalGates n w b startMod L acc).length = b + w * b + w := by
  simp only [bpFinalGates, List.length_append, length_bpNegGates, length_bpMintermGates,
    List.length_map, List.length_range]

private theorem length_compileWidthBPCode_of_pos {P : WidthBPInstance} (hw : P.width ≠ 0) :
    (compileWidthBPCode P).1.length =
      2 + P.steps.length * bpStepGateCount P.width (Nat.clog 2 P.width) +
        (Nat.clog 2 P.width + P.width * Nat.clog 2 P.width + P.width) := by
  simp only [compileWidthBPCode, hw, ↓reduceIte, List.length_append, List.length_cons,
    List.length_nil, length_bpFinalGates, List.length_flatMap]
  have hsum :
      (P.steps.zipIdx.map fun p => (bpStepGates P.numInputs P.width (Nat.clog 2 P.width)
        (P.startState % P.width) p.1 p.2).length).sum =
        P.steps.length * bpStepGateCount P.width (Nat.clog 2 P.width) := by
    have hmap :
        (P.steps.zipIdx.map fun p => (bpStepGates P.numInputs P.width (Nat.clog 2 P.width)
          (P.startState % P.width) p.1 p.2).length) =
          List.replicate P.steps.length (bpStepGateCount P.width (Nat.clog 2 P.width)) := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx,
        List.length_replicate]) fun i hi _ => ?_
      simp only [List.getElem_map, length_bpStepGates, List.getElem_replicate]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsum]

private theorem bpStateWire_lt {n w b startMod t r : ℕ} (hr : r < b) :
    bpStateWire n w b startMod t r < n + (2 + t * bpStepGateCount w b) := by
  cases t with
  | zero =>
    simp only [bpStateWire, Nat.zero_mul, Nat.add_zero]
    split_ifs <;> omega
  | succ t' =>
    simp only [bpStateWire, Nat.succ_mul, bpStepGateCount]
    omega

private theorem bpEqWire_lt {n w b base s : ℕ} (hbase : 2 ≤ base) (hs : s < w) :
    bpEqWire n b base s < n + (base + b + w * b) := by
  simp only [bpEqWire]
  split_ifs with hb
  · have hb0 : b = 0 := by simpa only [beq_iff_eq] using hb
    subst hb0
    omega
  · have hpos : 1 ≤ b := by
      have : b ≠ 0 := by simpa only [beq_iff_eq] using hb
      omega
    have hmul : s * b + b ≤ w * b := by
      calc s * b + b = (s + 1) * b := by ring
        _ ≤ w * b := Nat.mul_le_mul_right b hs
    omega

private theorem isCodeFrom_bpNegGates {n w b startMod t base : ℕ}
    (hbase : 2 + t * bpStepGateCount w b ≤ base) :
    Program.IsCodeFrom Boolean.signature n base (bpNegGates n w b startMod t) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  rw [length_bpNegGates] at hj
  simp only [bpNegGates, List.getElem_map, List.getElem_range]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [List.mem_singleton] at hi
  subst hi
  have hlt := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hj
  omega

private theorem isCodeFrom_bpMintermGates {n w b startMod t base : ℕ}
    (ht : 2 + t * bpStepGateCount w b ≤ base) :
    Program.IsCodeFrom Boolean.signature n (base + b) (bpMintermGates n w b startMod t base) := by
  have hgen : ∀ m ≤ w, Program.IsCodeFrom Boolean.signature n (base + b)
      ((List.range m).flatMap fun s =>
        (List.range b).map fun r =>
          let mBase := base + b + s * b
          let prev := if r == 0 then n + 1 else n + mBase + r - 1
          let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
          (Boolean.Op.and, [prev, lit])) := by
    intro m hm
    induction m with
    | zero => rw [List.range_zero, List.flatMap_nil]; trivial
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
      refine ⟨ih (by omega), ?_⟩
      have hlen :
          ((List.range m).flatMap fun s =>
            (List.range b).map fun r =>
              let mBase := base + b + s * b
              let prev := if r == 0 then n + 1 else n + mBase + r - 1
              let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
              (Boolean.Op.and, [prev, lit])).length = m * b := by
        simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
          List.sum_replicate, smul_eq_mul]
      rw [hlen]
      refine Program.isCodeFrom_of_getElem fun r hr => ?_
      rw [List.length_map, List.length_range] at hr
      simp only [List.getElem_map, List.getElem_range]
      refine ⟨rfl, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · split_ifs <;> omega
      · split_ifs
        · have hlt := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
          omega
        · omega
  exact hgen w le_rfl

private theorem isCodeFrom_bpTabGates {n w b base : ℕ} (hbase : 2 ≤ base)
    (tbl : List ℕ) {tabBase : ℕ} (htab : base + b + w * b ≤ tabBase) :
    Program.IsCodeFrom Boolean.signature n tabBase (bpTabGates n w b base tbl tabBase) := by
  have hgen : ∀ k ≤ b, Program.IsCodeFrom Boolean.signature n tabBase
      ((List.range k).flatMap fun r =>
        (List.range w).map fun s =>
          let rBase := tabBase + r * w
          let prev := if s == 0 then n else n + rBase + s - 1
          let bit := (tbl.getD s 0 % w).testBit r
          let rhs := if bit then bpEqWire n b base s else n
          (Boolean.Op.or, [prev, rhs])) := by
    intro k hk
    induction k with
    | zero => rw [List.range_zero, List.flatMap_nil]; trivial
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
      refine ⟨ih (by omega), ?_⟩
      have hlen :
          ((List.range k).flatMap fun r =>
            (List.range w).map fun s =>
              let rBase := tabBase + r * w
              let prev := if s == 0 then n else n + rBase + s - 1
              let bit := (tbl.getD s 0 % w).testBit r
              let rhs := if bit then bpEqWire n b base s else n
              (Boolean.Op.or, [prev, rhs])).length = k * w := by
        simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
          List.sum_replicate, smul_eq_mul]
      rw [hlen]
      refine Program.isCodeFrom_of_getElem fun s hs => ?_
      rw [List.length_map, List.length_range] at hs
      simp only [List.getElem_map, List.getElem_range]
      refine ⟨rfl, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · split_ifs <;> omega
      · split_ifs
        · have hlt := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs
          omega
        · omega
  exact hgen b le_rfl

private theorem isCodeFrom_bpMuxGates {n w b base : ℕ} (hw : 1 ≤ w) (hbase : 2 ≤ base)
    (st : WidthBPStep) :
    Program.IsCodeFrom Boolean.signature n (base + b + w * b + b * w + b * w)
      (bpMuxGates n w b base st) := by
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  change Program.IsCodeFrom Boolean.signature n muxBase ((Boolean.Op.not, _) :: _)
  rw [Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun i hi => ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    split_ifs <;> omega
  · have hgen : ∀ k ≤ b, Program.IsCodeFrom Boolean.signature n (muxBase + 1)
        ((List.range k).flatMap fun r =>
          let wF := n + falseBase + r * w + w - 1
          let wT := n + trueBase + r * w + w - 1
          let mBase := muxBase + 1 + 3 * r
          let varWire := if st.var < n then st.var else n
          let notVarWire := n + muxBase
          [(Boolean.Op.and, [varWire, wT]), (Boolean.Op.and, [notVarWire, wF]),
            (Boolean.Op.or, [n + mBase, n + mBase + 1])]) := by
      intro k hk
      induction k with
      | zero => rw [List.range_zero, List.flatMap_nil]; trivial
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Program.isCodeFrom_append]
        refine ⟨ih (by omega), ?_⟩
        have hlen :
            ((List.range k).flatMap fun r =>
              let wF := n + falseBase + r * w + w - 1
              let wT := n + trueBase + r * w + w - 1
              let mBase := muxBase + 1 + 3 * r
              let varWire := if st.var < n then st.var else n
              let notVarWire := n + muxBase
              [(Boolean.Op.and, [varWire, wT]), (Boolean.Op.and, [notVarWire, wF]),
                (Boolean.Op.or, [n + mBase, n + mBase + 1])]).length = 3 * k := by
          simp only [List.length_flatMap, List.length_cons, List.length_nil, List.length_range,
            List.map_const', List.sum_replicate, smul_eq_mul]
          ring
        rw [hlen]
        have hkw : k * w + w ≤ b * w := by
          calc k * w + w = (k + 1) * w := by ring
            _ ≤ b * w := Nat.mul_le_mul_right w hk
        rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
        refine ⟨⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, trivial⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · split_ifs <;> omega
          · omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega
    exact hgen b le_rfl

private theorem isCodeFrom_bpStepGates_at {n w b startMod t base : ℕ}
    (hw : 1 ≤ w) (hbase : 2 + t * bpStepGateCount w b ≤ base) (st : WidthBPStep) :
    Program.IsCodeFrom Boolean.signature n base
      (bpNegGates n w b startMod t ++
        bpMintermGates n w b startMod t base ++
        bpTabGates n w b base st.mapFalse (base + b + w * b) ++
        bpTabGates n w b base st.mapTrue (base + b + w * b + b * w) ++
        bpMuxGates n w b base st) := by
  have hbase2 : 2 ≤ base := by omega
  have h1 : Program.IsCodeFrom Boolean.signature n base
      (bpNegGates n w b startMod t ++ bpMintermGates n w b startMod t base) := by
    rw [Program.isCodeFrom_append, length_bpNegGates]
    exact ⟨isCodeFrom_bpNegGates hbase, isCodeFrom_bpMintermGates hbase⟩
  have h2 : Program.IsCodeFrom Boolean.signature n base
      ((bpNegGates n w b startMod t ++ bpMintermGates n w b startMod t base) ++
        bpTabGates n w b base st.mapFalse (base + b + w * b)) := by
    rw [Program.isCodeFrom_append, List.length_append, length_bpNegGates, length_bpMintermGates,
      ← Nat.add_assoc]
    exact ⟨h1, isCodeFrom_bpTabGates hbase2 st.mapFalse le_rfl⟩
  have h3 : Program.IsCodeFrom Boolean.signature n base
      (((bpNegGates n w b startMod t ++ bpMintermGates n w b startMod t base) ++
        bpTabGates n w b base st.mapFalse (base + b + w * b)) ++
        bpTabGates n w b base st.mapTrue (base + b + w * b + b * w)) := by
    rw [Program.isCodeFrom_append, List.length_append, List.length_append, length_bpNegGates,
      length_bpMintermGates, length_bpTabGates, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨h2, isCodeFrom_bpTabGates hbase2 st.mapTrue (Nat.le_add_right _ _)⟩
  rw [Program.isCodeFrom_append, List.length_append, List.length_append, List.length_append,
    length_bpNegGates, length_bpMintermGates, length_bpTabGates, length_bpTabGates,
    ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  exact ⟨h3, isCodeFrom_bpMuxGates hw hbase2 st⟩

private theorem isCodeFrom_bpStepGates {n w b startMod : ℕ} (hw : 1 ≤ w) (st : WidthBPStep)
    (t : ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + t * bpStepGateCount w b)
      (bpStepGates n w b startMod st t) :=
  isCodeFrom_bpStepGates_at hw le_rfl st

private theorem isCodeFrom_bpFinalGates {n w b startMod L : ℕ} (acc : List ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + L * bpStepGateCount w b)
      (bpFinalGates n w b startMod L acc) := by
  let fBase := 2 + L * bpStepGateCount w b
  have hfBase2 : 2 ≤ fBase := Nat.le_add_right 2 _
  unfold bpFinalGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
  simp only [List.length_append, length_bpNegGates, length_bpMintermGates]
  refine ⟨⟨isCodeFrom_bpNegGates le_rfl, isCodeFrom_bpMintermGates le_rfl⟩, ?_⟩
  refine Program.isCodeFrom_of_getElem fun s hs => ?_
  rw [List.length_map, List.length_range] at hs
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · split_ifs <;> omega
  · split_ifs
    · have hlt := bpEqWire_lt (n := n) (w := w) (b := b) hfBase2 hs
      dsimp only [fBase] at hlt
      omega
    · omega

private theorem isSome_ofCode_compileWidthBPCode (P : WidthBPInstance) :
    (Circuit.ofCode (σ := Boolean.signature) P.numInputs 1 (compileWidthBPCode P)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  unfold compileWidthBPCode
  by_cases hw : P.width = 0
  · simp only [hw, ↓reduceIte, List.length_cons, List.length_nil, List.mem_singleton, forall_eq]
    refine ⟨?_, trivial, by omega⟩
    rw [Program.isCodeFrom_cons]
    exact ⟨⟨rfl, fun _ h => nomatch h⟩, trivial⟩
  · simp only [hw, ↓reduceIte, List.length_cons, List.length_nil, List.mem_singleton, forall_eq]
    have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw
    let n := P.numInputs
    let w := P.width
    let b := Nat.clog 2 w
    let startMod := P.startState % w
    have hzip : ∀ (l : List WidthBPStep) (t₀ : ℕ),
        Program.IsCodeFrom Boolean.signature n (2 + t₀ * bpStepGateCount w b)
          ((l.zipIdx t₀).flatMap fun p => bpStepGates n w b startMod p.1 p.2) := by
      intro l
      induction l with
      | nil => intro _; rw [List.zipIdx_nil, List.flatMap_nil]; trivial
      | cons st l ih =>
        intro t₀
        rw [List.zipIdx_cons, List.flatMap_cons, Program.isCodeFrom_append, length_bpStepGates]
        refine ⟨isCodeFrom_bpStepGates hw1 st t₀, ?_⟩
        have heq : 2 + t₀ * bpStepGateCount w b + bpStepGateCount w b =
            2 + (t₀ + 1) * bpStepGateCount w b := by ring
        rw [heq]
        exact ih (t₀ + 1)
    have hzip_len :
        (P.steps.zipIdx.flatMap fun p => bpStepGates n w b startMod p.1 p.2).length =
          P.steps.length * bpStepGateCount w b := by
      rw [List.length_flatMap]
      have hmap : (P.steps.zipIdx.map fun p => (bpStepGates n w b startMod p.1 p.2).length) =
          List.replicate P.steps.length (bpStepGateCount w b) := by
        refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx,
          List.length_replicate]) fun i hi _ => ?_
        simp only [List.getElem_map, length_bpStepGates, List.getElem_replicate]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    refine ⟨?_, trivial, ?_⟩
    · rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      rw [hzip_len]
      refine ⟨⟨?_, ?_⟩, isCodeFrom_bpFinalGates P.acceptStates⟩
      · rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons]
        exact ⟨⟨rfl, fun _ h => nomatch h⟩, ⟨rfl, fun _ h => nomatch h⟩, trivial⟩
      · simpa only [Nat.zero_mul, Nat.add_zero] using hzip P.steps 0
    · simp only [List.length_append, List.length_cons, List.length_nil, length_bpFinalGates]
      rw [hzip_len]
      have hw1' : 1 ≤ w := hw1
      dsimp only [n, w, b] at hw1' ⊢
      omega

/-- Compile a `WidthBPInstance` into an equivalent canonical De Morgan circuit of size
`O(w * ⌈log₂(w + 2)⌉ * (L + 1))`. -/
def compileWidthBP (P : WidthBPInstance) : Circuit Boolean.signature P.numInputs 1 :=
  (Circuit.ofCode P.numInputs 1 (compileWidthBPCode P)).get
    (isSome_ofCode_compileWidthBPCode P)

private theorem code_compileWidthBP (P : WidthBPInstance) :
    (compileWidthBP P).code = compileWidthBPCode P :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileWidthBPCode P)).symm

/-- Exact gate-count bound for `compileWidthBP`: for `2 ≤ P.width`,
`(compileWidthBP P).size ≤ 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1)`. -/
theorem size_compileWidthBP_le_six_mul {P : WidthBPInstance} (hw : 2 ≤ P.width) :
    (compileWidthBP P).size ≤ 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) := by
  have hne : P.width ≠ 0 := by omega
  have hsz : (compileWidthBP P).size = (compileWidthBPCode P).1.length := by
    rw [← Circuit.length_code_fst, code_compileWidthBP]
  rw [hsz, length_compileWidthBPCode_of_pos hne, bpStepGateCount]
  set w := P.width
  set b := Nat.clog 2 w
  have hb1 : 1 ≤ b := by
    have : 0 < Nat.clog 2 w := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
    omega
  have hstep : 3 * w * b + 4 * b + 1 ≤ 6 * w * b := by nlinarith
  have hfin : 2 + (b + w * b + w) ≤ 6 * w * b := by nlinarith
  have hmul := Nat.mul_le_mul_left P.steps.length hstep
  linarith

/-- Uniform gate-count bound for `compileWidthBP` valid for all `P : WidthBPInstance` (including
`P.width ≤ 1`). -/
theorem size_compileWidthBP_le (P : WidthBPInstance) :
    (compileWidthBP P).size ≤
      8 * (P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1) := by
  have hsz : (compileWidthBP P).size = (compileWidthBPCode P).1.length := by
    rw [← Circuit.length_code_fst, code_compileWidthBP]
  rw [hsz]
  by_cases hw : P.width = 0
  · simp only [compileWidthBPCode, hw, ↓reduceIte, List.length_cons, List.length_nil]
    omega
  · rw [length_compileWidthBPCode_of_pos hw, bpStepGateCount]
    set w := P.width
    set b := Nat.clog 2 w
    set B := Nat.clog 2 (w + 2)
    have hbB : b ≤ B := Nat.clog_mono_right 2 (by omega)
    have hB1 : 1 ≤ B := by
      have : 0 < Nat.clog 2 (w + 2) := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
      omega
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw
    have hstep : 3 * w * b + 4 * b + 1 ≤ 8 * w * B := by nlinarith
    have hfin : 2 + (b + w * b + w) ≤ 8 * w * B + 8 := by nlinarith
    have hmul := Nat.mul_le_mul_left P.steps.length hstep
    linarith

/-! #### Semantic correctness of `compileWidthBP` -/

private theorem range_split_at {N idx : ℕ} (hi : idx < N) :
    List.range N = List.range idx ++ [idx] ++ (List.range (N - (idx + 1))).map (· + (idx + 1)) := by
  refine List.ext_getElem (by simp only [List.length_append, List.length_range,
    List.length_singleton, List.length_map]; omega) fun i hi' _ => ?_
  rw [List.length_range] at hi'
  by_cases h1 : i < idx
  · have hleft1 : i < (List.range idx ++ [idx]).length := by
      simp only [List.length_append, List.length_range, List.length_singleton]; omega
    have hleft2 : i < (List.range idx).length := by simp only [List.length_range]; exact h1
    rw [List.getElem_append_left hleft1, List.getElem_append_left hleft2, List.getElem_range,
      List.getElem_range]
  · by_cases h2 : i = idx
    · subst h2
      have hleft1 : i < (List.range i ++ [i]).length := by
        simp only [List.length_append, List.length_range, List.length_singleton]; omega
      have hright2 : (List.range i).length ≤ i := by simp only [List.length_range]; exact le_rfl
      rw [List.getElem_append_left hleft1, List.getElem_append_right hright2]
      simp only [List.length_range, Nat.sub_self, List.getElem_singleton, List.getElem_range]
    · have hright1 : (List.range idx ++ [idx]).length ≤ i := by
        simp only [List.length_append, List.length_range, List.length_singleton]; omega
      rw [List.getElem_append_right hright1]
      simp only [List.length_append, List.length_range, List.length_singleton,
        List.getElem_map, List.getElem_range]
      omega

private theorem getD_evalCode_bpNegGates {n w b startMod t : ℕ} {val : List Bool}
    (hlen : val.length = n + (2 + t * bpStepGateCount w b))
    {cur : ℕ} (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpNegGates n w b startMod t)).getD
        (n + (2 + t * bpStepGateCount w b) + r) false = !(cur.testBit r) := by
  have hgen : ∀ k ≤ b, ∀ r < k,
      (evalCode Boolean.interpretation false val
        ((List.range k).map fun i => (Boolean.Op.not, [bpStateWire n w b startMod t i]))).getD
        (val.length + r) false = !(cur.testBit r) := by
    intro k hk
    induction k with
    | zero => intro _ hr0; omega
    | succ k ih =>
      intro r hr'
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton]
      have hlenk : (evalCode Boolean.interpretation false val
          ((List.range k).map fun i => (Boolean.Op.not, [bpStateWire n w b startMod t i]))).length =
          val.length + k := by
        rw [length_evalCode, List.length_map, List.length_range]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with hlt | hreq
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact ih (by omega) r hlt
      · rw [hreq, List.getD_append_right _ _ _ _ (by omega), hlenk, Nat.sub_self,
          List.getD_cons_zero]
        have hltw : bpStateWire n w b startMod t k < val.length := by
          rw [hlen]; exact bpStateWire_lt (by omega)
        change (!((evalCode Boolean.interpretation false val _).getD
          (bpStateWire n w b startMod t k) false)) = !(cur.testBit k)
        rw [getD_evalCode_of_lt _ _ _ _ hltw, hcur k (by omega)]
  simpa only [bpNegGates, hlen] using hgen b le_rfl r hr

private theorem getD_evalCode_mintermOne {n w b startMod t base s : ℕ} {val : List Bool}
    (hlen : val.length = n + (base + b + s * b))
    (hbase : 2 + t * bpStepGateCount w b ≤ base)
    (hcTrue : val.getD (n + 1) false = true)
    {cur : ℕ}
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    (hneg : ∀ r < b, val.getD (n + base + r) false = !(cur.testBit r))
    (hb : 1 ≤ b) :
    (evalCode Boolean.interpretation false val
      ((List.range b).map fun r =>
        let mBase := base + b + s * b
        let prev := if r == 0 then n + 1 else n + mBase + r - 1
        let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
        (Boolean.Op.and, [prev, lit]))).getD (n + base + b + s * b + b - 1) false =
      decide (∀ r < b, cur.testBit r = s.testBit r) := by
  have hgen : ∀ k ≤ b, 1 ≤ k →
      (evalCode Boolean.interpretation false val
        ((List.range k).map fun r =>
          let mBase := base + b + s * b
          let prev := if r == 0 then n + 1 else n + mBase + r - 1
          let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
          (Boolean.Op.and, [prev, lit]))).getD (n + base + b + s * b + k - 1) false =
        decide (∀ r < k, cur.testBit r = s.testBit r) := by
    intro k hk hk1
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton]
      set pref := evalCode Boolean.interpretation false val
        ((List.range k).map fun r =>
          let mBase := base + b + s * b
          let prev := if r == 0 then n + 1 else n + mBase + r - 1
          let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
          (Boolean.Op.and, [prev, lit]))
      have hplen : pref.length = n + base + b + s * b + k := by
        dsimp only [pref]
        rw [length_evalCode, hlen, List.length_map, List.length_range]
        omega
      have hidx : n + base + b + s * b + (k + 1) - 1 = pref.length := by omega
      rw [hidx, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      have hlit_val :
          pref.getD (if s.testBit k then bpStateWire n w b startMod t k else n + base + k) false =
            (cur.testBit k == s.testBit k) := by
        have hlt1 : bpStateWire n w b startMod t k < val.length := by
          rw [hlen]
          have := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t)
            (by omega : k < b)
          omega
        have hlt2 : n + base + k < val.length := by rw [hlen]; omega
        split_ifs with hsb
        · rw [getD_evalCode_of_lt _ _ _ _ hlt1, hcur k (by omega), hsb]
          cases cur.testBit k <;> rfl
        · rw [getD_evalCode_of_lt _ _ _ _ hlt2, hneg k (by omega)]
          have hsf : s.testBit k = false := Bool.eq_false_iff.2 hsb
          rw [hsf]
          cases cur.testBit k <;> rfl
      have hprev_val :
          pref.getD (if k == 0 then n + 1 else n + (base + b + s * b) + k - 1) false =
            decide (∀ r < k, cur.testBit r = s.testBit r) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [beq_self_eq_true, ↓reduceIte, Nat.not_lt_zero, IsEmpty.forall_iff,
            implies_true, decide_true]
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega), hcTrue]
        · have hkb : (k == 0) = false := beq_eq_false_iff_ne.2 hk0
          simp only [hkb, Bool.false_eq_true, ↓reduceIte]
          have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have heq_idx : n + (base + b + s * b) + k - 1 = n + base + b + s * b + k - 1 := by omega
          rw [heq_idx]
          exact ih (by omega) hpos
      change (pref.getD _ false && pref.getD _ false) = _
      rw [hprev_val, hlit_val, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
        · exact h1 r hlt
        · exact h2
      · intro h
        exact ⟨fun r hr => h r (by omega), h k (by omega)⟩
  exact hgen b le_rfl hb

private theorem getD_evalCode_bpMintermGates {n w b startMod t base : ℕ} {val : List Bool}
    (hlen : val.length = n + (base + b))
    (hbase : 2 + t * bpStepGateCount w b ≤ base)
    (hcTrue : val.getD (n + 1) false = true)
    (hwb : w ≤ 2 ^ b)
    {cur : ℕ} (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    (hneg : ∀ r < b, val.getD (n + base + r) false = !(cur.testBit r))
    {s : ℕ} (hs : s < w) :
    (evalCode Boolean.interpretation false val (bpMintermGates n w b startMod t base)).getD
        (bpEqWire n b base s) false = decide (cur = s) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hw1 : w ≤ 1 := by simpa only [pow_zero] using hwb
    have heq : cur = s := by omega
    simp only [bpEqWire, beq_self_eq_true, ↓reduceIte, heq, decide_true]
    rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega), hcTrue]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hbeq : (b == 0) = false := beq_eq_false_iff_ne.2 hb0
    simp only [bpEqWire, hbeq, Bool.false_eq_true, ↓reduceIte]
    unfold bpMintermGates
    let fM : ℕ → List (Boolean.Op × List ℕ) := fun s' =>
      (List.range b).map fun r =>
        let mBase := base + b + s' * b
        let prev := if r == 0 then n + 1 else n + mBase + r - 1
        let lit := if s'.testBit r then bpStateWire n w b startMod t r else n + base + r
        (Boolean.Op.and, [prev, lit])
    change (evalCode Boolean.interpretation false val ((List.range w).flatMap fM)).getD _ false = _
    rw [range_split_at hs, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      evalCode_append, evalCode_append]
    set val₁ := evalCode Boolean.interpretation false val ((List.range s).flatMap fM)
    have hlen₁ : val₁.length = n + (base + b + s * b) := by
      dsimp only [val₁, fM]
      rw [length_evalCode, hlen, List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
        smul_eq_mul]
      omega
    have hlen₂ : (evalCode Boolean.interpretation false val₁ (fM s)).length =
        n + (base + b + s * b) + b := by
      dsimp only [fM]
      rw [length_evalCode, hlen₁, List.length_map, List.length_range]
    rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen₂]; omega)]
    have hcur₁ : ∀ r < b, val₁.getD (bpStateWire n w b startMod t r) false = cur.testBit r := by
      intro r hr
      have hlt : bpStateWire n w b startMod t r < val.length := by
        rw [hlen]
        have h1 := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
        omega
      rw [getD_evalCode_of_lt _ _ _ _ hlt]
      exact hcur r hr
    have hneg₁ : ∀ r < b, val₁.getD (n + base + r) false = !(cur.testBit r) :=
      fun r hr => by
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega)]
        exact hneg r hr
    have hcTrue₁ : val₁.getD (n + 1) false = true := by
      rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega), hcTrue]
    rw [getD_evalCode_mintermOne hlen₁ hbase hcTrue₁ hcur₁ hneg₁ hb1, Bool.eq_iff_iff,
      decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro hall
      refine Nat.eq_of_testBit_eq fun r => ?_
      by_cases hr : r < b
      · exact hall r hr
      · have hpow : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (by omega)
        rw [Nat.testBit_eq_false_of_lt (hcur_lt.trans_le (hwb.trans hpow)),
          Nat.testBit_eq_false_of_lt (hs.trans_le (hwb.trans hpow))]
    · rintro rfl r _
      rfl

private theorem getD_evalCode_orScan {n w : ℕ} {val : List Bool}
    {wireOf : ℕ → ℕ} {pred : ℕ → Bool} {scanBase : ℕ}
    (hw : 1 ≤ w) (hscan : 1 ≤ scanBase) (hlen : val.length = n + scanBase)
    (hcFalse : val.getD n false = false)
    (hwires_lt : ∀ s < w, wireOf s < val.length)
    {cur : ℕ} (hcur_lt : cur < w)
    (hwires_eq : ∀ s < w, val.getD (wireOf s) false = decide (cur = s)) :
    (evalCode Boolean.interpretation false val
      ((List.range w).map fun s =>
        let prev := if s == 0 then n else n + scanBase + s - 1
        let rhs := if pred s then wireOf s else n
        (Boolean.Op.or, [prev, rhs]))).getD (n + scanBase + w - 1) false = pred cur := by
  have hgen : ∀ k ≤ w, 1 ≤ k →
      (evalCode Boolean.interpretation false val
        ((List.range k).map fun s =>
          let prev := if s == 0 then n else n + scanBase + s - 1
          let rhs := if pred s then wireOf s else n
          (Boolean.Op.or, [prev, rhs]))).getD (n + scanBase + k - 1) false =
        (decide (cur < k) && pred cur) := by
    intro k hk hk1
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton]
      set pref := evalCode Boolean.interpretation false val ((List.range k).map _)
      have hplen : pref.length = n + scanBase + k := by
        dsimp only [pref]
        rw [length_evalCode, hlen, List.length_map, List.length_range]
      have hidx : n + scanBase + (k + 1) - 1 = pref.length := by omega
      rw [hidx, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      have hprev : pref.getD (if k == 0 then n else n + scanBase + k - 1) false =
          (decide (cur < k) && pred cur) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [beq_self_eq_true, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.false_and]
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega), hcFalse]
        · have hkb : (k == 0) = false := beq_eq_false_iff_ne.2 hk0
          simp only [hkb, Bool.false_eq_true, ↓reduceIte]
          exact ih (by omega) (Nat.pos_of_ne_zero hk0)
      have hrhs : pref.getD (if pred k then wireOf k else n) false =
          (decide (cur = k) && pred k) := by
        split_ifs with hp
        · rw [getD_evalCode_of_lt _ _ _ _ (hwires_lt k (by omega)), hwires_eq k (by omega),
            hp, Bool.and_true]
        · have hpf : pred k = false := Bool.eq_false_iff.2 hp
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega), hcFalse, hpf, Bool.and_false]
      change (pref.getD _ false || pref.getD _ false) = _
      rw [hprev, hrhs]
      by_cases hlt : cur < k
      · have hlt' : cur < k + 1 := by omega
        have hne : cur ≠ k := by omega
        simp only [hlt, hlt', hne, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.or_false]
      · by_cases heq : cur = k
        · subst heq
          simp only [lt_self_iff_false, Nat.lt_succ_self, decide_false, decide_true,
            Bool.false_and, Bool.true_and, Bool.false_or]
        · have hge : ¬ cur < k + 1 := by omega
          simp only [hlt, heq, hge, decide_false, Bool.false_and, Bool.or_false]
  have h := hgen w le_rfl hw
  simpa only [hcur_lt, decide_true, Bool.true_and] using h

private theorem getD_evalCode_bpTabGates {n w b base tabBase : ℕ} {val : List Bool}
    (hw : 1 ≤ w) (hbase : 2 ≤ base) (htab : base + b + w * b ≤ tabBase)
    (hlen : val.length = n + tabBase)
    (hcFalse : val.getD n false = false)
    {cur : ℕ} (hcur_lt : cur < w)
    (heq : ∀ s < w, val.getD (bpEqWire n b base s) false = decide (cur = s))
    (tbl : List ℕ) {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpTabGates n w b base tbl tabBase)).getD
        (n + tabBase + r * w + w - 1) false = (tbl.getD cur 0 % w).testBit r := by
  unfold bpTabGates
  let fT : ℕ → List (Boolean.Op × List ℕ) := fun r' =>
    (List.range w).map fun s =>
      let rBase := tabBase + r' * w
      let prev := if s == 0 then n else n + rBase + s - 1
      let bit := (tbl.getD s 0 % w).testBit r'
      let rhs := if bit then bpEqWire n b base s else n
      (Boolean.Op.or, [prev, rhs])
  change (evalCode Boolean.interpretation false val ((List.range b).flatMap fT)).getD _ false = _
  rw [range_split_at hr, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    evalCode_append, evalCode_append]
  set val₁ := evalCode Boolean.interpretation false val ((List.range r).flatMap fT)
  have hlen₁ : val₁.length = n + (tabBase + r * w) := by
    dsimp only [val₁, fT]
    rw [length_evalCode, hlen, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]
    omega
  have hlen₂ : (evalCode Boolean.interpretation false val₁ (fT r)).length =
      n + (tabBase + r * w) + w := by
    dsimp only [fT]
    rw [length_evalCode, hlen₁, List.length_map, List.length_range]
  rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen₂]; omega)]
  have hcFalse₁ : val₁.getD n false = false := by
    rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen]; omega), hcFalse]
  have heq₁ : ∀ s < w, val₁.getD (bpEqWire n b base s) false = decide (cur = s) := by
    intro s hs
    have hlt : bpEqWire n b base s < val.length := by
      rw [hlen]
      have h1 := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs
      omega
    rw [getD_evalCode_of_lt _ _ _ _ hlt]
    exact heq s hs
  have hwires_lt₁ : ∀ s < w, bpEqWire n b base s < val₁.length := by
    intro s hs
    rw [hlen₁]
    have h1 := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs
    omega
  have hidx : n + tabBase + r * w + w - 1 = n + (tabBase + r * w) + w - 1 := by omega
  rw [hidx]
  exact getD_evalCode_orScan (wireOf := bpEqWire n b base)
    (pred := fun s => (tbl.getD s 0 % w).testBit r) hw (by omega) hlen₁ hcFalse₁ hwires_lt₁
    hcur_lt heq₁

private theorem getD_evalCode_bpMuxGates {n w b base : ℕ} {val : List Bool} {x : BitString n}
    (hw : 1 ≤ w) (hbase : 2 ≤ base) (st : WidthBPStep)
    (hlen : val.length = n + (base + b + w * b + b * w + b * w))
    (hinputs : ∀ i : Fin n, val.getD i.val false = x i)
    (hcFalse : val.getD n false = false)
    {sF sT : ℕ}
    (hF : ∀ r < b, val.getD (n + (base + b + w * b) + r * w + w - 1) false = sF.testBit r)
    (hT : ∀ r < b, val.getD (n + (base + b + w * b + b * w) + r * w + w - 1) false = sT.testBit r)
    {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpMuxGates n w b base st)).getD
        (n + (base + b + 3 * w * b + 3 * r + 3)) false =
      (if evalVar x st.var then sT else sF).testBit r := by
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  let varWire := if st.var < n then st.var else n
  have hvar_lt : varWire < val.length := by
    dsimp only [varWire]; rw [hlen]; split_ifs <;> omega
  have hvar_val : val.getD varWire false = evalVar x st.var := by
    dsimp only [varWire, evalVar]
    split_ifs with hlt
    · exact hinputs ⟨st.var, hlt⟩
    · exact hcFalse
  unfold bpMuxGates
  dsimp only
  rw [show (Boolean.Op.not, [varWire]) ::
      (List.range b).flatMap (fun r =>
        [(Boolean.Op.and, [varWire, n + trueBase + r * w + w - 1]),
          (Boolean.Op.and, [n + muxBase, n + falseBase + r * w + w - 1]),
          (Boolean.Op.or, [n + (muxBase + 1 + 3 * r), n + (muxBase + 1 + 3 * r) + 1])]) =
      [(Boolean.Op.not, [varWire])] ++
      (List.range b).flatMap (fun r =>
        [(Boolean.Op.and, [varWire, n + trueBase + r * w + w - 1]),
          (Boolean.Op.and, [n + muxBase, n + falseBase + r * w + w - 1]),
          (Boolean.Op.or, [n + (muxBase + 1 + 3 * r), n + (muxBase + 1 + 3 * r) + 1])]) from rfl,
    evalCode_append]
  set val₀ := evalCode Boolean.interpretation false val [(Boolean.Op.not, [varWire])]
  have hlen₀ : val₀.length = n + (muxBase + 1) := by
    dsimp only [val₀, muxBase, trueBase, falseBase]
    rw [length_evalCode, hlen, List.length_singleton]
    omega
  have hnot_val : val₀.getD (n + muxBase) false = !(evalVar x st.var) := by
    dsimp only [val₀]
    rw [show [(Boolean.Op.not, [varWire])] = [] ++ [(Boolean.Op.not, [varWire])] from rfl,
      evalCode_append_singleton, evalCode_nil]
    have hidx : n + muxBase = val.length := by dsimp only [muxBase, trueBase, falseBase]; omega
    rw [hidx, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    change (!(val.getD varWire false)) = !(evalVar x st.var)
    rw [hvar_val]
  let fMux : ℕ → List (Boolean.Op × List ℕ) := fun r' =>
    [(Boolean.Op.and, [varWire, n + trueBase + r' * w + w - 1]),
      (Boolean.Op.and, [n + muxBase, n + falseBase + r' * w + w - 1]),
      (Boolean.Op.or, [n + (muxBase + 1 + 3 * r'), n + (muxBase + 1 + 3 * r') + 1])]
  change (evalCode Boolean.interpretation false val₀ ((List.range b).flatMap fMux)).getD _ false = _
  rw [range_split_at hr, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    evalCode_append, evalCode_append]
  set val₁ := evalCode Boolean.interpretation false val₀ ((List.range r).flatMap fMux)
  have hlen₁ : val₁.length = n + (muxBase + 1 + 3 * r) := by
    dsimp only [val₁, fMux]
    rw [length_evalCode, hlen₀, List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.length_range, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega
  have hlen₂ : (evalCode Boolean.interpretation false val₁ (fMux r)).length =
      n + (muxBase + 1 + 3 * r) + 3 := by
    dsimp only [fMux]
    rw [length_evalCode, hlen₁, List.length_cons, List.length_cons, List.length_singleton]
  have htarget : n + (base + b + 3 * w * b + 3 * r + 3) = n + (muxBase + 1 + 3 * r) + 2 := by
    dsimp only [muxBase, trueBase, falseBase]; ring
  rw [htarget, getD_evalCode_of_lt _ _ _ _ (by rw [hlen₂]; omega)]
  dsimp only [fMux]
  have h3 (g1 g2 g3 : Boolean.Op × List ℕ) :
      evalCode Boolean.interpretation false val₁ [g1, g2, g3] =
        evalCode Boolean.interpretation false
          (evalCode Boolean.interpretation false
            (evalCode Boolean.interpretation false val₁ [g1]) [g2]) [g3] := by
    rw [show [g1, g2, g3] = ([g1] ++ [g2]) ++ [g3] from rfl, evalCode_append, evalCode_append]
  rw [h3]
  set wF := n + falseBase + r * w + w - 1
  set wT := n + trueBase + r * w + w - 1
  set mBase := muxBase + 1 + 3 * r
  have hwF_lt : wF < val.length := by
    have : r * w + w ≤ b * w := by
      calc r * w + w = (r + 1) * w := by ring
        _ ≤ b * w := Nat.mul_le_mul_right w hr
    dsimp only [wF, falseBase]; omega
  have hwT_lt : wT < val.length := by
    have : r * w + w ≤ b * w := by
      calc r * w + w = (r + 1) * w := by ring
        _ ≤ b * w := Nat.mul_le_mul_right w hr
    dsimp only [wT, trueBase, falseBase]; omega
  have h1_eval :
      (evalCode Boolean.interpretation false val₁ [(Boolean.Op.and, [varWire, wT])]).getD
        (n + mBase) false = (evalVar x st.var && sT.testBit r) := by
    rw [show [(Boolean.Op.and, [varWire, wT])] = [] ++ [(Boolean.Op.and, [varWire, wT])] from rfl,
      evalCode_append_singleton, evalCode_nil, ← hlen₁, List.getD_append_right _ _ _ _ le_rfl,
      Nat.sub_self, List.getD_cons_zero]
    change (val₁.getD varWire false && val₁.getD wT false) = _
    rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen₀]; omega), getD_evalCode_of_lt _ _ _ _ hvar_lt,
      getD_evalCode_of_lt _ _ _ _ (by rw [hlen₀]; omega), getD_evalCode_of_lt _ _ _ _ hwT_lt,
      hvar_val, hT r hr]
  set vA := evalCode Boolean.interpretation false val₁ [(Boolean.Op.and, [varWire, wT])]
  have hvA_len : vA.length = n + mBase + 1 := by
    dsimp only [vA, mBase]; rw [length_evalCode, hlen₁, List.length_singleton]
  have h2_eval :
      (evalCode Boolean.interpretation false vA [(Boolean.Op.and, [n + muxBase, wF])]).getD
        (n + mBase + 1) false = (!(evalVar x st.var) && sF.testBit r) := by
    rw [show [(Boolean.Op.and, [n + muxBase, wF])] = [] ++ [(Boolean.Op.and, [n + muxBase, wF])]
        from rfl,
      evalCode_append_singleton, evalCode_nil, ← hvA_len, List.getD_append_right _ _ _ _ le_rfl,
      Nat.sub_self, List.getD_cons_zero]
    change (vA.getD (n + muxBase) false && vA.getD wF false) = _
    rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen₁]; omega),
      getD_evalCode_of_lt _ _ _ _ (by rw [hlen₀]; omega), hnot_val,
      getD_evalCode_of_lt _ _ _ _ (by rw [hlen₁]; omega),
      getD_evalCode_of_lt _ _ _ _ (by rw [hlen₀]; omega),
      getD_evalCode_of_lt _ _ _ _ hwF_lt, hF r hr]
  set vB := evalCode Boolean.interpretation false vA [(Boolean.Op.and, [n + muxBase, wF])]
  have hvB_len : vB.length = n + mBase + 2 := by
    dsimp only [vB]; rw [length_evalCode, hvA_len, List.length_singleton]
  rw [show [(Boolean.Op.or, [n + mBase, n + mBase + 1])] =
      [] ++ [(Boolean.Op.or, [n + mBase, n + mBase + 1])] from rfl,
    evalCode_append_singleton, evalCode_nil,
    show n + (muxBase + 1 + 3 * r) + 2 = vB.length from hvB_len.symm,
    List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  change (vB.getD (n + mBase) false || vB.getD (n + mBase + 1) false) = _
  rw [getD_evalCode_of_lt _ _ _ _ (by rw [hvA_len]; omega), h1_eval, h2_eval]
  cases evalVar x st.var <;> simp only [Bool.false_and, Bool.true_and, Bool.not_false,
    Bool.not_true, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- Semantic correctness of `compileWidthBP`: the compiled De Morgan circuit evaluates to `P.eval`
on every input `x : BitString P.numInputs`. -/
theorem eval_compileWidthBP (P : WidthBPInstance) (x : BitString P.numInputs) :
    (compileWidthBP P).eval Boolean.interpretation x 0 = P.eval x := by
  rw [Circuit.eval_eq_getD _ _ false]
  have hout : ((compileWidthBP P).outputs 0).toNat = (compileWidthBPCode P).2.getD 0 0 := by
    have hcode := congrArg Prod.snd (code_compileWidthBP P)
    simp only [Circuit.code] at hcode
    rw [← hcode, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; decide),
      List.getElem_ofFn]
    rfl
  rw [code_compileWidthBP, hout]
  by_cases hw : P.width = 0
  · simp only [compileWidthBPCode, WidthBPInstance.eval, hw, ↓reduceIte, List.getD_cons_zero]
    rw [show [(Boolean.Op.const false, [])] = [] ++ [(Boolean.Op.const false, [])] from rfl,
      evalCode_append_singleton, evalCode_nil]
    have hidx : (List.ofFn x).length = P.numInputs := List.length_ofFn
    rw [List.getD_append_right _ _ _ _ hidx.le, hidx, Nat.sub_self, List.getD_cons_zero]
    rfl
  · have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw
    let n := P.numInputs
    let w := P.width
    let b := Nat.clog 2 w
    let startMod := P.startState % w
    have hwb : w ≤ 2 ^ b := Nat.le_pow_clog one_lt_two w
    simp only [compileWidthBPCode, WidthBPInstance.eval, hw, ↓reduceIte, List.getD_cons_zero]
    rw [evalCode_append, evalCode_append]
    set v₀ := evalCode Boolean.interpretation false (List.ofFn x)
      [(Boolean.Op.const false, []), (Boolean.Op.const true, [])]
    have hv₀_len : v₀.length = n + 2 := by
      dsimp only [v₀]
      rw [length_evalCode, List.length_ofFn, List.length_cons, List.length_singleton]
    have hv₀_in : ∀ i : Fin n, v₀.getD i.val false = x i := fun i => by
      dsimp only [v₀]
      rw [getD_evalCode_of_lt _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
        List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    have hv₀_cFalse : v₀.getD n false = false := by
      dsimp only [v₀]
      rw [show [(Boolean.Op.const false, []), (Boolean.Op.const true, [])] =
          [(Boolean.Op.const false, [])] ++ [(Boolean.Op.const true, [])] from rfl,
        evalCode_append, getD_evalCode_of_lt _ _ _ _
          (by rw [length_evalCode, List.length_ofFn, List.length_singleton]; omega),
        show [(Boolean.Op.const false, [])] = [] ++ [(Boolean.Op.const false, [])] from rfl,
        evalCode_append_singleton, evalCode_nil]
      have hlen : (List.ofFn x).length = n := List.length_ofFn
      rw [← hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      rfl
    have hv₀_cTrue : v₀.getD (n + 1) false = true := by
      dsimp only [v₀]
      rw [show [(Boolean.Op.const false, []), (Boolean.Op.const true, [])] =
          [(Boolean.Op.const false, [])] ++ [(Boolean.Op.const true, [])] from rfl,
        evalCode_append_singleton]
      have hlen : (evalCode Boolean.interpretation false (List.ofFn x)
          [(Boolean.Op.const false, [])]).length = n + 1 := by
        rw [length_evalCode, List.length_ofFn, List.length_singleton]
      rw [← hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      rfl
    have hsteps : ∀ k ≤ P.steps.length,
        let vk := evalCode Boolean.interpretation false v₀
          (((P.steps.take k).zipIdx).flatMap fun p => bpStepGates n w b startMod p.1 p.2)
        vk.length = n + (2 + k * bpStepGateCount w b) ∧
        ∀ r < b, vk.getD (bpStateWire n w b startMod k r) false =
          (evalWidthBPSteps w (P.steps.take k) x startMod).testBit r := by
      intro k hk
      induction k with
      | zero =>
        dsimp only
        rw [List.take_zero, List.zipIdx_nil, List.flatMap_nil, evalCode_nil]
        simp only [Nat.zero_mul, Nat.add_zero, evalWidthBPSteps, List.foldl_nil]
        refine ⟨hv₀_len, fun r _ => ?_⟩
        simp only [bpStateWire]
        split_ifs with hbit
        · rw [hv₀_cTrue, hbit]
        · rw [hv₀_cFalse, Bool.eq_false_iff.2 hbit]
      | succ k ih =>
        obtain ⟨hlen_k, hcur_k⟩ := ih (by omega)
        have hklt : k < P.steps.length := by omega
        have htake : P.steps.take (k + 1) = P.steps.take k ++ [P.steps[k]] :=
          List.take_succ_eq_append_getElem hklt
        have hzip_succ : (P.steps.take (k + 1)).zipIdx =
            (P.steps.take k).zipIdx ++ [(P.steps[k], k)] := by
          rw [htake, List.zipIdx_append, List.length_take, Nat.min_eq_left (by omega)]
          simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
        set vk := evalCode Boolean.interpretation false v₀
          (((P.steps.take k).zipIdx).flatMap fun p => bpStepGates n w b startMod p.1 p.2)
        have hstep_eq : evalCode Boolean.interpretation false v₀
            (((P.steps.take (k + 1)).zipIdx).flatMap fun p => bpStepGates n w b startMod p.1 p.2) =
            evalCode Boolean.interpretation false vk (bpStepGates n w b startMod P.steps[k] k) := by
          rw [hzip_succ, List.flatMap_append, List.flatMap_singleton, evalCode_append]
        have hlen_succ :
            (evalCode Boolean.interpretation false vk
              (bpStepGates n w b startMod P.steps[k] k)).length =
              n + (2 + (k + 1) * bpStepGateCount w b) := by
          rw [length_evalCode, hlen_k, length_bpStepGates]
          ring
        dsimp only
        rw [hstep_eq]
        refine ⟨hlen_succ, fun r hr => ?_⟩
        rw [htake, evalWidthBPSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := evalWidthBPSteps w (P.steps.take k) x startMod
        have hcur_lt : cur < w := by
          cases htk : P.steps.take k with
          | nil =>
            dsimp only [cur, evalWidthBPSteps]
            rw [htk, List.foldl_nil]
            exact Nat.mod_lt _ hw1
          | cons _ _ =>
            have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < w → evalWidthBPSteps w l x s < w := by
              intro l
              induction l with
              | nil => intro s hs; exact hs
              | cons a l ihl =>
                intro s _
                exact ihl _ (Nat.mod_lt _ hw1)
            exact hmod _ startMod (Nat.mod_lt _ hw1)
        let base := 2 + k * bpStepGateCount w b
        let falseBase := base + b + w * b
        let trueBase := falseBase + b * w
        unfold bpStepGates
        rw [evalCode_append, evalCode_append, evalCode_append, evalCode_append]
        set v1 := evalCode Boolean.interpretation false vk (bpNegGates n w b startMod k)
        have hv1_len : v1.length = n + (base + b) := by
          dsimp only [v1, base]; rw [length_evalCode, hlen_k, length_bpNegGates]; omega
        have hv1_cTrue : v1.getD (n + 1) false = true := by
          dsimp only [v1]
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen_k]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hv₀_len]; omega), hv₀_cTrue]
        have hv1_cur : ∀ j < b, v1.getD (bpStateWire n w b startMod k j) false = cur.testBit j :=
          fun j hj => by
            dsimp only [v1]
            rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen_k]; exact bpStateWire_lt hj)]
            exact hcur_k j hj
        have hv1_neg : ∀ j < b, v1.getD (n + base + j) false = !(cur.testBit j) := fun j hj =>
          getD_evalCode_bpNegGates hlen_k hcur_k hj
        set v2 := evalCode Boolean.interpretation false v1 (bpMintermGates n w b startMod k base)
        have hv2_len : v2.length = n + falseBase := by
          dsimp only [v2, falseBase]; rw [length_evalCode, hv1_len, length_bpMintermGates]; omega
        have hv2_cFalse : v2.getD n false = false := by
          dsimp only [v2, v1]
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hv1_len]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hlen_k]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hv₀_len]; omega), hv₀_cFalse]
        have hv2_eq : ∀ s < w, v2.getD (bpEqWire n b base s) false = decide (cur = s) :=
          fun s hs => getD_evalCode_bpMintermGates hv1_len le_rfl hv1_cTrue hwb hcur_lt hv1_cur
            hv1_neg hs
        set v3 := evalCode Boolean.interpretation false v2
          (bpTabGates n w b base P.steps[k].mapFalse falseBase)
        have hv3_len : v3.length = n + trueBase := by
          dsimp only [v3, trueBase]; rw [length_evalCode, hv2_len, length_bpTabGates]; omega
        have hv3_cFalse : v3.getD n false = false := by
          dsimp only [v3]; rw [getD_evalCode_of_lt _ _ _ _ (by rw [hv2_len]; omega), hv2_cFalse]
        have hv3_eq : ∀ s < w, v3.getD (bpEqWire n b base s) false = decide (cur = s) :=
          fun s hs => by
            dsimp only [v3]
            rw [getD_evalCode_of_lt _ _ _ _
              (by rw [hv2_len]; exact bpEqWire_lt (by omega : 2 ≤ base) hs)]
            exact hv2_eq s hs
        set v4 := evalCode Boolean.interpretation false v3
          (bpTabGates n w b base P.steps[k].mapTrue trueBase)
        have hv4_len : v4.length = n + (base + b + w * b + b * w + b * w) := by
          dsimp only [v4]; rw [length_evalCode, hv3_len, length_bpTabGates]
          dsimp only [trueBase, falseBase]; omega
        have hv4_in : ∀ i : Fin n, v4.getD i.val false = x i := fun i => by
          dsimp only [v4, v3, v2, v1]
          rw [getD_evalCode_of_lt _ _ _ _ (by rw [hv3_len]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hv2_len]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hv1_len]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hlen_k]; omega),
            getD_evalCode_of_lt _ _ _ _ (by rw [hv₀_len]; omega), hv₀_in i]
        have hv4_cFalse : v4.getD n false = false := by
          dsimp only [v4]; rw [getD_evalCode_of_lt _ _ _ _ (by rw [hv3_len]; omega), hv3_cFalse]
        have hv4_F : ∀ j < b, v4.getD (n + falseBase + j * w + w - 1) false =
            (P.steps[k].mapFalse.getD cur 0 % w).testBit j := fun j hj => by
          have hltF : n + falseBase + j * w + w - 1 < v3.length := by
            have hmul : j * w + w ≤ b * w := by
              calc j * w + w = (j + 1) * w := by ring
                _ ≤ b * w := Nat.mul_le_mul_right w hj
            rw [hv3_len]
            dsimp only [trueBase, falseBase] at hmul ⊢
            omega
          dsimp only [v4]
          rw [getD_evalCode_of_lt _ _ _ _ hltF]
          exact getD_evalCode_bpTabGates hw1 (by omega) le_rfl hv2_len hv2_cFalse hcur_lt hv2_eq
            P.steps[k].mapFalse hj
        have hv4_T : ∀ j < b, v4.getD (n + trueBase + j * w + w - 1) false =
            (P.steps[k].mapTrue.getD cur 0 % w).testBit j := fun j hj =>
          getD_evalCode_bpTabGates hw1 (by omega) (Nat.le_add_right _ _)
            hv3_len hv3_cFalse hcur_lt hv3_eq P.steps[k].mapTrue hj
        have hmux := getD_evalCode_bpMuxGates (x := x) hw1 (by omega) P.steps[k] hv4_len hv4_in
          hv4_cFalse hv4_F hv4_T hr
        have hstep_val :
            (if evalVar x P.steps[k].var then P.steps[k].mapTrue.getD cur 0 % w
              else P.steps[k].mapFalse.getD cur 0 % w) =
              P.steps[k].nextState w (evalVar x P.steps[k].var) cur := by
          unfold WidthBPStep.nextState
          split_ifs <;> rfl
        rw [hstep_val] at hmux
        exact hmux
    obtain ⟨hlen_L, hcur_L⟩ := hsteps P.steps.length le_rfl
    rw [List.take_length] at hlen_L hcur_L
    set vL := evalCode Boolean.interpretation false v₀
      (P.steps.zipIdx.flatMap fun p => bpStepGates n w b startMod p.1 p.2)
    set fin := evalWidthBPSteps w P.steps x startMod
    have hfin_lt : fin < w := by
      have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < w → evalWidthBPSteps w l x s < w := by
        intro l
        induction l with
        | nil => intro s hs; exact hs
        | cons a l ihl => intro s _; exact ihl _ (Nat.mod_lt _ hw1)
      exact hmod P.steps startMod (Nat.mod_lt _ hw1)
    let fBase := 2 + P.steps.length * bpStepGateCount w b
    unfold bpFinalGates
    rw [evalCode_append, evalCode_append]
    set u1 := evalCode Boolean.interpretation false vL (bpNegGates n w b startMod P.steps.length)
    have hu1_len : u1.length = n + (fBase + b) := by
      dsimp only [u1, fBase]; rw [length_evalCode, hlen_L, length_bpNegGates]; omega
    have hu1_cTrue : u1.getD (n + 1) false = true := by
      dsimp only [u1]
      rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen_L]; omega),
        getD_evalCode_of_lt _ _ _ _ (by rw [hv₀_len]; omega), hv₀_cTrue]
    have hu1_cur : ∀ j < b, u1.getD (bpStateWire n w b startMod P.steps.length j) false =
        fin.testBit j := fun j hj => by
      dsimp only [u1]
      rw [getD_evalCode_of_lt _ _ _ _ (by rw [hlen_L]; exact bpStateWire_lt hj)]
      exact hcur_L j hj
    have hu1_neg : ∀ j < b, u1.getD (n + fBase + j) false = !(fin.testBit j) := fun j hj =>
      getD_evalCode_bpNegGates hlen_L hcur_L hj
    set u2 := evalCode Boolean.interpretation false u1
      (bpMintermGates n w b startMod P.steps.length fBase)
    have hu2_len : u2.length = n + (fBase + b + w * b) := by
      dsimp only [u2]; rw [length_evalCode, hu1_len, length_bpMintermGates]; omega
    have hu2_cFalse : u2.getD n false = false := by
      dsimp only [u2, u1]
      rw [getD_evalCode_of_lt _ _ _ _ (by rw [hu1_len]; omega),
        getD_evalCode_of_lt _ _ _ _ (by rw [hlen_L]; omega),
        getD_evalCode_of_lt _ _ _ _ (by rw [hv₀_len]; omega), hv₀_cFalse]
    have hu2_eq : ∀ s < w, u2.getD (bpEqWire n b fBase s) false = decide (fin = s) :=
      fun s hs => getD_evalCode_bpMintermGates hu1_len le_rfl hu1_cTrue hwb hfin_lt hu1_cur
        hu1_neg hs
    have hu2_lt : ∀ s < w, bpEqWire n b fBase s < u2.length := fun s hs => by
      rw [hu2_len]; exact bpEqWire_lt (by omega : 2 ≤ fBase) hs
    have hidx : n + fBase + b + w * b + w - 1 = n + (fBase + b + w * b) + w - 1 := by omega
    rw [hidx]
    exact getD_evalCode_orScan (wireOf := bpEqWire n b fBase)
      (pred := fun s => P.acceptStates.any (· == s)) hw1 (by dsimp only [fBase]; omega)
      hu2_len hu2_cFalse hu2_lt hfin_lt hu2_eq

/-- Exact `#SAT` preservation of `compileWidthBP`. -/
theorem satCount_compileWidthBP (P : WidthBPInstance) :
    (compileWidthBP P).satCount Boolean.interpretation = P.satCount := by
  simp only [Circuit.satCount, WidthBPInstance.satCount]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, eval_compileWidthBP]

/-! #### Polynomial-time computability of `compileWidthBP` and `#WidthBP-SAT` -/

private theorem computableInPolyTime_bpStepGateCount :
    ComputableInPolyTime (fun P : WidthBPInstance => bpStepGateCount P.width (Nat.clog 2 P.width))
      encWidthBPInstance encUnary := by
  open ComputableInPolyTime in
  have h_w : ComputableInPolyTime (fun P : WidthBPInstance => P.width)
      encWidthBPInstance encUnary := encWidthBPInstance_width_polyTime id'
  have h_b : ComputableInPolyTime (fun P : WidthBPInstance => Nat.clog 2 P.width)
      encWidthBPInstance encUnary := (unary_clog_const 2).comp h_w
  unfold bpStepGateCount
  exact unary_add' (unary_add' (unary_mul' (unary_mul' (const 3) h_w) h_b)
    (unary_mul' (const 4) h_b)) (const 1)

private theorem computableInPolyTime_bpStateWire :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpStateWire q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) encNat := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance encUnary) encUnary
  have hP : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.1)
      encQ encWidthBPInstance := (fst _ _).fst'
  have ht : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.2)
      encQ encUnary := (fst _ _).snd'
  have hr : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.2)
      encQ encUnary := snd _ _
  have hn : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.1.numInputs)
      encQ encUnary := encWidthBPInstance_numInputs_polyTime hP
  have hw : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.1.width)
      encQ encUnary := encWidthBPInstance_width_polyTime hP
  have hb : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => Nat.clog 2 q.1.1.width)
      encQ encUnary := (unary_clog_const 2).comp hw
  have hsc : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ => bpStepGateCount q.1.1.width (Nat.clog 2 q.1.1.width))
      encQ encUnary := computableInPolyTime_bpStepGateCount.comp hP
  have hsmod : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.1.startState % q.1.1.width) encQ encNat :=
    binary_mod' (encWidthBPInstance_startState_polyTime hP) (unary_to_binary.comp hw)
  have ht0 : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.2 == 0)
      encQ encBool := unary_beq ht (const 0)
  have hbit : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ => (q.1.1.startState % q.1.1.width).testBit q.2)
      encQ encBool := binary_testBit hsmod hr
  have hbr0 : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        if (q.1.1.startState % q.1.1.width).testBit q.2 then q.1.1.numInputs + 1
        else q.1.1.numInputs) encQ encNat :=
    unary_to_binary.comp (hbit.ite (unary_add' hn (const 1)) hn)
  have hbrS_u : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        q.1.1.numInputs + (2 + (q.1.2 - 1) * bpStepGateCount q.1.1.width
          (Nat.clog 2 q.1.1.width) + Nat.clog 2 q.1.1.width +
          3 * q.1.1.width * Nat.clog 2 q.1.1.width + 3 * q.2 + 3)) encQ encUnary :=
    unary_add' hn (unary_add' (unary_add' (unary_add' (unary_add'
      (unary_add' (const 2) (unary_mul' (unary_sub.comp (ht.prod (const 1))) hsc))
      hb) (unary_mul' (unary_mul' (const 3) hw) hb)) (unary_mul' (const 3) hr)) (const 3))
  have hite := ht0.ite hbr0 (unary_to_binary.comp hbrS_u)
  convert hite using 1
  funext ⟨⟨P, t⟩, r⟩
  cases t <;> rfl

private theorem computableInPolyTime_bpNegGates :
    ComputableInPolyTime
      (fun q : WidthBPInstance × ℕ =>
        bpNegGates q.1.numInputs q.1.width (Nat.clog 2 q.1.width)
          (q.1.startState % q.1.width) q.2)
      (encProd encWidthBPInstance encUnary) (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  unfold bpNegGates
  have hb : ComputableInPolyTime (fun q : WidthBPInstance × ℕ => Nat.clog 2 q.1.width)
      (encProd encWidthBPInstance encUnary) encUnary :=
    (unary_clog_const 2).comp (encWidthBPInstance_width_polyTime (fst _ _))
  refine mapWithInput (range.comp hb) ?_
  have h_op : ComputableInPolyTime (fun _ : (WidthBPInstance × ℕ) × ℕ => Boolean.Op.not)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) Boolean.encOp := const Boolean.Op.not
  have h_args : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        [bpStateWire q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2])
      (encProd (encProd encWidthBPInstance encUnary) encUnary) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (computableInPolyTime_bpStateWire.prod (const []))
  exact h_op.prod h_args

private theorem computableInPolyTime_bpMintermGates :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpMintermGates q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance encUnary) encUnary
  unfold bpMintermGates
  have hwQ : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.1.width)
      encQ encUnary := encWidthBPInstance_width_polyTime (fst _ _).fst'
  refine flatMapWithInput (range.comp hwQ) ?_
  have hbS : ComputableInPolyTime
      (fun q : ((WidthBPInstance × ℕ) × ℕ) × ℕ => Nat.clog 2 q.1.1.1.width)
      (encProd encQ encUnary) encUnary :=
    (unary_clog_const 2).comp (encWidthBPInstance_width_polyTime (fst _ _).fst'.fst')
  refine mapWithInput (range.comp hbS) ?_
  let encR := encProd (encProd encQ encUnary) encUnary
  have hP : ComputableInPolyTime (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1)
      encR encWidthBPInstance := (fst _ _).fst'.fst'.fst'
  have hn : ComputableInPolyTime
      (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1.numInputs)
      encR encUnary := encWidthBPInstance_numInputs_polyTime hP
  have hb : ComputableInPolyTime
      (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => Nat.clog 2 x.1.1.1.1.width)
      encR encUnary := (unary_clog_const 2).comp (encWidthBPInstance_width_polyTime hP)
  have hbase : ComputableInPolyTime (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2)
      encR encUnary := (fst _ _).fst'.snd'
  have hs : ComputableInPolyTime (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.2)
      encR encUnary := (fst _ _).snd'
  have hr : ComputableInPolyTime (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.2)
      encR encUnary := snd _ _
  have h_op : ComputableInPolyTime
      (fun _ : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => Boolean.Op.and) encR Boolean.encOp :=
    const Boolean.Op.and
  have h_prev_u : ComputableInPolyTime
      (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ =>
        let mBase := x.1.1.2 + Nat.clog 2 x.1.1.1.1.width + x.1.2 * Nat.clog 2 x.1.1.1.1.width
        if x.2 == 0 then x.1.1.1.1.numInputs + 1 else x.1.1.1.1.numInputs + mBase + x.2 - 1)
      encR encUnary := by
    have hmBase := unary_add' (unary_add' hbase hb) (unary_mul' hs hb)
    exact (unary_beq hr (const 0)).ite (unary_add' hn (const 1))
      (unary_sub.comp ((unary_add' (unary_add' hn hmBase) hr).prod (const 1)))
  have h_prev := unary_to_binary.comp h_prev_u
  have hbit : ComputableInPolyTime
      (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.2.testBit x.2) encR encBool :=
    binary_testBit (unary_to_binary.comp hs) hr
  have hsw : ComputableInPolyTime
      (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ =>
        bpStateWire x.1.1.1.1.numInputs x.1.1.1.1.width (Nat.clog 2 x.1.1.1.1.width)
          (x.1.1.1.1.startState % x.1.1.1.1.width) x.1.1.1.2 x.2) encR encNat :=
    computableInPolyTime_bpStateWire.comp (((fst _ _).fst'.fst').prod hr)
  have hneg : ComputableInPolyTime
      (fun x : (((WidthBPInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1.numInputs + x.1.1.2 + x.2)
      encR encNat := unary_to_binary.comp (unary_add' (unary_add' hn hbase) hr)
  have h_lit := hbit.ite hsw hneg
  exact h_op.prod ((ComputableInPolyTime.cons encNat).comp
    (h_prev.prod ((ComputableInPolyTime.cons encNat).comp (h_lit.prod (const [])))))

private theorem computableInPolyTime_bpEqWire :
    ComputableInPolyTime
      (fun q : ((WidthBPInstance × ℕ) × ℕ) =>
        bpEqWire q.1.1.numInputs (Nat.clog 2 q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) encNat := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance encUnary) encUnary
  have hP : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.1)
      encQ encWidthBPInstance := (fst _ _).fst'
  have hn := encWidthBPInstance_numInputs_polyTime hP
  have hb := (unary_clog_const 2).comp (encWidthBPInstance_width_polyTime hP)
  have hbase : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.2)
      encQ encUnary := (fst _ _).snd'
  have hs : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.2)
      encQ encUnary := snd _ _
  have hu : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpEqWire q.1.1.numInputs (Nat.clog 2 q.1.1.width) q.1.2 q.2) encQ encUnary := by
    unfold bpEqWire
    exact (unary_beq hb (const 0)).ite (unary_add' hn (const 1))
      (unary_sub.comp ((unary_add' (unary_add' (unary_add' (unary_add' hn hbase) hb)
        (unary_mul' hs hb)) hb).prod (const 1)))
  exact unary_to_binary.comp hu

private theorem computableInPolyTime_bpTabGates :
    ComputableInPolyTime
      (fun q : ((WidthBPInstance × ℕ) × List ℕ) × ℕ =>
        bpTabGates q.1.1.1.numInputs q.1.1.1.width (Nat.clog 2 q.1.1.1.width)
          q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encWidthBPInstance encUnary) (encList encNat)) encUnary)
      (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd (encProd encWidthBPInstance encUnary) (encList encNat)) encUnary
  unfold bpTabGates
  have hbQ : ComputableInPolyTime
      (fun q : ((WidthBPInstance × ℕ) × List ℕ) × ℕ => Nat.clog 2 q.1.1.1.width) encQ encUnary :=
    (unary_clog_const 2).comp (encWidthBPInstance_width_polyTime (fst _ _).fst'.fst')
  refine flatMapWithInput (range.comp hbQ) ?_
  have hwR : ComputableInPolyTime
      (fun q : (((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1.width)
      (encProd encQ encUnary) encUnary :=
    encWidthBPInstance_width_polyTime (fst _ _).fst'.fst'.fst'
  refine mapWithInput (range.comp hwR) ?_
  let encS := encProd (encProd encQ encUnary) encUnary
  have hP : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1.1)
      encS encWidthBPInstance := (fst _ _).fst'.fst'.fst'.fst'
  have hn := encWidthBPInstance_numInputs_polyTime hP
  have hw := encWidthBPInstance_width_polyTime hP
  have htbl : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2)
      encS (encList encNat) := (fst _ _).fst'.fst'.snd'
  have htabBase : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2)
      encS encUnary := (fst _ _).fst'.snd'
  have hr : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => x.1.2)
      encS encUnary := (fst _ _).snd'
  have hs : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => x.2)
      encS encUnary := snd _ _
  have h_op : ComputableInPolyTime
      (fun _ : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => Boolean.Op.or)
      encS Boolean.encOp := const Boolean.Op.or
  have h_prev_u : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        let rBase := x.1.1.2 + x.1.2 * x.1.1.1.1.1.width
        if x.2 == 0 then x.1.1.1.1.1.numInputs else x.1.1.1.1.1.numInputs + rBase + x.2 - 1)
      encS encUnary :=
    (unary_beq hs (const 0)).ite hn
      (unary_sub.comp ((unary_add' (unary_add' hn (unary_add' htabBase (unary_mul' hr hw))) hs).prod
        (const 1)))
  have h_prev := unary_to_binary.comp h_prev_u
  have hget := listGetDWithInput htbl hs 0
  have hmod := binary_mod' hget (unary_to_binary.comp hw)
  have h_bit := binary_testBit hmod hr
  have h_rhs := h_bit.ite
    (computableInPolyTime_bpEqWire.comp (((fst _ _).fst'.fst'.fst').prod hs))
    (unary_to_binary.comp hn)
  exact h_op.prod ((ComputableInPolyTime.cons encNat).comp
    (h_prev.prod ((ComputableInPolyTime.cons encNat).comp (h_rhs.prod (const [])))))

private theorem computableInPolyTime_bpMuxVarWire :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep =>
        if q.2.var < q.1.1.numInputs then q.2.var else q.1.1.numInputs)
      (encProd (encProd encWidthBPInstance encUnary) encWidthBPStep) encNat := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance encUnary) encWidthBPStep
  have hP : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × WidthBPStep => q.1.1)
      encQ encWidthBPInstance := (fst _ _).fst'
  have hn := encWidthBPInstance_numInputs_polyTime hP
  have hvar :=
    encWidthBPStep_var_polyTime (snd (encProd encWidthBPInstance encUnary) encWidthBPStep)
  have hlt : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep => decide (q.2.var < q.1.1.numInputs))
      encQ encBool := binary_lt.comp (hvar.prod (unary_to_binary.comp hn))
  exact (hlt.ite hvar (unary_to_binary.comp hn)).of_enc_eq fun q => by
    congr 1
    simp only [decide_eq_true_eq, Function.comp_apply]

private theorem computableInPolyTime_bpMuxGates_row :
    ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        let n := x.1.1.1.numInputs
        let w := x.1.1.1.width
        let b := Nat.clog 2 w
        let base := x.1.1.2
        let r := x.2
        let varWire := if x.1.2.var < n then x.1.2.var else n
        let falseBase := base + b + w * b
        let trueBase := falseBase + b * w
        let muxBase := trueBase + b * w
        let notVarWire := n + muxBase
        let wF := n + falseBase + r * w + w - 1
        let wT := n + trueBase + r * w + w - 1
        let mBase := muxBase + 1 + 3 * r
        [(Boolean.Op.and, [varWire, wT]), (Boolean.Op.and, [notVarWire, wF]),
          (Boolean.Op.or, [n + mBase, n + mBase + 1])])
      (encProd (encProd (encProd encWidthBPInstance encUnary) encWidthBPStep) encUnary)
      (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance encUnary) encWidthBPStep
  let encR := encProd encQ encUnary
  have hPR : ComputableInPolyTime (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ => x.1.1.1)
      encR encWidthBPInstance := (fst _ _).fst'.fst'
  have hnR : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ => x.1.1.1.numInputs)
      encR encUnary := encWidthBPInstance_numInputs_polyTime hPR
  have hwR : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ => x.1.1.1.width)
      encR encUnary := encWidthBPInstance_width_polyTime hPR
  have hbR : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ => Nat.clog 2 x.1.1.1.width)
      encR encUnary := (unary_clog_const 2).comp hwR
  have hbaseR : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ => x.1.1.2)
      encR encUnary := (fst _ _).fst'.snd'
  have hrR : ComputableInPolyTime (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ => x.2)
      encR encUnary := snd _ _
  have hfb : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width)
      encR encUnary := unary_add' (unary_add' hbaseR hbR) (unary_mul' hwR hbR)
  have htb : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
          Nat.clog 2 x.1.1.1.width * x.1.1.1.width)
      encR encUnary := unary_add' hfb (unary_mul' hbR hwR)
  have hmb : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
          Nat.clog 2 x.1.1.1.width * x.1.1.1.width + Nat.clog 2 x.1.1.1.width * x.1.1.1.width)
      encR encUnary := unary_add' htb (unary_mul' hbR hwR)
  have h_vw : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        if x.1.2.var < x.1.1.1.numInputs then x.1.2.var else x.1.1.1.numInputs)
      encR encNat := computableInPolyTime_bpMuxVarWire.comp (fst encQ encUnary)
  have h_wF : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.1.numInputs +
          (x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width) +
          x.2 * x.1.1.1.width + x.1.1.1.width - 1)
      encR encNat := unary_to_binary.comp (unary_sub.comp
    ((unary_add' (unary_add' (unary_add' hnR hfb) (unary_mul' hrR hwR)) hwR).prod (const 1)))
  have h_wT : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.1.numInputs +
          (x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
            Nat.clog 2 x.1.1.1.width * x.1.1.1.width) +
          x.2 * x.1.1.1.width + x.1.1.1.width - 1)
      encR encNat := unary_to_binary.comp (unary_sub.comp
    ((unary_add' (unary_add' (unary_add' hnR htb) (unary_mul' hrR hwR)) hwR).prod (const 1)))
  have h_nvw : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.1.numInputs +
          (x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
            Nat.clog 2 x.1.1.1.width * x.1.1.1.width + Nat.clog 2 x.1.1.1.width * x.1.1.1.width))
      encR encNat := unary_to_binary.comp (unary_add' hnR hmb)
  have hmBase : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
          Nat.clog 2 x.1.1.1.width * x.1.1.1.width + Nat.clog 2 x.1.1.1.width * x.1.1.1.width +
          1 + 3 * x.2)
      encR encUnary := unary_add' (unary_add' hmb (const 1)) (unary_mul' (const 3) hrR)
  have h_m0 : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.1.numInputs +
          (x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
            Nat.clog 2 x.1.1.1.width * x.1.1.1.width + Nat.clog 2 x.1.1.1.width * x.1.1.1.width +
            1 + 3 * x.2))
      encR encNat := unary_to_binary.comp (unary_add' hnR hmBase)
  have h_m1 : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        x.1.1.1.numInputs +
          (x.1.1.2 + Nat.clog 2 x.1.1.1.width + x.1.1.1.width * Nat.clog 2 x.1.1.1.width +
            Nat.clog 2 x.1.1.1.width * x.1.1.1.width + Nat.clog 2 x.1.1.1.width * x.1.1.1.width +
            1 + 3 * x.2) + 1)
      encR encNat := unary_to_binary.comp (unary_add' (unary_add' hnR hmBase) (const 1))
  have hg1 := (const (encIn := encR) (encOut := Boolean.encOp) Boolean.Op.and).prod
    ((ComputableInPolyTime.cons encNat).comp
      (h_vw.prod ((ComputableInPolyTime.cons encNat).comp
        (h_wT.prod (const (encIn := encR) (encOut := encList encNat) [])))))
  have hg2 := (const (encIn := encR) (encOut := Boolean.encOp) Boolean.Op.and).prod
    ((ComputableInPolyTime.cons encNat).comp
      (h_nvw.prod ((ComputableInPolyTime.cons encNat).comp
        (h_wF.prod (const (encIn := encR) (encOut := encList encNat) [])))))
  have hg3 := (const (encIn := encR) (encOut := Boolean.encOp) Boolean.Op.or).prod
    ((ComputableInPolyTime.cons encNat).comp
      (h_m0.prod ((ComputableInPolyTime.cons encNat).comp
        (h_m1.prod (const (encIn := encR) (encOut := encList encNat) [])))))
  exact (ComputableInPolyTime.cons Boolean.encGate).comp
    (hg1.prod ((ComputableInPolyTime.cons Boolean.encGate).comp
      (hg2.prod ((ComputableInPolyTime.cons Boolean.encGate).comp
        (hg3.prod (const (encIn := encR) (encOut := encList Boolean.encGate) []))))))

private theorem computableInPolyTime_bpMuxGates :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep =>
        bpMuxGates q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encWidthBPStep) (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance encUnary) encWidthBPStep
  have hP : ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × WidthBPStep => q.1.1)
      encQ encWidthBPInstance := (fst _ _).fst'
  have hbQ := (unary_clog_const 2).comp (encWidthBPInstance_width_polyTime hP)
  have h_head : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep =>
        (Boolean.Op.not, [if q.2.var < q.1.1.numInputs then q.2.var else q.1.1.numInputs]))
      encQ Boolean.encGate :=
    ((const (encIn := encQ) (encOut := Boolean.encOp) Boolean.Op.not).prod
      ((ComputableInPolyTime.cons encNat).comp
        (computableInPolyTime_bpMuxVarWire.prod
          (const (encIn := encQ) (encOut := encList encNat) [])))).of_enc_eq fun _ => rfl
  have h_tail : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep =>
        let n := q.1.1.numInputs
        let w := q.1.1.width
        let b := Nat.clog 2 w
        let base := q.1.2
        let varWire := if q.2.var < n then q.2.var else n
        let falseBase := base + b + w * b
        let trueBase := falseBase + b * w
        let muxBase := trueBase + b * w
        let notVarWire := n + muxBase
        (List.range b).flatMap fun r =>
          let wF := n + falseBase + r * w + w - 1
          let wT := n + trueBase + r * w + w - 1
          let mBase := muxBase + 1 + 3 * r
          [(Boolean.Op.and, [varWire, wT]), (Boolean.Op.and, [notVarWire, wF]),
            (Boolean.Op.or, [n + mBase, n + mBase + 1])])
      encQ (encList Boolean.encGate) :=
    (flatMapWithInput (range.comp hbQ) computableInPolyTime_bpMuxGates_row).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons Boolean.encGate).comp
    (h_head.prod h_tail)).of_enc_eq fun _ => by congr 1

private theorem computableInPolyTime_bpStepGates :
    ComputableInPolyTime
      (fun q : WidthBPInstance × (WidthBPStep × ℕ) =>
        bpStepGates q.1.numInputs q.1.width (Nat.clog 2 q.1.width)
          (q.1.startState % q.1.width) q.2.1 q.2.2)
      (encProd encWidthBPInstance (encProd encWidthBPStep encUnary))
      (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  let encQ := encProd encWidthBPInstance (encProd encWidthBPStep encUnary)
  have hP : ComputableInPolyTime (fun q : WidthBPInstance × (WidthBPStep × ℕ) => q.1)
      encQ encWidthBPInstance := fst _ _
  have hst : ComputableInPolyTime (fun q : WidthBPInstance × (WidthBPStep × ℕ) => q.2.1)
      encQ encWidthBPStep := (snd _ _).fst'
  have ht : ComputableInPolyTime (fun q : WidthBPInstance × (WidthBPStep × ℕ) => q.2.2)
      encQ encUnary := (snd _ _).snd'
  have hwQ := encWidthBPInstance_width_polyTime hP
  have hbQ := (unary_clog_const 2).comp hwQ
  have hbase :=
    unary_add' (const 2) (unary_mul' ht (computableInPolyTime_bpStepGateCount.comp hP))
  have hfb := unary_add' (unary_add' hbase hbQ) (unary_mul' hwQ hbQ)
  have htb := unary_add' hfb (unary_mul' hbQ hwQ)
  have h1 := computableInPolyTime_bpNegGates.comp (hP.prod ht)
  have h2 := computableInPolyTime_bpMintermGates.comp ((hP.prod ht).prod hbase)
  have h3 := computableInPolyTime_bpTabGates.comp
    (((hP.prod hbase).prod (encWidthBPStep_mapFalse_polyTime hst)).prod hfb)
  have h4 := computableInPolyTime_bpTabGates.comp
    (((hP.prod hbase).prod (encWidthBPStep_mapTrue_polyTime hst)).prod htb)
  have h5 := computableInPolyTime_bpMuxGates.comp ((hP.prod hbase).prod hst)
  unfold bpStepGates
  exact (listAppend Boolean.encGate).comp
    (((listAppend Boolean.encGate).comp
      (((listAppend Boolean.encGate).comp
        (((listAppend Boolean.encGate).comp (h1.prod h2)).prod h3)).prod h4)).prod h5)

private theorem computableInPolyTime_bpFinalGates :
    ComputableInPolyTime
      (fun P : WidthBPInstance =>
        bpFinalGates P.numInputs P.width (Nat.clog 2 P.width) (P.startState % P.width)
          P.steps.length P.acceptStates)
      encWidthBPInstance (encList Boolean.encGate) := by
  open ComputableInPolyTime in
  have hId : ComputableInPolyTime (fun P : WidthBPInstance => P)
      encWidthBPInstance encWidthBPInstance := id'
  have h_w := encWidthBPInstance_width_polyTime hId
  have h_steps := encWidthBPInstance_steps_polyTime hId
  have h_L := (length_list encWidthBPStep).comp h_steps
  have hfBase := unary_add' (const 2) (unary_mul' h_L computableInPolyTime_bpStepGateCount)
  have h1 := computableInPolyTime_bpNegGates.comp (hId.prod h_L)
  have h2 := computableInPolyTime_bpMintermGates.comp ((hId.prod h_L).prod hfBase)
  have h3 : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        let n := P.numInputs; let w := P.width; let b := Nat.clog 2 w
        let fBase := 2 + P.steps.length * bpStepGateCount w b
        let accBase := fBase + b + w * b
        (List.range w).map fun s =>
          let prev := if s == 0 then n else n + accBase + s - 1
          let rhs := if P.acceptStates.any (· == s) then bpEqWire n b fBase s else n
          (Boolean.Op.or, [prev, rhs]))
      encWidthBPInstance (encList Boolean.encGate) := by
    refine mapWithInput (range.comp h_w) ?_
    let encS := encProd encWidthBPInstance encUnary
    have hP : ComputableInPolyTime (fun q : WidthBPInstance × ℕ => q.1)
        encS encWidthBPInstance := fst _ _
    have hs : ComputableInPolyTime (fun q : WidthBPInstance × ℕ => q.2)
        encS encUnary := snd _ _
    have hnS := encWidthBPInstance_numInputs_polyTime hP
    have hwS := encWidthBPInstance_width_polyTime hP
    have hbS := (unary_clog_const 2).comp hwS
    have hfS := hfBase.comp hP
    have haccBase := unary_add' (unary_add' hfS hbS) (unary_mul' hwS hbS)
    have h_op : ComputableInPolyTime (fun _ : WidthBPInstance × ℕ => Boolean.Op.or)
        encS Boolean.encOp := const Boolean.Op.or
    have h_prev := unary_to_binary.comp ((unary_beq hs (const 0)).ite hnS
      (unary_sub.comp ((unary_add' (unary_add' hnS haccBase) hs).prod (const 1))))
    have h_any : ComputableInPolyTime
        (fun q : WidthBPInstance × ℕ => q.1.acceptStates.any (· == q.2)) encS encBool := by
      refine anyWithInput (encWidthBPInstance_acceptStates_polyTime hP) ?_
      exact ComputableInPolyTime.beq (snd _ _) (unary_to_binary.comp (fst _ _).snd')
    have h_rhs := h_any.ite
      (computableInPolyTime_bpEqWire.comp ((hP.prod hfS).prod hs))
      (unary_to_binary.comp hnS)
    exact h_op.prod ((ComputableInPolyTime.cons encNat).comp
      (h_prev.prod ((ComputableInPolyTime.cons encNat).comp
        (h_rhs.prod (const (encIn := encS) (encOut := encList encNat) [])))))
  unfold bpFinalGates
  exact (listAppend Boolean.encGate).comp
    (((listAppend Boolean.encGate).comp (h1.prod h2)).prod h3)

private theorem computableInPolyTime_compileWidthBP :
    ComputableInPolyTime (fun P : WidthBPInstance => (⟨P.numInputs, compileWidthBP P⟩ :
      Σ n, Circuit Boolean.signature n 1)) encWidthBPInstance (Boolean.encCircuit 1) := by
  open ComputableInPolyTime in
  have hcode : ComputableInPolyTime (fun P : WidthBPInstance => (P.numInputs, compileWidthBPCode P))
      encWidthBPInstance (encProd encUnary Boolean.encCode) := by
    have hId : ComputableInPolyTime (fun P : WidthBPInstance => P)
        encWidthBPInstance encWidthBPInstance := id'
    have h_n := encWidthBPInstance_numInputs_polyTime hId
    have h_w := encWidthBPInstance_width_polyTime hId
    have h_b := (unary_clog_const 2).comp h_w
    have h_steps := encWidthBPInstance_steps_polyTime hId
    have h_L := (length_list encWidthBPStep).comp h_steps
    have hfBase := unary_add' (const 2) (unary_mul' h_L computableInPolyTime_bpStepGateCount)
    have h_allSteps : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          P.steps.zipIdx.flatMap fun p =>
            bpStepGates P.numInputs P.width (Nat.clog 2 P.width)
              (P.startState % P.width) p.1 p.2)
        encWidthBPInstance (encList Boolean.encGate) :=
      flatMapWithInput ((zipIdx encWidthBPStep).comp h_steps) computableInPolyTime_bpStepGates
    have h_nonzero : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          let n := P.numInputs; let w := P.width; let b := Nat.clog 2 w
          let L := P.steps.length
          let fBase := 2 + L * bpStepGateCount w b
          let gates := [(Boolean.Op.const false, []), (Boolean.Op.const true, [])] ++
            P.steps.zipIdx.flatMap (fun p => bpStepGates n w b (P.startState % w) p.1 p.2) ++
            bpFinalGates n w b (P.startState % w) L P.acceptStates
          (gates, [n + fBase + b + w * b + w - 1]))
        encWidthBPInstance Boolean.encCode := by
      have hg := (listAppend Boolean.encGate).comp
        (((listAppend Boolean.encGate).comp
          ((const (encIn := encWidthBPInstance) (encOut := encList Boolean.encGate)
            [(Boolean.Op.const false, []), (Boolean.Op.const true, [])]).prod
            h_allSteps)).prod computableInPolyTime_bpFinalGates)
      have hout_u := unary_sub.comp
        ((unary_add' (unary_add' (unary_add' (unary_add' h_n hfBase) h_b)
          (unary_mul' h_w h_b)) h_w).prod (const 1))
      have ho := (ComputableInPolyTime.cons encNat).comp
        ((unary_to_binary.comp hout_u).prod
          (const (encIn := encWidthBPInstance) (encOut := encList encNat) []))
      exact hg.prod ho
    have h_zero : ComputableInPolyTime
        (fun P : WidthBPInstance => ([(Boolean.Op.const false, [])], [P.numInputs]))
        encWidthBPInstance Boolean.encCode :=
      (const (encIn := encWidthBPInstance) (encOut := encList Boolean.encGate) _).prod
        ((ComputableInPolyTime.cons encNat).comp
          ((unary_to_binary.comp h_n).prod
            (const (encIn := encWidthBPInstance) (encOut := encList encNat) [])))
    have h_body : ComputableInPolyTime compileWidthBPCode encWidthBPInstance Boolean.encCode :=
      ((unary_beq h_w (const 0)).ite h_zero h_nonzero).of_enc_eq fun P => by
        congr 1
        unfold compileWidthBPCode
        by_cases hw : P.width = 0
        · simp only [hw, beq_self_eq_true, ↓reduceIte]
        · have hne : (P.width == 0) = false := beq_eq_false_iff_ne.2 hw
          simp only [hw, hne, Bool.false_eq_true, ↓reduceIte]
    exact h_n.prod h_body
  exact hcode.of_enc_eq fun P => by
    rw [Boolean.encCircuit_apply, code_compileWidthBP]

/-- **Native `MultiTapeTM` polynomial-space exact `#SAT` for width-`w` branching programs**:
compiling `P : WidthBPInstance` to an `O(w * ⌈log₂(w + 2)⌉ * (L + 1))`-gate De Morgan circuit and
invoking `ContractionCounting.exists_booleanCircuitSatCounter` computes `P.satCount` in polynomial
space and time `O(2 ^ (A * S / √⌊log₂ (S + 2)⌋) * poly(|enc P|))`, where
`S = P.width * ⌈log₂ (P.width + 2)⌉ * (P.steps.length + 1) + 1`. -/
theorem exists_widthBP_sharpSatCounter :
    ∃ (cnt : WidthBPInstance → ℕ) (A e b : ℕ),
      (∀ P, cnt P = P.satCount) ∧
      ComputableInO cnt encWidthBPInstance encNat
        (fun P =>
          let S := P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1
          2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) *
            ((encWidthBPInstance P).length + 1) ^ e)
        (fun P => ((encWidthBPInstance P).length + 1) ^ b) := by
  obtain ⟨count, A₀, e₀, b₀, hspec, hcountO⟩ :=
    ContractionCounting.exists_booleanCircuitSatCounter
  obtain ⟨d₁, _, hcomp_deg⟩ := computableInPolyTime_compileWidthBP.exists_degree
  obtain ⟨p, q, hcomp_len⟩ := computableInPolyTime_compileWidthBP.polyBounded_length.exists_le
  have hcomp_inO := hcomp_deg.inO
  have htot := hcountO.comp hcomp_inO
  set A : ℕ := 2 * A₀ * (8 * 8 + 14)
  set e : ℕ := max d₁ (q * e₀)
  set b : ℕ := max d₁ (q * b₀)
  refine ⟨fun P => count ⟨P.numInputs, compileWidthBP P⟩, A, e, b,
    fun P => by dsimp only; rw [hspec, satCount_compileWidthBP], ?_⟩
  refine htot.mono (1 + (p + 1) ^ e₀ + (p + 1) ^ b₀ + 1) (fun P => ?_) (fun P => ?_)
  · set Y := (encWidthBPInstance P).length + 1
    set S := P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1
    have hY1 : 1 ≤ Y := Nat.le_add_left 1 _
    have hS1 : 1 ≤ S := Nat.le_add_left 1 _
    have hsz : (compileWidthBP P).size ≤ 8 * S + 8 := by
      have := size_compileWidthBP_le P
      dsimp only [S] at *
      omega
    have hexp :
        A₀ * ((compileWidthBP P).size + 1) / Nat.sqrt (Nat.log 2 ((compileWidthBP P).size + 2)) ≤
          A * S / Nat.sqrt (Nat.log 2 (S + 2)) := by
      have h1 := Nat.mul_succ_div_sqrt_log_two_le (A := A₀) (C := 8) (x := S) hsz
      refine h1.trans (Nat.div_le_div_right ?_)
      dsimp only [A]
      nlinarith
    have hpow : 2 ^ (A₀ * ((compileWidthBP P).size + 1) /
        Nat.sqrt (Nat.log 2 ((compileWidthBP P).size + 2))) ≤
        2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) :=
      Nat.pow_le_pow_right two_pos hexp
    have h1 : Y ^ d₁ ≤ 2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e :=
      (Nat.pow_le_pow_right hY1 (le_max_left _ _)).trans
        (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
    have h2 : ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ e₀ ≤
        (p + 1) ^ e₀ * Y ^ e :=
      (Nat.add_one_pow_le_of_le_mul_pow hY1 (hcomp_len P) e₀).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (le_max_right _ _)))
    have h3 : 2 ^ (A₀ * ((compileWidthBP P).size + 1) /
        Nat.sqrt (Nat.log 2 ((compileWidthBP P).size + 2))) *
        ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ e₀ ≤
        (p + 1) ^ e₀ * (2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e) := by
      calc _ ≤ 2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * ((p + 1) ^ e₀ * Y ^ e) :=
            Nat.mul_le_mul hpow h2
        _ = (p + 1) ^ e₀ * (2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e) := by ring
    calc Y ^ d₁ + 2 ^ (A₀ * ((compileWidthBP P).size + 1) /
          Nat.sqrt (Nat.log 2 ((compileWidthBP P).size + 2))) *
          ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ e₀
        ≤ 2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e +
            (p + 1) ^ e₀ * (2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e) :=
          Nat.add_le_add h1 h3
      _ = (1 + (p + 1) ^ e₀) * (2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e) := by ring
      _ ≤ (1 + (p + 1) ^ e₀ + (p + 1) ^ b₀ + 1) *
            (2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) * Y ^ e + 1) :=
          Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · set Y := (encWidthBPInstance P).length + 1
    have hY1 : 1 ≤ Y := Nat.le_add_left 1 _
    have h1 : Y ^ d₁ ≤ Y ^ b := Nat.pow_le_pow_right hY1 (le_max_left _ _)
    have h2 : ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ b₀ ≤
        (p + 1) ^ b₀ * Y ^ b :=
      (Nat.add_one_pow_le_of_le_mul_pow hY1 (hcomp_len P) b₀).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (le_max_right _ _)))
    calc Y ^ d₁ + ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ b₀
        ≤ Y ^ b + (p + 1) ^ b₀ * Y ^ b := Nat.add_le_add h1 h2
      _ = (1 + (p + 1) ^ b₀) * Y ^ b := by ring
      _ ≤ (1 + (p + 1) ^ e₀ + (p + 1) ^ b₀ + 1) * (Y ^ b + 1) :=
          Nat.mul_le_mul (by omega) (Nat.le_succ _)

end WidthBP

/-! ### Part 4: `k`-pass ordered width-`w` branching programs (`#SAT` & `2^{Ω(m / k)}` bound) -/

section KPassOBDD

/-- Greedily partition a step list into maximal contiguous passes with non-decreasing variable
indices. -/
@[expose] def splitPasses (steps : List WidthBPStep) : List (List WidthBPStep) :=
  (steps.foldl (fun acc st =>
    match acc with
    | [] => [[st]]
    | cur :: rest =>
      match cur with
      | [] => [st] :: rest
      | prev :: _ =>
        if prev.var ≤ st.var then (st :: cur) :: rest
        else [st] :: cur :: rest) []).reverse.map List.reverse

/-- A `WidthBPInstance` is `k`-pass ordered when its step list decomposes into at most `k`
non-decreasing-variable passes. -/
@[expose] def WidthBPInstance.IsKPassOrdered (P : WidthBPInstance) (k : ℕ) : Prop :=
  (splitPasses P.steps).length ≤ k

private def splitPassesRevStep (acc : List (List WidthBPStep)) (st : WidthBPStep) :
    List (List WidthBPStep) :=
  match acc with
  | [] => [[st]]
  | cur :: rest =>
    match cur with
    | [] => [st] :: rest
    | prev :: _ =>
      if prev.var ≤ st.var then (st :: cur) :: rest
      else [st] :: cur :: rest

private theorem flatten_splitPasses (steps : List WidthBPStep) :
    (splitPasses steps).flatten = steps := by
  have hgen : ∀ (acc : List (List WidthBPStep)) (l : List WidthBPStep),
      ((l.foldl splitPassesRevStep acc).reverse.map List.reverse).flatten =
        (acc.reverse.map List.reverse).flatten ++ l := by
    intro acc l
    induction l generalizing acc with
    | nil => simp only [List.foldl_nil, List.append_nil]
    | cons st l ih =>
      rw [List.foldl_cons, ih]
      have hstep : ((splitPassesRevStep acc st).reverse.map List.reverse).flatten =
          (acc.reverse.map List.reverse).flatten ++ [st] := by
        cases acc with
        | nil => rfl
        | cons cur rest =>
          cases cur with
          | nil =>
            simp only [splitPassesRevStep, List.reverse_cons, List.map_append, List.map_singleton,
              List.reverse_nil, List.flatten_append, List.flatten_singleton, List.append_nil]
            rfl
          | cons prev cur' =>
            simp only [splitPassesRevStep]
            split_ifs
            · simp only [List.reverse_cons, List.map_append, List.map_singleton,
                List.flatten_append, List.flatten_singleton, List.append_assoc]
            · simp only [List.reverse_cons, List.map_append, List.map_singleton,
                List.flatten_append, List.flatten_singleton, List.append_assoc]
              rfl
      rw [hstep, List.append_assoc, List.singleton_append]
  have h0 := hgen [] steps
  simp only [List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append] at h0
  exact h0

private theorem pairwise_of_mem_splitPasses (steps : List WidthBPStep) :
    ∀ pass ∈ splitPasses steps, pass.Pairwise fun a b => a.var ≤ b.var := by
  have hgen : ∀ (acc : List (List WidthBPStep)) (l : List WidthBPStep),
      (∀ cur ∈ acc, cur.reverse.Pairwise fun a b => a.var ≤ b.var) →
      ∀ cur ∈ l.foldl splitPassesRevStep acc, cur.reverse.Pairwise fun a b => a.var ≤ b.var := by
    intro acc l
    induction l generalizing acc with
    | nil => intro h; exact h
    | cons st l ih =>
      intro hacc
      rw [List.foldl_cons]
      refine ih (splitPassesRevStep acc st) fun cur hcur => ?_
      cases acc with
      | nil =>
        simp only [splitPassesRevStep, List.mem_singleton] at hcur
        subst hcur
        simp only [List.reverse_singleton, List.pairwise_singleton]
      | cons c rest =>
        cases c with
        | nil =>
          simp only [splitPassesRevStep, List.mem_cons] at hcur
          rcases hcur with rfl | hrest
          · simp only [List.reverse_singleton, List.pairwise_singleton]
          · exact hacc cur (List.mem_cons_of_mem _ hrest)
        | cons prev c' =>
          simp only [splitPassesRevStep] at hcur
          split_ifs at hcur with hle
          · simp only [List.mem_cons] at hcur
            rcases hcur with rfl | hrest
            · have hc := hacc (prev :: c') (List.mem_cons_self ..)
              rw [List.reverse_cons, List.pairwise_append]
              refine ⟨hc, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb
              subst hb
              rw [List.reverse_cons] at hc
              have ha' : a ∈ c'.reverse ++ [prev] := by simpa only [List.reverse_cons] using ha
              rcases List.mem_append.1 ha' with hac | hap
              · exact ((List.pairwise_append.1 hc).2.2 a hac prev
                  (List.mem_singleton_self _)).trans hle
              · simp only [List.mem_singleton] at hap
                subst hap
                exact hle
            · exact hacc cur (List.mem_cons_of_mem _ hrest)
          · simp only [List.mem_cons] at hcur
            rcases hcur with rfl | rfl | hrest
            · simp only [List.reverse_singleton, List.pairwise_singleton]
            · exact hacc (prev :: c') (List.mem_cons_self ..)
            · exact hacc cur (List.mem_cons_of_mem _ hrest)
  intro pass hpass
  simp only [splitPasses, List.mem_map, List.mem_reverse] at hpass
  obtain ⟨cur, hcur, rfl⟩ := hpass
  exact hgen [] steps (fun _ h => nomatch h) cur hcur

private theorem sorted_pass_split (n : ℕ) {pass : List WidthBPStep}
    (hsort : pass.Pairwise fun a b => a.var ≤ b.var) :
    pass = (List.range n).flatMap (fun i => pass.filter fun st => st.var == i) ++
      pass.filter fun st => decide (n ≤ st.var) := by
  have hpart : ∀ (m : ℕ) (l : List WidthBPStep),
      l.Pairwise (fun a b => a.var ≤ b.var) →
      l = l.filter (fun st => decide (st.var < m)) ++ l.filter (fun st => decide (m ≤ st.var)) := by
    intro m l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨ha_le, hl'⟩ := List.pairwise_cons.1 hl
      simp only [List.filter_cons]
      by_cases hlt : a.var < m
      · have hge : ¬ m ≤ a.var := by omega
        simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.cons_append]
        exact congrArg (a :: ·) (ih hl')
      · have hge : m ≤ a.var := by omega
        have hnone : l.filter (fun st => decide (st.var < m)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := ha_le b hb
          simp only [decide_eq_true_eq]
          omega
        have hall : l.filter (fun st => decide (m ≤ st.var)) = l := by
          rw [List.filter_eq_self]
          intro b hb
          have := ha_le b hb
          simp only [decide_eq_true_eq]
          omega
        simp only [hlt, hge, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          hnone, hall, List.nil_append]
  induction n with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.nil_append, Nat.zero_le, decide_true,
      List.filter_true]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    conv_lhs => rw [ih]
    congr 1
    set tail := pass.filter fun st => decide (n ≤ st.var)
    have htail_sort : tail.Pairwise fun a b => a.var ≤ b.var :=
      hsort.sublist List.filter_sublist
    have h1 := hpart (n + 1) tail htail_sort
    have hleft : tail.filter (fun st => decide (st.var < n + 1)) =
        pass.filter fun st => st.var == n := by
      dsimp only [tail]
      rw [List.filter_filter]
      refine List.filter_congr fun st _ => ?_
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]
      omega
    have hright : tail.filter (fun st => decide (n + 1 ≤ st.var)) =
        pass.filter fun st => decide (n + 1 ≤ st.var) := by
      dsimp only [tail]
      rw [List.filter_filter]
      refine List.filter_congr fun st _ => ?_
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega
    rw [hleft, hright] at h1
    exact h1

/-! #### Base-`w` tuple encoding and `k`-pass pull-DP exact `#SAT` -/

private def decodeDigit (w code p : ℕ) : ℕ :=
  (code / w ^ p) % w

private def encodeDigits (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + w * encodeDigits w k fun i => f (i + 1)

private theorem encodeDigits_lt {w : ℕ} (k : ℕ) {f : ℕ → ℕ} (hf : ∀ p < k, f p < w) :
    encodeDigits w k f < w ^ k := by
  induction k generalizing f with
  | zero => simp only [encodeDigits, pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    simp only [encodeDigits, pow_succ']
    have h0 : f 0 < w := hf 0 (Nat.zero_lt_succ k)
    have hrest : encodeDigits w k (fun i => f (i + 1)) < w ^ k :=
      ih fun p hp => hf (p + 1) (Nat.succ_lt_succ hp)
    have hle : encodeDigits w k (fun i => f (i + 1)) + 1 ≤ w ^ k := hrest
    have hmul : w * (encodeDigits w k (fun i => f (i + 1)) + 1) ≤ w * w ^ k :=
      Nat.mul_le_mul_left w hle
    nlinarith

private theorem foldl_congr_mem {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h init a (List.mem_cons_self ..)]
    exact ih fun b x hx => h b x (List.mem_cons_of_mem _ hx)

private theorem sum_map_range_eq_sum_fin (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ u : Fin N, f u.val := by
  induction N with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem decodeDigit_encodeDigits {w : ℕ} (k : ℕ) {f : ℕ → ℕ}
    (hf : ∀ p < k, f p < w) {p : ℕ} (hp : p < k) :
    decodeDigit w (encodeDigits w k f) p = f p := by
  induction k generalizing f p with
  | zero => omega
  | succ k ih =>
    have h0 : f 0 < w := hf 0 (Nat.zero_lt_succ k)
    have hw : 0 < w := Nat.zero_lt_of_lt h0
    cases p with
    | zero =>
      simp only [decodeDigit, encodeDigits, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0]
    | succ p =>
      simp only [decodeDigit, encodeDigits, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hp)

private theorem encodeDigits_decodeDigit {w : ℕ} (k : ℕ) {code : ℕ}
    (hc : code < w ^ k) :
    encodeDigits w k (decodeDigit w code) = code := by
  induction k generalizing code with
  | zero =>
    simp only [pow_zero] at hc
    simp only [encodeDigits]
    omega
  | succ k ih =>
    simp only [encodeDigits, decodeDigit, pow_zero, Nat.div_one]
    have hshift : (fun i => (code / w ^ (i + 1)) % w) = decodeDigit w (code / w) := by
      funext i
      simp only [decodeDigit, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hshift, ih (Nat.div_lt_of_lt_mul (by simpa only [pow_succ'] using hc))]
    rw [Nat.mod_add_div]

private def passBucketStep (w₀ : ℕ) (pass : List WidthBPStep) (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  (pass.filter fun st => st.var == i).foldl (fun s st => st.nextState w₀ bit s) u

private def passTailStep (w₀ n : ℕ) (pass : List WidthBPStep) (u : ℕ) : ℕ :=
  (pass.filter fun st => decide (n ≤ st.var)).foldl (fun s st => st.nextState w₀ false s) u

private def advanceCode (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  encodeDigits w k fun p => passBucketStep P.width (passes.getD p []) i bit (decodeDigit w u p)

private def tailCode (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (u : ℕ) : ℕ :=
  encodeDigits w k fun p => passTailStep P.width P.numInputs (passes.getD p []) (decodeDigit w u p)

private def kPassDPStep (k w : ℕ) (par : WidthBPInstance × List (List WidthBPStep))
    (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 + 1, (List.range (w ^ k)).map fun v =>
    ((List.range (w ^ k)).map fun u =>
      (if advanceCode k w par.1 par.2 st.1 false u == v then st.2.getD u 0 else 0) +
      (if advanceCode k w par.1 par.2 st.1 true u == v then st.2.getD u 0 else 0)).sum)

private def kPassCountForBnd (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (bnd : ℕ) : ℕ :=
  if (List.range (k - 1)).all (fun p => decide (decodeDigit w bnd p < P.width)) then
    let initCode := encodeDigits w k fun p =>
      if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1)
    let dp0 := (List.range (w ^ k)).map fun v => if v == initCode then 1 else 0
    let dpN := ((kPassDPStep k w (P, passes))^[P.numInputs] (0, dp0)).2
    ((List.range (w ^ k)).map fun u =>
      let u' := tailCode k w P passes u
      let okBnd := (List.range (k - 1)).all fun p =>
        decodeDigit w u' p == decodeDigit w bnd p
      let okAcc := P.acceptStates.any (· == decodeDigit w u' (k - 1))
      if okBnd && okAcc then dpN.getD u 0 else 0).sum
  else 0

private def kPassSatCount (k w : ℕ) (P : WidthBPInstance) : ℕ :=
  if P.width == 0 then 0
  else if k == 0 then
    if P.acceptStates.any (· == P.startState % P.width) then 2 ^ P.numInputs else 0
  else
    let passes := splitPasses P.steps
    ((List.range (w ^ (k - 1))).map fun bnd => kPassCountForBnd k w P passes bnd).sum

private theorem passTailStep_lt {w₀ n : ℕ} (hw₀ : 1 ≤ w₀) (pass : List WidthBPStep)
    {u : ℕ} (hu : u < w₀) :
    passTailStep w₀ n pass u < w₀ := by
  unfold passTailStep
  generalize pass.filter (fun st => decide (n ≤ st.var)) = l
  induction l generalizing u with
  | nil => exact hu
  | cons st l ih => exact ih (Nat.mod_lt _ hw₀)

private theorem kPassDPStep_spec {k w : ℕ} (P : WidthBPInstance)
    (hw₀ : 1 ≤ P.width) (hwle : P.width ≤ w)
    (passes : List (List WidthBPStep))
    (startF : ℕ → ℕ) (hstart : ∀ p < k, startF p < P.width) :
    let initCode := encodeDigits w k startF
    let dp0 := (List.range (w ^ k)).map fun v => if v == initCode then 1 else 0
    ∀ i ≤ P.numInputs,
      ((kPassDPStep k w (P, passes))^[i] (0, dp0)).1 = i ∧
      ((kPassDPStep k w (P, passes))^[i] (0, dp0)).2.length = w ^ k ∧
      ∀ v < w ^ k,
        ((kPassDPStep k w (P, passes))^[i] (0, dp0)).2.getD v 0 =
          #{x : BitString i |
            encodeDigits w k (fun p =>
              evalWidthBPSteps P.width
                ((List.range i).flatMap fun j => (passes.getD p []).filter fun st => st.var == j)
                x (startF p)) = v} := by
  intro initCode dp0 i hi
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, dp0, List.length_map, List.length_range, true_and]
    intro v hv
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv),
      List.getElem_map, List.getElem_range]
    have hfilt : #{x : BitString 0 |
        encodeDigits w k (fun p =>
          evalWidthBPSteps P.width [] x (startF p)) = v} = if v == initCode then 1 else 0 := by
      have heq : (fun p => evalWidthBPSteps P.width [] (fun a : Fin 0 => a.elim0) (startF p)) =
          startF := rfl
      by_cases hv0 : v = initCode
      · subst hv0
        simp only [beq_self_eq_true, ↓reduceIte, evalWidthBPSteps, List.foldl_nil,
          show encodeDigits w k startF = initCode from rfl, filter_true, card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero]
      · have hne : (v == initCode) = false := beq_eq_false_iff_ne.2 hv0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, evalWidthBPSteps, List.foldl_nil,
          show encodeDigits w k startF = initCode from rfl, Ne.symm hv0, filter_false, card_empty]
    simpa only [List.range_zero, List.flatMap_nil] using hfilt.symm
  | succ i ih =>
    obtain ⟨hidx, hlen, hdp⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (kPassDPStep k w (P, passes))^[i] (0, dp0)
    simp only [kPassDPStep, hidx, List.length_map, List.length_range, true_and]
    intro v hv
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv),
      List.getElem_map, List.getElem_range]
    -- Partition `BitString (i + 1)` by `(x := Fin.init x', bit := x' (Fin.last i))`.
    let codeI (x : BitString i) : ℕ :=
      encodeDigits w k fun p =>
        evalWidthBPSteps P.width
          ((List.range i).flatMap fun j => (passes.getD p []).filter fun st => st.var == j)
          x (startF p)
    have hcodeI_lt (x : BitString i) : codeI x < w ^ k := by
      refine encodeDigits_lt k fun p hp => ?_
      have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < P.width →
          evalWidthBPSteps P.width l x s < P.width := by
        intro l; induction l with
        | nil => intro s hs; exact hs
        | cons _ _ ihl => intro _ _; exact ihl _ (Nat.mod_lt _ hw₀)
      exact (hmod _ _ (hstart p hp)).trans_le hwle
    have hsnoc_code (x : BitString i) (bit : Bool) :
        encodeDigits w k (fun p =>
          evalWidthBPSteps P.width
            ((List.range (i + 1)).flatMap fun j => (passes.getD p []).filter fun st => st.var == j)
            (Fin.snoc x bit) (startF p)) =
          advanceCode k w P passes i bit (codeI x) := by
      have hdig : ∀ p < k,
          evalWidthBPSteps P.width
            ((List.range (i + 1)).flatMap fun j => (passes.getD p []).filter fun st => st.var == j)
            (Fin.snoc x bit) (startF p) =
          passBucketStep P.width (passes.getD p []) i bit (decodeDigit w (codeI x) p) := by
        intro p hp
        have hlt_all : ∀ q < k, evalWidthBPSteps P.width
            ((List.range i).flatMap fun j => (passes.getD q []).filter fun st => st.var == j)
            x (startF q) < w := fun q hq => by
          have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < P.width →
              evalWidthBPSteps P.width l x s < P.width := by
            intro l; induction l with
            | nil => intro s hs; exact hs
            | cons _ _ ihl => intro _ _; exact ihl _ (Nat.mod_lt _ hw₀)
          exact (hmod _ _ (hstart q hq)).trans_le hwle
        rw [decodeDigit_encodeDigits k hlt_all hp, List.range_succ, List.flatMap_append,
          List.flatMap_singleton, evalWidthBPSteps, List.foldl_append]
        have hpref :
            ((List.range i).flatMap fun j => (passes.getD p []).filter fun st => st.var == j).foldl
              (fun s st => st.nextState P.width (evalVar (Fin.snoc x bit) st.var) s) (startF p) =
            evalWidthBPSteps P.width
              ((List.range i).flatMap fun j => (passes.getD p []).filter fun st => st.var == j)
              x (startF p) := by
          unfold evalWidthBPSteps
          refine foldl_congr_mem fun s st hmem => ?_
          rw [List.mem_flatMap] at hmem
          obtain ⟨j, hj, hst⟩ := hmem
          rw [List.mem_range] at hj
          have hvar : st.var = j := beq_iff_eq.1 (List.mem_filter.1 hst).2
          have hlt1 : st.var < i := hvar ▸ hj
          have hlt2 : st.var < i + 1 := by omega
          simp only [evalVar, hlt1, hlt2, ↓reduceDIte]
          have hcast : (⟨st.var, hlt2⟩ : Fin (i + 1)) = (⟨st.var, hlt1⟩ : Fin i).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        rw [hpref]
        unfold passBucketStep
        refine foldl_congr_mem fun s st hmem => ?_
        have hvar : st.var = i := beq_iff_eq.1 (List.mem_filter.1 hmem).2
        simp only [evalVar, hvar, Nat.lt_succ_self, ↓reduceDIte]
        have hlast : (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i := rfl
        rw [hlast, Fin.snoc_last]
      have hcongr : ∀ m ≤ k, ∀ (f₁ f₂ : ℕ → ℕ), (∀ p < m, f₁ p = f₂ p) →
          encodeDigits w m f₁ = encodeDigits w m f₂ := by
        intro m _ f₁ f₂ hf
        induction m generalizing f₁ f₂ with
        | zero => rfl
        | succ m ihm =>
          simp only [encodeDigits, hf 0 (Nat.zero_lt_succ m)]
          congr 2
          exact ihm (by omega) _ _ fun p hp => hf (p + 1) (Nat.succ_lt_succ hp)
      exact hcongr k le_rfl _ _ hdig
    rw [sum_map_range_eq_sum_fin]
    have hsplit_fib :
        ∑ u : Fin (w ^ k),
          ((if advanceCode k w P passes i false u.val == v then st.2.getD u.val 0 else 0) +
           (if advanceCode k w P passes i true u.val == v then st.2.getD u.val 0 else 0)) =
        ∑ b : Bool, ∑ x : BitString i,
          if advanceCode k w P passes i b (codeI x) = v then 1 else 0 := by
      rw [Fintype.sum_bool, add_comm, sum_add_distrib]
      have hbit (bit : Bool) :
          ∑ u : Fin (w ^ k),
            (if (advanceCode k w P passes i bit u.val == v) = true then st.2.getD u.val 0
              else (0 : ℕ)) =
          ∑ x : BitString i, if advanceCode k w P passes i bit (codeI x) = v then 1 else 0 := by
        calc ∑ u : Fin (w ^ k),
              (if (advanceCode k w P passes i bit u.val == v) = true then st.2.getD u.val 0
                else (0 : ℕ))
            = ∑ u : Fin (w ^ k),
                (if (advanceCode k w P passes i bit u.val == v) = true then
                  #{x : BitString i | codeI x = u.val} else (0 : ℕ)) :=
              sum_congr rfl fun u _ => by rw [hdp u.val u.isLt]
          _ = ∑ u : Fin (w ^ k), ∑ x : BitString i,
                if codeI x = u.val ∧ advanceCode k w P passes i bit u.val = v then 1 else 0 := by
              refine sum_congr rfl fun u _ => ?_
              by_cases ha : advanceCode k w P passes i bit u.val = v
              · simp only [ha, beq_self_eq_true, ↓reduceIte, and_true, Finset.card_filter]
              · have hne : (advanceCode k w P passes i bit u.val == v) = false :=
                  beq_eq_false_iff_ne.2 ha
                simp only [hne, Bool.false_eq_true, ↓reduceIte, ha, and_false, sum_const_zero]
          _ = ∑ x : BitString i, ∑ u : Fin (w ^ k),
                if codeI x = u.val ∧ advanceCode k w P passes i bit u.val = v then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ x : BitString i,
                if advanceCode k w P passes i bit (codeI x) = v then 1 else 0 := by
              refine sum_congr rfl fun x _ => ?_
              let u₀ : Fin (w ^ k) := ⟨codeI x, hcodeI_lt x⟩
              rw [Finset.sum_eq_single u₀]
              · simp only [u₀, true_and]
              · intro u _ hne
                have hvne : codeI x ≠ u.val := fun h => hne (Fin.ext h.symm)
                simp only [hvne, false_and, ↓reduceIte]
              · intro h; exact absurd (mem_univ u₀) h
      rw [hbit false, hbit true]
    rw [hsplit_fib, Finset.card_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun p : Bool × BitString i => Fin.snoc p.2 p.1
        invFun := fun x' : BitString (i + 1) => (x' (Fin.last i), Fin.init x')
        left_inv := fun ⟨b, x⟩ => by simp only [Fin.snoc_last, Fin.init_snoc]
        right_inv := fun x' => Fin.snoc_init_self x' } _ _ fun ⟨b, x⟩ => ?_
    simp only [Equiv.coe_fn_mk, hsnoc_code]

private theorem range_split_prefix {k m : ℕ} (hm : m ≤ k) :
    List.range k = List.range m ++ (List.range (k - m)).map (· + m) := by
  have hlen : (List.range k).length =
      (List.range m ++ (List.range (k - m)).map (· + m)).length := by
    simp only [List.length_append, List.length_range, List.length_map]
    omega
  refine List.ext_getElem hlen fun i hi _ => ?_
  rw [List.length_range] at hi
  by_cases h1 : i < m
  · have hleft : i < (List.range m).length := by simp only [List.length_range]; exact h1
    rw [List.getElem_append_left hleft, List.getElem_range, List.getElem_range]
  · have hright : (List.range m).length ≤ i := by simp only [List.length_range]; omega
    rw [List.getElem_append_right hright]
    simp only [List.length_range, List.getElem_map, List.getElem_range]
    omega

private theorem kPassSatCount_eq_satCount {k w : ℕ} {P : WidthBPInstance}
    (hwle : P.width ≤ w) (hk : P.IsKPassOrdered k) :
    kPassSatCount k w P = P.satCount := by
  unfold kPassSatCount
  by_cases hw0 : P.width = 0
  · simp only [hw0, beq_self_eq_true, ↓reduceIte, WidthBPInstance.satCount, WidthBPInstance.eval,
      Bool.false_eq_true, filter_false, card_empty]
  · have hw0b : (P.width == 0) = false := beq_eq_false_iff_ne.2 hw0
    have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw0
    simp only [hw0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      have hnil : splitPasses P.steps = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)
      have hsteps : P.steps = [] := by
        rw [← flatten_splitPasses P.steps, hnil, List.flatten_nil]
      simp only [beq_self_eq_true, ↓reduceIte, WidthBPInstance.satCount, WidthBPInstance.eval,
        hw0, hsteps, evalWidthBPSteps, List.foldl_nil]
      by_cases hacc : P.acceptStates.any (· == P.startState % P.width)
      · simp only [hacc, ↓reduceIte, filter_true, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte, filter_false, card_empty]
    · have hk0b : (k == 0) = false := beq_eq_false_iff_ne.2 hk0
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      set passes := splitPasses P.steps
      have hpass_sort (p : ℕ) : (passes.getD p []).Pairwise fun a b => a.var ≤ b.var := by
        by_cases hp : p < passes.length
        · rw [List.getD_eq_getElem _ _ hp]
          exact pairwise_of_mem_splitPasses P.steps _ (List.getElem_mem hp)
        · rw [List.getD_eq_default _ _ (by omega)]
          exact List.Pairwise.nil
      have hpass_eval (p : ℕ) (x : BitString P.numInputs) (s : ℕ) :
          evalWidthBPSteps P.width (passes.getD p []) x s =
            passTailStep P.width P.numInputs (passes.getD p [])
              (evalWidthBPSteps P.width
                ((List.range P.numInputs).flatMap fun j =>
                  (passes.getD p []).filter fun st => st.var == j) x s) := by
        conv_lhs => rw [sorted_pass_split P.numInputs (hpass_sort p)]
        rw [evalWidthBPSteps, List.foldl_append]
        unfold passTailStep evalWidthBPSteps
        refine foldl_congr_mem fun u st hmem => ?_
        have hge : P.numInputs ≤ st.var := of_decide_eq_true (List.mem_filter.1 hmem).2
        have hnot : ¬ st.var < P.numInputs := by omega
        simp only [evalVar, hnot, ↓reduceDIte]
      have hflat_k : ((List.range k).map fun p => passes.getD p []).flatten = P.steps := by
        have hlen : passes.length ≤ k := hk
        rw [range_split_prefix hlen, List.map_append, List.flatten_append]
        have h1 : (List.range passes.length).map (fun p => passes.getD p []) = passes := by
          refine List.ext_getElem (by simp only [List.length_map, List.length_range])
            fun i hi _ => ?_
          rw [List.length_map, List.length_range] at hi
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
        have h2 : (((List.range (k - passes.length)).map (· + passes.length)).map
            fun p => passes.getD p []).flatten = [] := by
          rw [List.flatten_eq_nil_iff]
          intro l hl
          simp only [List.mem_map, List.mem_range] at hl
          obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := hl
          exact List.getD_eq_default _ _ (by omega)
        rw [h1, h2, List.append_nil]
        exact flatten_splitPasses P.steps
      -- Define the exact boundary state sequence realized by `x` after passes `0, …, p - 1`.
      let bndState (x : BitString P.numInputs) : ℕ → ℕ :=
        fun p => evalWidthBPSteps P.width
          (((List.range p).map fun q => passes.getD q []).flatten) x (P.startState % P.width)
      have hbnd_lt (x : BitString P.numInputs) (p : ℕ) : bndState x p < P.width := by
        have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < P.width →
            evalWidthBPSteps P.width l x s < P.width := by
          intro l; induction l with
          | nil => intro s hs; exact hs
          | cons _ _ ihl => intro _ _; exact ihl _ (Nat.mod_lt _ hw1)
        exact hmod _ _ (Nat.mod_lt _ hw1)
      have hbnd_succ (x : BitString P.numInputs) (p : ℕ) :
          bndState x (p + 1) = evalWidthBPSteps P.width (passes.getD p []) x (bndState x p) := by
        simp only [bndState, List.range_succ, List.map_append, List.map_singleton,
          List.flatten_append, List.flatten_singleton, evalWidthBPSteps, List.foldl_append]
      let bndCodeOf (x : BitString P.numInputs) : ℕ :=
        encodeDigits w (k - 1) fun p => bndState x (p + 1)
      have hbndCode_lt (x : BitString P.numInputs) : bndCodeOf x < w ^ (k - 1) :=
        encodeDigits_lt (k - 1) fun p _ => (hbnd_lt x (p + 1)).trans_le hwle
      -- Show `kPassCountForBnd` counts exact accepting inputs realizing boundary `bnd`.
      have hforBnd (bnd : ℕ) (hbnd : bnd < w ^ (k - 1)) :
          kPassCountForBnd k w P passes bnd =
            #{x : BitString P.numInputs | P.eval x = true ∧ bndCodeOf x = bnd} := by
        unfold kPassCountForBnd
        by_cases hvalid : (List.range (k - 1)).all fun p => decide (decodeDigit w bnd p < P.width)
        · simp only [hvalid, ↓reduceIte]
          have hval : ∀ p < k - 1, decodeDigit w bnd p < P.width := by
            intro p hp
            have := List.all_eq_true.1 hvalid p (List.mem_range.2 hp)
            exact of_decide_eq_true this
          let startF : ℕ → ℕ := fun p =>
            if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1)
          have hstart : ∀ p < k, startF p < P.width := fun p hp => by
            dsimp only [startF]
            cases p with
            | zero => simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.mod_lt _ hw1
            | succ p =>
              have hne : (p + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero p)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
              exact hval p (by omega)
          have hdp := (kPassDPStep_spec P hw1 hwle passes startF hstart P.numInputs le_rfl).2.2
          let prefCode (x : BitString P.numInputs) : ℕ :=
            encodeDigits w k fun p =>
              evalWidthBPSteps P.width
                ((List.range P.numInputs).flatMap fun j =>
                  (passes.getD p []).filter fun st => st.var == j) x (startF p)
          have hpref_lt (x : BitString P.numInputs) : prefCode x < w ^ k := by
            refine encodeDigits_lt k fun p hp => ?_
            have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < P.width →
                evalWidthBPSteps P.width l x s < P.width := by
              intro l; induction l with
              | nil => intro s hs; exact hs
              | cons _ _ ihl => intro _ _; exact ihl _ (Nat.mod_lt _ hw1)
            exact (hmod _ _ (hstart p hp)).trans_le hwle
          have htail_eq (x : BitString P.numInputs) (p : ℕ) (hp : p < k) :
              decodeDigit w (tailCode k w P passes (prefCode x)) p =
                evalWidthBPSteps P.width (passes.getD p []) x (startF p) := by
            have hlt_all : ∀ q < k,
                evalWidthBPSteps P.width
                  ((List.range P.numInputs).flatMap fun j =>
                    (passes.getD q []).filter fun st => st.var == j) x (startF q) < P.width := by
              intro q hq
              have hmod : ∀ (l : List WidthBPStep) (s : ℕ), s < P.width →
                  evalWidthBPSteps P.width l x s < P.width := by
                intro l; induction l with
                | nil => intro s hs; exact hs
                | cons _ _ ihl => intro _ _; exact ihl _ (Nat.mod_lt _ hw1)
              exact hmod _ _ (hstart q hq)
            unfold tailCode
            rw [decodeDigit_encodeDigits k (fun q hq =>
              (passTailStep_lt hw1 _ (by
                rw [decodeDigit_encodeDigits k (fun r hr => (hlt_all r hr).trans_le hwle) hq]
                exact hlt_all q hq)).trans_le hwle) hp,
              decodeDigit_encodeDigits k (fun r hr => (hlt_all r hr).trans_le hwle) hp,
              ← hpass_eval p x (startF p)]
          have hmatch_iff (x : BitString P.numInputs) :
              ((List.range (k - 1)).all (fun p =>
                  decodeDigit w (tailCode k w P passes (prefCode x)) p == decodeDigit w bnd p) &&
                P.acceptStates.any
                  (· == decodeDigit w (tailCode k w P passes (prefCode x)) (k - 1))) = true ↔
              P.eval x = true ∧ bndCodeOf x = bnd := by
            rw [Bool.and_eq_true, List.all_eq_true]
            constructor
            · rintro ⟨hall, hacc⟩
              have hbnd_eq : ∀ p ≤ k - 1, bndState x p = startF p := by
                intro p hp
                induction p with
                | zero => rfl
                | succ p ihp =>
                  rw [hbnd_succ, ihp (by omega)]
                  have h1 := hall p (List.mem_range.2 (by omega))
                  rw [beq_iff_eq, htail_eq x p (by omega)] at h1
                  have hne : (p + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero p)
                  simp only [startF, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, h1]
              have hcode_eq : bndCodeOf x = bnd := by
                have hdig : ∀ p < k - 1, bndState x (p + 1) = decodeDigit w bnd p := fun p hp => by
                  have h1 := hbnd_eq (p + 1) (by omega)
                  have hne : (p + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero p)
                  simpa only [startF, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                    using h1
                have hcongr : ∀ m ≤ k - 1, ∀ (f₁ f₂ : ℕ → ℕ), (∀ p < m, f₁ p = f₂ p) →
                    encodeDigits w m f₁ = encodeDigits w m f₂ := by
                  intro m _ f₁ f₂ hf
                  induction m generalizing f₁ f₂ with
                  | zero => rfl
                  | succ m ihm =>
                    simp only [encodeDigits, hf 0 (Nat.zero_lt_succ m)]
                    congr 2; exact ihm (by omega) _ _ fun p hp => hf (p + 1) (Nat.succ_lt_succ hp)
                calc bndCodeOf x = encodeDigits w (k - 1) (decodeDigit w bnd) :=
                      hcongr (k - 1) le_rfl _ _ hdig
                  _ = bnd := encodeDigits_decodeDigit (k - 1) hbnd
              have hfin : evalWidthBPSteps P.width P.steps x (P.startState % P.width) =
                  decodeDigit w (tailCode k w P passes (prefCode x)) (k - 1) := by
                rw [htail_eq x (k - 1) (by omega), ← hbnd_eq (k - 1) le_rfl, ← hbnd_succ,
                  Nat.sub_add_cancel hk1]
                dsimp only [bndState]
                rw [hflat_k]
              refine ⟨?_, hcode_eq⟩
              simp only [WidthBPInstance.eval, hw0, ↓reduceIte, hfin, hacc]
            · rintro ⟨heval, rfl⟩
              have hbnd_eq : ∀ p < k, startF p = bndState x p := fun p hp => by
                dsimp only [startF]
                cases p with
                | zero => rfl
                | succ p =>
                  have hne : (p + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero p)
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                  exact decodeDigit_encodeDigits (k - 1)
                    (fun q _ => (hbnd_lt x (q + 1)).trans_le hwle) (by omega)
              refine ⟨fun p hp => ?_, ?_⟩
              · rw [List.mem_range] at hp
                rw [beq_iff_eq, htail_eq x p (by omega), hbnd_eq p (by omega), ← hbnd_succ]
                exact (decodeDigit_encodeDigits (k - 1)
                  (fun q _ => (hbnd_lt x (q + 1)).trans_le hwle) hp).symm
              · rw [htail_eq x (k - 1) (by omega), hbnd_eq (k - 1) (by omega), ← hbnd_succ,
                  Nat.sub_add_cancel hk1]
                dsimp only [bndState]
                rw [hflat_k]
                simpa only [WidthBPInstance.eval, hw0, ↓reduceIte] using heval
          rw [sum_map_range_eq_sum_fin]
          calc ∑ u : Fin (w ^ k),
                (if ((List.range (k - 1)).all (fun p =>
                      decodeDigit w (tailCode k w P passes u.val) p == decodeDigit w bnd p) &&
                    P.acceptStates.any
                      (· == decodeDigit w (tailCode k w P passes u.val) (k - 1))) = true
                then ((kPassDPStep k w (P, passes))^[P.numInputs] (0, _)).2.getD u.val 0
                else (0 : ℕ))
              = ∑ u : Fin (w ^ k), ∑ x : BitString P.numInputs,
                  (if prefCode x = u.val ∧
                      ((List.range (k - 1)).all (fun p =>
                          decodeDigit w (tailCode k w P passes u.val) p == decodeDigit w bnd p) &&
                        P.acceptStates.any
                          (· == decodeDigit w (tailCode k w P passes u.val) (k - 1))) = true
                  then (1 : ℕ) else 0) := by
                refine sum_congr rfl fun u _ => ?_
                rw [hdp u.val u.isLt]
                split_ifs with hok
                · simp only [hok, and_true, Finset.card_filter]
                  rfl
                · simp only [hok, Bool.false_eq_true, and_false, ↓reduceIte, sum_const_zero]
            _ = ∑ x : BitString P.numInputs, ∑ u : Fin (w ^ k),
                  (if prefCode x = u.val ∧
                      ((List.range (k - 1)).all (fun p =>
                          decodeDigit w (tailCode k w P passes u.val) p == decodeDigit w bnd p) &&
                        P.acceptStates.any
                          (· == decodeDigit w (tailCode k w P passes u.val) (k - 1))) = true
                  then (1 : ℕ) else 0) := Finset.sum_comm
            _ = #{x : BitString P.numInputs | P.eval x = true ∧ bndCodeOf x = bnd} := by
                rw [Finset.card_filter]
                refine sum_congr rfl fun x _ => ?_
                let u₀ : Fin (w ^ k) := ⟨prefCode x, hpref_lt x⟩
                rw [Finset.sum_eq_single u₀]
                · simp only [u₀, true_and, hmatch_iff x]
                · intro u _ hne
                  have hvne : prefCode x ≠ u.val := fun h => hne (Fin.ext h.symm)
                  simp only [hvne, false_and, ↓reduceIte]
                · intro h; exact absurd (mem_univ u₀) h
        · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro x _ ⟨_, rfl⟩
          apply hvalid
          rw [List.all_eq_true]
          intro p hp
          rw [List.mem_range] at hp
          rw [decide_eq_true_eq, decodeDigit_encodeDigits (k - 1)
            (fun q _ => (hbnd_lt x (q + 1)).trans_le hwle) hp]
          exact hbnd_lt x (p + 1)
      rw [sum_map_range_eq_sum_fin, sum_congr rfl fun bnd _ => hforBnd bnd.val bnd.isLt,
        WidthBPInstance.satCount, Finset.card_filter]
      calc ∑ bnd : Fin (w ^ (k - 1)),
            #{x : BitString P.numInputs | P.eval x = true ∧ bndCodeOf x = bnd.val}
          = ∑ bnd : Fin (w ^ (k - 1)), ∑ x : BitString P.numInputs,
              if P.eval x = true ∧ bndCodeOf x = bnd.val then 1 else 0 := by
            refine sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ x : BitString P.numInputs, ∑ bnd : Fin (w ^ (k - 1)),
              if P.eval x = true ∧ bndCodeOf x = bnd.val then 1 else 0 := Finset.sum_comm
        _ = ∑ x : BitString P.numInputs, if P.eval x = true then 1 else 0 := by
            refine sum_congr rfl fun x _ => ?_
            let b₀ : Fin (w ^ (k - 1)) := ⟨bndCodeOf x, hbndCode_lt x⟩
            rw [Finset.sum_eq_single b₀]
            · simp only [b₀, and_true]
            · intro b _ hne
              have hvne : bndCodeOf x ≠ b.val := fun h => hne (Fin.ext h.symm)
              simp only [hvne, and_false, ↓reduceIte]
            · intro h; exact absurd (mem_univ b₀) h

private theorem computableInPolyTime_splitPasses_cur :
    ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => p.1.headD [])
      (encProd (encList (encList encWidthBPStep)) encWidthBPStep)
      (encList encWidthBPStep) := by
  open ComputableInPolyTime in
  let encL1 := encList encWidthBPStep
  let encL2 := encList encL1
  let encQ := encProd encL2 encWidthBPStep
  exact listHeadDWithInput (fst encL2 encWidthBPStep)
    (const (encIn := encQ) (encOut := encL1) [])

private theorem computableInPolyTime_splitPasses_hle :
    ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        decide (((p.1.headD []).headD default).var ≤ p.2.var))
      (encProd (encList (encList encWidthBPStep)) encWidthBPStep) encBool := by
  open ComputableInPolyTime in
  let encL1 := encList encWidthBPStep
  let encL2 := encList encL1
  let encQ := encProd encL2 encWidthBPStep
  have hst : ComputableInPolyTime (fun p : List (List WidthBPStep) × WidthBPStep => p.2)
      encQ encWidthBPStep := snd encL2 encWidthBPStep
  have hprev : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => (p.1.headD []).headD default)
      encQ encWidthBPStep :=
    listHeadDWithInput computableInPolyTime_splitPasses_cur
      (const (encIn := encQ) (encOut := encWidthBPStep) default)
  exact binary_le.comp ((encWidthBPStep_var_polyTime hprev).prod (encWidthBPStep_var_polyTime hst))

private theorem computableInPolyTime_splitPasses_nonempty :
    ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        if (p.1.headD []).isEmpty then [p.2] :: p.1.tail
        else if ((p.1.headD []).headD default).var ≤ p.2.var then
          (p.2 :: p.1.headD []) :: p.1.tail
        else [p.2] :: p.1)
      (encProd (encList (encList encWidthBPStep)) encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  open ComputableInPolyTime in
  let encL1 := encList encWidthBPStep
  let encL2 := encList encL1
  let encQ := encProd encL2 encWidthBPStep
  have hacc : ComputableInPolyTime (fun p : List (List WidthBPStep) × WidthBPStep => p.1)
      encQ encL2 := fst encL2 encWidthBPStep
  have hst : ComputableInPolyTime (fun p : List (List WidthBPStep) × WidthBPStep => p.2)
      encQ encWidthBPStep := snd encL2 encWidthBPStep
  have hsingle : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => [p.2]) encQ encL1 :=
    ((ComputableInPolyTime.cons encWidthBPStep).comp
      (hst.prod (const (encIn := encQ) (encOut := encL1) []))).of_enc_eq fun _ => rfl
  have htail : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => p.1.tail) encQ encL2 :=
    ((listTail encL1).comp hacc).of_enc_eq fun _ => rfl
  have h_pushCur : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => (p.2 :: p.1.headD []) :: p.1.tail)
      encQ encL2 :=
    ((ComputableInPolyTime.cons encL1).comp
      (((ComputableInPolyTime.cons encWidthBPStep).comp
        (hst.prod computableInPolyTime_splitPasses_cur)).prod htail)).of_enc_eq fun _ => rfl
  have h_newPass : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => [p.2] :: p.1) encQ encL2 :=
    ((ComputableInPolyTime.cons encL1).comp (hsingle.prod hacc)).of_enc_eq fun _ => rfl
  have h_nonempty_cur : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        if ((p.1.headD []).headD default).var ≤ p.2.var then (p.2 :: p.1.headD []) :: p.1.tail
        else [p.2] :: p.1) encQ encL2 :=
    (computableInPolyTime_splitPasses_hle.ite h_pushCur h_newPass).of_enc_eq fun p => by
      congr 1
      simp only [decide_eq_true_eq]
  have h_emptyCur : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => [p.2] :: p.1.tail) encQ encL2 :=
    ((ComputableInPolyTime.cons encL1).comp (hsingle.prod htail)).of_enc_eq fun _ => rfl
  exact (((listIsEmpty' encWidthBPStep).comp computableInPolyTime_splitPasses_cur).ite
    h_emptyCur h_nonempty_cur).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_splitPassesRevStep :
    ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => splitPassesRevStep p.1 p.2)
      (encProd (encList (encList encWidthBPStep)) encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  open ComputableInPolyTime in
  let encL1 := encList encWidthBPStep
  let encL2 := encList encL1
  let encQ := encProd encL2 encWidthBPStep
  have hacc : ComputableInPolyTime (fun p : List (List WidthBPStep) × WidthBPStep => p.1)
      encQ encL2 := fst encL2 encWidthBPStep
  have hst : ComputableInPolyTime (fun p : List (List WidthBPStep) × WidthBPStep => p.2)
      encQ encWidthBPStep := snd encL2 encWidthBPStep
  have hsingle : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => [p.2]) encQ encL1 :=
    ((ComputableInPolyTime.cons encWidthBPStep).comp
      (hst.prod (const (encIn := encQ) (encOut := encL1) []))).of_enc_eq fun _ => rfl
  have h_empty : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => [[p.2]]) encQ encL2 :=
    ((ComputableInPolyTime.cons encL1).comp
      (hsingle.prod (const (encIn := encQ) (encOut := encL2) []))).of_enc_eq fun _ => rfl
  exact (((listIsEmpty' encL1).comp hacc).ite h_empty
      computableInPolyTime_splitPasses_nonempty).of_enc_eq
    fun ⟨acc, st⟩ => by
      congr 1
      cases acc with
      | nil =>
        simp only [splitPassesRevStep, Function.comp_apply, List.isEmpty_nil, ↓reduceIte]
      | cons cur rest =>
        cases cur with
        | nil =>
          simp only [splitPassesRevStep, Function.comp_apply, List.isEmpty_cons, List.headD_cons,
            List.isEmpty_nil, List.tail_cons, Bool.false_eq_true, ↓reduceIte]
        | cons prev cur' =>
          simp only [splitPassesRevStep, Function.comp_apply, List.isEmpty_cons, List.headD_cons,
            List.tail_cons, Bool.false_eq_true, ↓reduceIte]
          by_cases hle : prev.var ≤ st.var <;> simp only [hle, ↓reduceIte]

private theorem computableInPolyTime_splitPasses :
    ComputableInPolyTime splitPasses (encList encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  open ComputableInPolyTime in
  have hfold : ComputableInPolyTime
      (fun l : List WidthBPStep => l.foldl splitPassesRevStep [])
      (encList encWidthBPStep) (encList (encList encWidthBPStep)) := by
    have hstep' : ComputableInPolyTime
        (fun p : (Bool × List (List WidthBPStep)) × WidthBPStep => splitPassesRevStep p.1.2 p.2)
        (encProd (encProd encBool (encList (encList encWidthBPStep))) encWidthBPStep)
        (encList (encList encWidthBPStep)) :=
      computableInPolyTime_splitPassesRevStep.comp ((fst _ _).snd'.prod (snd _ _))
    refine foldlWith_of_bounded_growth (encA := encWidthBPStep)
      (encL := encList encWidthBPStep) (encB := encList (encList encWidthBPStep))
      (par := fun _ => false) (list := id) (init := fun _ => [])
      (step := fun _ acc st => splitPassesRevStep acc st)
      (const false) id' (const (encOut := encList (encList encWidthBPStep)) []) hstep'
      (growth := fun l => 4 * (encList encWidthBPStep l).length + 8)
      ((PolyBounded.const 4).mul .self |>.add (.const 8)) ?_
    intro l acc st hst
    have hst_len : (encWidthBPStep st).length ≤ (encList encWidthBPStep l).length :=
      length_le_encList_of_mem encWidthBPStep hst
    cases acc with
    | nil =>
      simp only [splitPassesRevStep, encList_cons, encList_nil, length_delimit, List.length_append,
        List.length_nil]
      omega
    | cons cur rest =>
      cases cur with
      | nil =>
        simp only [splitPassesRevStep, encList_cons, encList_nil, length_delimit,
          List.length_append, List.length_nil]
        omega
      | cons prev cur' =>
        simp only [splitPassesRevStep]
        split_ifs
        · simp only [encList_cons, length_delimit, List.length_append]
          omega
        · simp only [encList_cons, encList_nil, length_delimit, List.length_append, List.length_nil]
          omega
  unfold splitPasses
  refine mapWith (listReverse encWidthBPStep |>.comp (snd encBool (encList encWidthBPStep)))
    (const false) ((listReverse (encList encWidthBPStep)).comp hfold)

private theorem computableInPolyTime_nextState :
    ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep => q.2.nextState q.1.1.1 q.1.1.2 q.1.2)
      (encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep) encNat := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep
  have hbit : ComputableInPolyTime (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep => q.1.1.2)
      encQ encBool := (fst _ _).fst'.snd'
  have hst : ComputableInPolyTime (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep => q.2)
      encQ encWidthBPStep := snd _ _
  have htbl : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep =>
        if q.1.1.2 then q.2.mapTrue else q.2.mapFalse) encQ (encList encNat) :=
    hbit.ite (encWidthBPStep_mapTrue_polyTime hst) (encWidthBPStep_mapFalse_polyTime hst)
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep =>
        (if q.1.1.2 then q.2.mapTrue else q.2.mapFalse).getD q.1.2 0) encQ encNat :=
    listGetD_binary 0 htbl (fst _ _).snd'
  exact binary_mod' hget (unary_to_binary.comp (fst _ _).fst'.fst')

private theorem computableInPolyTime_passBucketStep (u_const : ℕ) (bit : Bool) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List WidthBPStep) × ℕ =>
        passBucketStep q.1.1.width q.1.2 q.2 bit u_const)
      (encProd (encProd encWidthBPInstance (encList encWidthBPStep)) encUnary) encNat := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encWidthBPInstance (encList encWidthBPStep)) encUnary
  have hfilt : ComputableInPolyTime
      (fun q : (WidthBPInstance × List WidthBPStep) × ℕ =>
        q.1.2.filter fun st => st.var == q.2) encQ (encList encWidthBPStep) := by
    refine filterWithInput (fst _ _).snd' ?_
    exact ComputableInPolyTime.beq (encWidthBPStep_var_polyTime (snd _ _))
      (unary_to_binary.comp (fst _ _).snd')
  have hpar : ComputableInPolyTime
      (fun q : (WidthBPInstance × List WidthBPStep) × ℕ => (q.1.1.width, bit))
      encQ (encProd encUnary encBool) :=
    (encWidthBPInstance_width_polyTime (fst _ _).fst').prod (const bit)
  have hstep_len (q : (WidthBPInstance × List WidthBPStep) × ℕ)
      {st : WidthBPStep} (hst : st ∈ q.1.2) (s : ℕ) :
      (encNat (st.nextState q.1.1.width bit s)).length ≤ (encQ q).length := by
    have hmem_len : (encWidthBPStep st).length ≤ (encList encWidthBPStep q.1.2).length :=
      length_le_encList_of_mem encWidthBPStep hst
    have hlist_le : (encList encWidthBPStep q.1.2).length ≤ (encQ q).length := by
      dsimp only [encQ]
      simp only [length_encProd]
      omega
    have hget_le : (encNat ((if bit then st.mapTrue else st.mapFalse).getD s 0)).length ≤
        (encWidthBPStep st).length := by
      set tbl := if bit then st.mapTrue else st.mapFalse
      have htbl_le : (encList encNat tbl).length ≤ (encWidthBPStep st).length := by
        cases bit
        · exact encWidthBPStep_mapFalse_length_le st
        · exact encWidthBPStep_mapTrue_length_le st
      by_cases hs : s < tbl.length
      · rw [List.getD_eq_getElem _ _ hs]
        exact (length_le_encList_of_mem encNat (List.getElem_mem hs)).trans htbl_le
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [length_encNat_eq_size, Nat.size_zero, Nat.zero_le]
    have hmod_le : (encNat (st.nextState q.1.1.width bit s)).length ≤
        (encNat ((if bit then st.mapTrue else st.mapFalse).getD s 0)).length := by
      simp only [WidthBPStep.nextState, length_encNat_eq_size]
      exact Nat.size_le_size (Nat.mod_le _ _)
    exact hmod_le.trans (hget_le.trans (hmem_len.trans hlist_le))
  unfold passBucketStep
  refine foldlWith (encA := encWidthBPStep) (encB := encNat)
    (encL := encList encWidthBPStep) (encP := encProd encUnary encBool)
    (step := fun p s st => st.nextState p.1 p.2 s) hpar hfilt
    (const (encIn := encQ) (encOut := encNat) u_const) computableInPolyTime_nextState
    (B := fun q => (encQ q).length + (encNat u_const).length)
    (PolyBounded.self.add (.const (encNat u_const).length)) ?_
  intro q j hj
  cases j with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    omega
  | succ j =>
    set pref := (q.1.2.filter fun st => st.var == q.2).take (j + 1)
    have hne : pref ≠ [] := by
      intro hemp
      have hlen : pref.length = min (j + 1) (q.1.2.filter fun st => st.var == q.2).length :=
        List.length_take
      rw [hemp, List.length_nil] at hlen
      omega
    have hsplit : pref.dropLast ++ [pref.getLast hne] = pref := List.dropLast_append_getLast hne
    rw [← hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmem : pref.getLast hne ∈ q.1.2 :=
      (List.mem_filter.1 (List.mem_of_mem_take (List.getLast_mem hne))).1
    exact (hstep_len q hmem _).trans (Nat.le_add_right _ _)

private theorem computableInPolyTime_passTailStep (u_const : ℕ) :
    ComputableInPolyTime
      (fun q : WidthBPInstance × List WidthBPStep =>
        passTailStep q.1.width q.1.numInputs q.2 u_const)
      (encProd encWidthBPInstance (encList encWidthBPStep)) encNat := by
  open ComputableInPolyTime in
  let encQ := encProd encWidthBPInstance (encList encWidthBPStep)
  have hfilt : ComputableInPolyTime
      (fun q : WidthBPInstance × List WidthBPStep =>
        q.2.filter fun st => decide (q.1.numInputs ≤ st.var)) encQ (encList encWidthBPStep) := by
    refine filterWithInput (snd _ _) ?_
    exact binary_le.comp
      ((unary_to_binary.comp (encWidthBPInstance_numInputs_polyTime (fst _ _).fst')).prod
        (encWidthBPStep_var_polyTime (snd _ _)))
  have hpar : ComputableInPolyTime
      (fun q : WidthBPInstance × List WidthBPStep => (q.1.width, false))
      encQ (encProd encUnary encBool) :=
    (encWidthBPInstance_width_polyTime (fst _ _)).prod (const false)
  unfold passTailStep
  refine foldlWith (encA := encWidthBPStep) (encB := encNat)
    (encL := encList encWidthBPStep) (encP := encProd encUnary encBool)
    (step := fun p s st => st.nextState p.1 p.2 s) hpar hfilt
    (const (encIn := encQ) (encOut := encNat) u_const) computableInPolyTime_nextState
    (B := fun q => (encQ q).length + (encNat u_const).length)
    (PolyBounded.self.add (.const (encNat u_const).length)) ?_
  intro q j hj
  cases j with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    omega
  | succ j =>
    set pref := (q.2.filter fun st => decide (q.1.numInputs ≤ st.var)).take (j + 1)
    have hne : pref ≠ [] := by
      intro hemp
      have hlen : pref.length =
          min (j + 1) (q.2.filter fun st => decide (q.1.numInputs ≤ st.var)).length :=
        List.length_take
      rw [hemp, List.length_nil] at hlen
      omega
    have hsplit : pref.dropLast ++ [pref.getLast hne] = pref := List.dropLast_append_getLast hne
    set last := pref.getLast hne
    rw [← hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmem : last ∈ q.2 :=
      (List.mem_filter.1 (List.mem_of_mem_take (List.getLast_mem hne))).1
    have hmem_len : (encWidthBPStep last).length ≤ (encList encWidthBPStep q.2).length :=
      length_le_encList_of_mem encWidthBPStep hmem
    have hlist_le : (encList encWidthBPStep q.2).length ≤ (encQ q).length := by
      dsimp only [encQ]; simp only [length_encProd]; omega
    set cur := pref.dropLast.foldl (fun s st => st.nextState q.1.width false s) u_const
    have hget_le : (encNat (last.mapFalse.getD cur 0)).length ≤ (encWidthBPStep last).length := by
      have htbl_le := encWidthBPStep_mapFalse_length_le last
      by_cases hs : cur < last.mapFalse.length
      · rw [List.getD_eq_getElem _ _ hs]
        exact (length_le_encList_of_mem encNat (List.getElem_mem hs)).trans htbl_le
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [length_encNat_eq_size, Nat.size_zero, Nat.zero_le]
    have hmod_le : (encNat (last.nextState q.1.width false cur)).length ≤
        (encNat (last.mapFalse.getD cur 0)).length := by
      simp only [WidthBPStep.nextState, Bool.false_eq_true, ↓reduceIte, length_encNat_eq_size]
      exact Nat.size_le_size (Nat.mod_le _ _)
    exact (hmod_le.trans (hget_le.trans (hmem_len.trans hlist_le))).trans (Nat.le_add_right _ _)

private theorem computableInPolyTime_encodeDigits (w : ℕ) {α : Type} {encA : α ↪ List Bool} :
    ∀ (m : ℕ) (f : α → ℕ → ℕ),
      (∀ p < m, ComputableInPolyTime (fun x => f x p) encA encNat) →
      ComputableInPolyTime (fun x => encodeDigits w m (f x)) encA encNat := by
  open ComputableInPolyTime in
  intro m
  induction m with
  | zero => intro _ _; exact const 0
  | succ m ih =>
    intro f hf
    simp only [encodeDigits]
    exact binary_add' (hf 0 (Nat.zero_lt_succ m))
      (binary_mul' (const w) (ih (fun x i => f x (i + 1)) fun p hp =>
        hf (p + 1) (Nat.succ_lt_succ hp)))

private theorem computableInPolyTime_advanceCode (k w : ℕ) (bit : Bool) (u : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × ℕ =>
        advanceCode k w q.1.1 q.1.2 q.2 bit u)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep))) encUnary)
      encNat := by
  open ComputableInPolyTime in
  let encL2 := encList (encList encWidthBPStep)
  let encQ := encProd (encProd encWidthBPInstance encL2) encUnary
  unfold advanceCode
  refine computableInPolyTime_encodeDigits w k _ fun p _ => ?_
  have hgetP : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × ℕ => q.1.2.getD p [])
      encQ (encList encWidthBPStep) :=
    listGetDWithInput (fst _ _).snd' (const (encIn := encQ) (encOut := encUnary) p) []
  exact (computableInPolyTime_passBucketStep (decodeDigit w u p) bit).comp
    ((((fst _ _).fst').prod hgetP).prod (snd _ _))

private theorem computableInPolyTime_tailCode (k w u : ℕ) :
    ComputableInPolyTime
      (fun q : WidthBPInstance × List (List WidthBPStep) => tailCode k w q.1 q.2 u)
      (encProd encWidthBPInstance (encList (encList encWidthBPStep))) encNat := by
  open ComputableInPolyTime in
  let encL2 := encList (encList encWidthBPStep)
  let encQ := encProd encWidthBPInstance encL2
  unfold tailCode
  refine computableInPolyTime_encodeDigits w k _ fun p _ => ?_
  have hgetP : ComputableInPolyTime
      (fun q : WidthBPInstance × List (List WidthBPStep) => q.2.getD p [])
      encQ (encList encWidthBPStep) :=
    listGetDWithInput (snd encWidthBPInstance encL2)
      (const (encIn := encQ) (encOut := encUnary) p) []
  exact (computableInPolyTime_passTailStep (decodeDigit w u p)).comp
    ((fst encWidthBPInstance encL2).prod hgetP)

private theorem computableInPolyTime_kPassDPStep (k w : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
        kPassDPStep k w q.1 q.2)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep)))
        (encProd encUnary (encList encNat)))
      (encProd encUnary (encList encNat)) := by
  open ComputableInPolyTime in
  let encPar := encProd encWidthBPInstance (encList (encList encWidthBPStep))
  let encSt := encProd encUnary (encList encNat)
  let encQ := encProd encPar encSt
  unfold kPassDPStep
  have h1 : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) => q.2.1 + 1)
      encQ encUnary := unary_add' (snd encPar encSt).fst' (const 1)
  have h2 : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
        (List.range (w ^ k)).map fun v =>
          ((List.range (w ^ k)).map fun u =>
            (if advanceCode k w q.1.1 q.1.2 q.2.1 false u == v then q.2.2.getD u 0 else 0) +
            (if advanceCode k w q.1.1 q.1.2 q.2.1 true u == v then q.2.2.getD u 0 else 0)).sum)
      encQ (encList encNat) := by
    refine mapConst (List.range (w ^ k)) fun v _ => ?_
    refine binary_sum.comp (mapConst (List.range (w ^ k)) fun u _ => ?_)
    have hgetU : ComputableInPolyTime
        (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) => q.2.2.getD u 0)
        encQ encNat :=
      listGetDWithInput (snd encPar encSt).snd' (const (encIn := encQ) (encOut := encUnary) u) 0
    have hadvF : ComputableInPolyTime
        (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
          advanceCode k w q.1.1 q.1.2 q.2.1 false u == v) encQ encBool :=
      ComputableInPolyTime.beq
        ((computableInPolyTime_advanceCode k w false u).comp
          ((fst encPar encSt).prod (snd encPar encSt).fst'))
        (const v)
    have hadvT : ComputableInPolyTime
        (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
          advanceCode k w q.1.1 q.1.2 q.2.1 true u == v) encQ encBool :=
      ComputableInPolyTime.beq
        ((computableInPolyTime_advanceCode k w true u).comp
          ((fst encPar encSt).prod (snd encPar encSt).fst'))
        (const v)
    exact binary_add' (hadvF.ite hgetU (const 0)) (hadvT.ite hgetU (const 0))
  exact h1.prod h2

private theorem computableInPolyTime_kPassCountForBnd (k w bnd : ℕ) :
    ComputableInPolyTime
      (fun P : WidthBPInstance => kPassCountForBnd k w P (splitPasses P.steps) bnd)
      encWidthBPInstance encNat := by
  open ComputableInPolyTime in
  have hId : ComputableInPolyTime (fun P : WidthBPInstance => P)
      encWidthBPInstance encWidthBPInstance := id'
  have h_n := encWidthBPInstance_numInputs_polyTime hId
  have h_w := encWidthBPInstance_width_polyTime hId
  have h_smod : ComputableInPolyTime (fun P : WidthBPInstance => P.startState % P.width)
      encWidthBPInstance encNat :=
    binary_mod' (encWidthBPInstance_startState_polyTime hId) (unary_to_binary.comp h_w)
  have h_passes : ComputableInPolyTime (fun P : WidthBPInstance => splitPasses P.steps)
      encWidthBPInstance (encList (encList encWidthBPStep)) :=
    computableInPolyTime_splitPasses.comp (encWidthBPInstance_steps_polyTime hId)
  unfold kPassCountForBnd
  have hvalid : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        (List.range (k - 1)).all fun p => decide (decodeDigit w bnd p < P.width))
      encWidthBPInstance encBool := by
    refine allConst (List.range (k - 1)) fun p _ => ?_
    exact unary_lt.comp ((const (decodeDigit w bnd p)).prod h_w)
  have hinitCode : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        encodeDigits w k fun p =>
          if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))
      encWidthBPInstance encNat := by
    refine computableInPolyTime_encodeDigits w k _ fun p _ => ?_
    by_cases hp : p = 0
    · subst hp; simpa only [beq_self_eq_true, ↓reduceIte] using h_smod
    · have hne : (p == 0) = false := beq_eq_false_iff_ne.2 hp
      simpa only [hne, Bool.false_eq_true, ↓reduceIte] using
        (const (encIn := encWidthBPInstance) (encOut := encNat) (decodeDigit w bnd (p - 1)))
  have hdp0 : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        (List.range (w ^ k)).map fun v =>
          if v == encodeDigits w k (fun p =>
              if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))
          then 1 else 0)
      encWidthBPInstance (encList encNat) := by
    refine mapConst (List.range (w ^ k)) fun v _ => ?_
    exact (ComputableInPolyTime.beq (const v) hinitCode).ite (const 1) (const 0)
  have hiter : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        ((kPassDPStep k w (P, splitPasses P.steps))^[P.numInputs]
          (0, (List.range (w ^ k)).map fun v =>
            if v == encodeDigits w k (fun p =>
                if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))
            then 1 else 0)))
      encWidthBPInstance (encProd encUnary (encList encNat)) := by
    let B : WidthBPInstance → ℕ := fun P =>
      2 * P.numInputs + 1 + w ^ k * (2 * (P.numInputs + 1) + 1)
    have hB : PolyBounded (fun P => (encWidthBPInstance P).length) B := by
      have hnB : PolyBounded (fun P => (encWidthBPInstance P).length)
          (fun P => P.numInputs) := h_n.polyBounded
      exact (((PolyBounded.const 2).mul hnB).add (.const 1)).add
        ((PolyBounded.const (w ^ k)).mul
          (((PolyBounded.const 2).mul (hnB.add (.const 1))).add (.const 1)))
    refine iterateWith (id'.prod h_passes) h_n ((const 0).prod hdp0)
      (computableInPolyTime_kPassDPStep k w) hB ?_
    intro P i hi
    set initSt : ℕ × List ℕ :=
      (0, (List.range (w ^ k)).map fun v =>
        if v == encodeDigits w k (fun p =>
            if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))
        then 1 else 0)
    have hinv : ∀ j : ℕ,
        let st := (kPassDPStep k w (P, splitPasses P.steps))^[j] initSt
        st.1 = j ∧ st.2.length = w ^ k ∧ st.2.sum ≤ 2 ^ j := by
      intro j
      induction j with
      | zero =>
        simp only [initSt, Function.iterate_zero, id_eq, List.length_map, List.length_range,
          pow_zero, true_and]
        rw [sum_map_range_eq_sum_fin]
        by_cases hlt : encodeDigits w k (fun p =>
            if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1)) < w ^ k
        · let v₀ : Fin (w ^ k) := ⟨_, hlt⟩
          rw [Finset.sum_eq_single v₀]
          · simp only [v₀, beq_self_eq_true, ↓reduceIte, le_rfl]
          · intro v _ hne
            have hvne : (v.val == v₀.val) = false :=
              beq_eq_false_iff_ne.2 fun h => hne (Fin.ext h)
            simp only [v₀] at hvne
            simp only [hvne, Bool.false_eq_true, ↓reduceIte]
          · intro h; exact absurd (mem_univ v₀) h
        · have hzero : ∀ v : Fin (w ^ k),
              (if v.val == encodeDigits w k (fun p =>
                  if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))
              then 1 else 0) = 0 := fun v => by
            have hne : (v.val == encodeDigits w k (fun p =>
                if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))) = false :=
              beq_eq_false_iff_ne.2 (by omega)
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simp only [hzero, sum_const_zero, Nat.zero_le]
      | succ j ihj =>
        obtain ⟨hj1, hj2, hjsum⟩ := ihj
        rw [Function.iterate_succ_apply']
        set st := (kPassDPStep k w (P, splitPasses P.steps))^[j] initSt
        simp only [kPassDPStep, hj1, List.length_map, List.length_range, true_and]
        rw [sum_map_range_eq_sum_fin]
        have hinner : ∀ v : Fin (w ^ k),
            ((List.range (w ^ k)).map fun u =>
              (if advanceCode k w P (splitPasses P.steps) j false u == v.val then st.2.getD u 0
                else 0) +
              (if advanceCode k w P (splitPasses P.steps) j true u == v.val then st.2.getD u 0
                else 0)).sum =
            ∑ u : Fin (w ^ k),
              ((if advanceCode k w P (splitPasses P.steps) j false u.val == v.val then
                  st.2.getD u.val 0 else 0) +
               (if advanceCode k w P (splitPasses P.steps) j true u.val == v.val then
                  st.2.getD u.val 0 else 0)) := fun _ =>
          sum_map_range_eq_sum_fin (w ^ k) _
        simp_rw [hinner]
        rw [Finset.sum_comm]
        have hperU (u : Fin (w ^ k)) :
            ∑ v : Fin (w ^ k),
              ((if advanceCode k w P (splitPasses P.steps) j false u.val == v.val then
                  st.2.getD u.val 0 else 0) +
               (if advanceCode k w P (splitPasses P.steps) j true u.val == v.val then
                  st.2.getD u.val 0 else 0)) ≤ 2 * st.2.getD u.val 0 := by
          rw [sum_add_distrib]
          have h1 (bit : Bool) :
              ∑ v : Fin (w ^ k),
                (if advanceCode k w P (splitPasses P.steps) j bit u.val == v.val then
                  st.2.getD u.val 0 else 0) ≤ st.2.getD u.val 0 := by
            by_cases hlt : advanceCode k w P (splitPasses P.steps) j bit u.val < w ^ k
            · let v₀ : Fin (w ^ k) := ⟨_, hlt⟩
              rw [Finset.sum_eq_single v₀]
              · simp only [v₀, beq_self_eq_true, ↓reduceIte, le_rfl]
              · intro v _ hne
                have hvne : (v₀.val == v.val) = false :=
                  beq_eq_false_iff_ne.2 fun h => hne (Fin.ext h.symm)
                simp only [v₀] at hvne
                simp only [hvne, Bool.false_eq_true, ↓reduceIte]
              · intro h; exact absurd (mem_univ v₀) h
            · have hzero : ∀ v : Fin (w ^ k),
                  (if advanceCode k w P (splitPasses P.steps) j bit u.val == v.val then
                    st.2.getD u.val 0 else 0) = 0 := fun v => by
                have hne : (advanceCode k w P (splitPasses P.steps) j bit u.val == v.val) =
                    false := beq_eq_false_iff_ne.2 (by omega)
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
              simp only [hzero, sum_const_zero, Nat.zero_le]
          have := h1 false; have := h1 true; omega
        have hsum_getD : ∑ u : Fin (w ^ k), st.2.getD u.val 0 = st.2.sum := by
          rw [← sum_map_range_eq_sum_fin (w ^ k) (fun u => st.2.getD u 0)]
          have hmap : (List.range (w ^ k)).map (fun u => st.2.getD u 0) = st.2 := by
            refine List.ext_getElem (by rw [List.length_map, List.length_range, hj2])
              fun u hu _ => ?_
            rw [List.length_map, List.length_range] at hu
            simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (hj2 ▸ hu)]
          rw [hmap]
        calc ∑ u : Fin (w ^ k), ∑ v : Fin (w ^ k), _
            ≤ ∑ u : Fin (w ^ k), 2 * st.2.getD u.val 0 := sum_le_sum fun u _ => hperU u
          _ = 2 * st.2.sum := by rw [← mul_sum, hsum_getD]
          _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 hjsum
          _ = 2 ^ (j + 1) := by rw [pow_succ']
    obtain ⟨h1, h2, hsum⟩ := hinv i
    simp only [length_encProd, encUnary_apply, List.length_replicate, h1]
    have hlist_bd :
        (encList encNat ((kPassDPStep k w (P, splitPasses P.steps))^[i] initSt).2).length ≤
        w ^ k * (2 * (P.numInputs + 1) + 1) := by
      have hmem : ∀ a ∈ ((kPassDPStep k w (P, splitPasses P.steps))^[i] initSt).2,
          (encNat a).length ≤ P.numInputs + 1 := fun a ha => by
        have ha_le : a ≤ 2 ^ i := (List.le_sum_of_mem ha).trans hsum
        rw [length_encNat_eq_size]
        have hsz : a.size ≤ i + 1 :=
          Nat.size_le.2 (ha_le.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i)))
        omega
      exact (length_encList_le encNat _ hmem).trans (by rw [h2])
    dsimp only [B]
    omega
  have hdpN := hiter.snd'
  have hsum_out : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        ((List.range (w ^ k)).map fun u =>
          let u' := tailCode k w P (splitPasses P.steps) u
          let okBnd := (List.range (k - 1)).all fun p =>
            decodeDigit w u' p == decodeDigit w bnd p
          let okAcc := P.acceptStates.any (· == decodeDigit w u' (k - 1))
          if okBnd && okAcc then
            ((kPassDPStep k w (P, splitPasses P.steps))^[P.numInputs]
              (0, (List.range (w ^ k)).map fun v =>
                if v == encodeDigits w k (fun p =>
                    if p == 0 then P.startState % P.width else decodeDigit w bnd (p - 1))
                then 1 else 0)).2.getD u 0
          else 0).sum)
      encWidthBPInstance encNat := by
    refine binary_sum.comp (mapConst (List.range (w ^ k)) fun u _ => ?_)
    have hu' : ComputableInPolyTime
        (fun P : WidthBPInstance => tailCode k w P (splitPasses P.steps) u)
        encWidthBPInstance encNat := (computableInPolyTime_tailCode k w u).comp (id'.prod h_passes)
    have hdig (p : ℕ) : ComputableInPolyTime
        (fun P : WidthBPInstance => decodeDigit w (tailCode k w P (splitPasses P.steps) u) p)
        encWidthBPInstance encNat := by
      unfold decodeDigit
      exact binary_mod' (binary_div' hu' (const (w ^ p))) (const w)
    have hokBnd : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          (List.range (k - 1)).all fun p =>
            decodeDigit w (tailCode k w P (splitPasses P.steps) u) p == decodeDigit w bnd p)
        encWidthBPInstance encBool :=
      allConst (List.range (k - 1)) fun p _ =>
        ComputableInPolyTime.beq (hdig p) (const (decodeDigit w bnd p))
    have hokAcc : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          P.acceptStates.any
            (· == decodeDigit w (tailCode k w P (splitPasses P.steps) u) (k - 1)))
        encWidthBPInstance encBool := by
      refine anyWithInput (encWidthBPInstance_acceptStates_polyTime hId) ?_
      exact ComputableInPolyTime.beq (snd _ _) ((hdig (k - 1)).comp (fst _ _))
    have hcond : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          ((List.range (k - 1)).all fun p =>
            decodeDigit w (tailCode k w P (splitPasses P.steps) u) p == decodeDigit w bnd p) &&
          P.acceptStates.any
            (· == decodeDigit w (tailCode k w P (splitPasses P.steps) u) (k - 1)))
        encWidthBPInstance encBool := bool_and.comp (hokBnd.prod hokAcc)
    have hval : ComputableInPolyTime
        (fun P : WidthBPInstance =>
          ((kPassDPStep k w (P, splitPasses P.steps))^[P.numInputs] _).2.getD u 0)
        encWidthBPInstance encNat := listGetDWithInput hdpN (const u) 0
    exact hcond.ite hval (const 0)
  exact hvalid.ite hsum_out (const 0)

private theorem computableInPolyTime_kPassSatCount (k w : ℕ) :
    ComputableInPolyTime (kPassSatCount k w) encWidthBPInstance encNat := by
  open ComputableInPolyTime in
  have hId : ComputableInPolyTime (fun P : WidthBPInstance => P)
      encWidthBPInstance encWidthBPInstance := id'
  have h_n := encWidthBPInstance_numInputs_polyTime hId
  have h_w := encWidthBPInstance_width_polyTime hId
  have h_smod : ComputableInPolyTime (fun P : WidthBPInstance => P.startState % P.width)
      encWidthBPInstance encNat :=
    binary_mod' (encWidthBPInstance_startState_polyTime hId) (unary_to_binary.comp h_w)
  unfold kPassSatCount
  have hw0 : ComputableInPolyTime (fun P : WidthBPInstance => P.width == 0)
      encWidthBPInstance encBool := unary_beq h_w (const 0)
  have hk0 : ComputableInPolyTime (fun _ : WidthBPInstance => k == 0)
      encWidthBPInstance encBool := const (k == 0)
  have hacc0 : ComputableInPolyTime
      (fun P : WidthBPInstance => P.acceptStates.any (· == P.startState % P.width))
      encWidthBPInstance encBool := by
    refine anyWithInput (encWidthBPInstance_acceptStates_polyTime hId) ?_
    exact ComputableInPolyTime.beq (snd _ _) (h_smod.comp (fst _ _))
  have hbr0 : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        if P.acceptStates.any (· == P.startState % P.width) then 2 ^ P.numInputs else 0)
      encWidthBPInstance encNat := hacc0.ite (binary_two_pow.comp h_n) (const 0)
  have hbrK : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        ((List.range (w ^ (k - 1))).map fun bnd =>
          kPassCountForBnd k w P (splitPasses P.steps) bnd).sum)
      encWidthBPInstance encNat :=
    binary_sum.comp
      (mapConst (List.range (w ^ (k - 1))) fun bnd _ =>
        computableInPolyTime_kPassCountForBnd k w bnd)
  exact hw0.ite (const 0) (hk0.ite hbr0 hbrK)

/-- **Native `MultiTapeTM` polynomial-time exact `#SAT` for `k`-pass ordered width-`w` branching
programs**: for every fixed pass count `k` and width bound `w`, one polynomial-time multi-tape
Turing machine computes `P.satCount` on every `k`-pass ordered `WidthBPInstance` with
`P.width ≤ w`. -/
theorem exists_kPassOBDD_polyTime_sharpSatCounter (k w : ℕ) :
    ∃ cnt : WidthBPInstance → ℕ,
      ComputableInPolyTime cnt encWidthBPInstance encNat ∧
      ∀ P, P.width ≤ w → P.IsKPassOrdered k → cnt P = P.satCount :=
  ⟨kPassSatCount k w, computableInPolyTime_kPassSatCount k w,
    fun _ hw hk => kPassSatCount_eq_satCount hw hk⟩

/-! #### Exponential `2 ^ (m / (2 * k))` width lower bound on `dotProduct` -/

private theorem evalVar_cast_append {N m : ℕ} (hN : N = m + m) (x y : BitString m) (v : ℕ) :
    evalVar (hN ▸ Fin.append x y) v = if v < m then evalVar x v else evalVar y (v - m) := by
  subst hN
  by_cases hlt : v < m
  · have hlt2 : v < m + m := by omega
    simp only [hlt, hlt2, ↓reduceIte, evalVar, ↓reduceDIte]
    have hcast : (⟨v, hlt2⟩ : Fin (m + m)) = Fin.castAdd m ⟨v, hlt⟩ := rfl
    rw [hcast, Fin.append_left]
  · simp only [hlt, ↓reduceIte]
    by_cases hlt2 : v < m + m
    · have hsub : v - m < m := by omega
      simp only [evalVar, hlt2, hsub, ↓reduceDIte]
      have hnat : (⟨v, hlt2⟩ : Fin (m + m)) = Fin.natAdd m ⟨v - m, hsub⟩ := by
        ext; dsimp only [Fin.natAdd]; omega
      rw [hnat, Fin.append_right]
    · have hnot : ¬ v - m < m := by omega
      simp only [evalVar, hlt2, hnot, ↓reduceDIte]

/-- **Exponential `2 ^ (m / (2 * k))` width lower bound for `k`-pass ordered branching programs
computing `BitString.dotProduct`**: any `k`-pass ordered `WidthBPInstance` on `m + m` inputs
computing `(x, y) ↦ x ⬝ᵥ y` satisfies `2 ^ m ≤ (max 1 P.width) ^ (2 * k)`. -/
theorem two_pow_le_width_pow_of_kPassOrdered_dotProduct {m k : ℕ}
    (P : WidthBPInstance) (hn : P.numInputs = m + m) (hk : P.IsKPassOrdered k)
    (hP : ∀ x y : BitString m, P.eval (hn ▸ Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ (max 1 P.width) ^ (2 * k) := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero]
    exact Nat.one_le_pow (2 * k) (max 1 P.width) (le_max_left 1 P.width)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hw1 : 1 ≤ P.width := by
    by_contra h
    have hw0 : P.width = 0 := by omega
    let x₀ : BitString m := fun _ => true
    let y₀ : BitString m := fun i => decide (i = ⟨0, hm1⟩)
    have hdot : x₀ ⬝ᵥ y₀ = true := by
      rw [dotProduct, Finset.sum_eq_single (⟨0, hm1⟩ : Fin m)]
      · simp only [x₀, y₀, decide_true, Bool.mul_eq_and, Bool.and_true]
      · intro i _ hne
        simp only [y₀, hne, decide_false, Bool.mul_eq_and, Bool.and_false]
        rfl
      · intro h; exact absurd (mem_univ _) h
    have hev := hP x₀ y₀
    simp only [WidthBPInstance.eval, hw0, ↓reduceIte, hdot] at hev
    exact Bool.noConfusion hev
  rw [max_eq_right hw1]
  set w := P.width
  set passes := splitPasses P.steps
  have hpass_split (p : ℕ) :
      passes.getD p [] =
        (passes.getD p []).filter (fun st => decide (st.var < m)) ++
        (passes.getD p []).filter (fun st => decide (m ≤ st.var)) := by
    have hsort : (passes.getD p []).Pairwise fun a b => a.var ≤ b.var := by
      by_cases hp : p < passes.length
      · rw [List.getD_eq_getElem _ _ hp]
        exact pairwise_of_mem_splitPasses P.steps _ (List.getElem_mem hp)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact List.Pairwise.nil
    have hpart : ∀ (l : List WidthBPStep), l.Pairwise (fun a b => a.var ≤ b.var) →
        l = l.filter (fun st => decide (st.var < m)) ++
            l.filter (fun st => decide (m ≤ st.var)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
        simp only [List.filter_cons]
        by_cases hlt : a.var < m
        · have hge : ¬ m ≤ a.var := by omega
          simp only [hlt, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          exact congrArg (a :: ·) (ih hl')
        · have hge : m ≤ a.var := by omega
          have h1 : l.filter (fun st => decide (st.var < m)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb; simp only [decide_eq_true_eq]; have := ha b hb; omega
          have h2 : l.filter (fun st => decide (m ≤ st.var)) = l := by
            rw [List.filter_eq_self]
            intro b hb; simp only [decide_eq_true_eq]; have := ha b hb; omega
          simp only [hlt, hge, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            h1, h2, List.nil_append]
    exact hpart _ hsort
  have hflat_k : ((List.range k).map fun p => passes.getD p []).flatten = P.steps := by
    have hlen : passes.length ≤ k := hk
    rw [range_split_prefix hlen, List.map_append, List.flatten_append]
    have h1 : (List.range passes.length).map (fun p => passes.getD p []) = passes := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun i hi _ => ?_
      rw [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
    have h2 : (((List.range (k - passes.length)).map (· + passes.length)).map
        fun p => passes.getD p []).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := hl
      exact List.getD_eq_default _ _ (by omega)
    rw [h1, h2, List.append_nil]
    exact flatten_splitPasses P.steps
  let leftEval (p : ℕ) (x : BitString m) (s : Fin w) : Fin w :=
    ⟨((passes.getD p []).filter fun st => decide (st.var < m)).foldl
        (fun u st => st.nextState w (evalVar x st.var) u) s.val % w, Nat.mod_lt _ hw1⟩
  let rightEval (p : ℕ) (y : BitString m) (s : Fin w) : Fin w :=
    ⟨((passes.getD p []).filter fun st => decide (m ≤ st.var)).foldl
        (fun u st => st.nextState w (evalVar y (st.var - m)) u) s.val % w, Nat.mod_lt _ hw1⟩
  have hfold_mod : ∀ (l : List WidthBPStep) (f : WidthBPStep → Bool) (s : ℕ),
      s < w → l.foldl (fun u st => st.nextState w (f st) u) s < w := by
    intro l f
    induction l with
    | nil => intro s hs; exact hs
    | cons _ _ ih => intro _ _; exact ih _ (Nat.mod_lt _ hw1)
  have hpass_xy (p : ℕ) (x y : BitString m) (s : Fin w) :
      evalWidthBPSteps w (passes.getD p []) (hn ▸ Fin.append x y) s.val =
        (rightEval p y (leftEval p x s)).val := by
    conv_lhs => rw [hpass_split p]
    rw [evalWidthBPSteps, List.foldl_append]
    have hleft_eq :
        ((passes.getD p []).filter fun st => decide (st.var < m)).foldl
          (fun u st => st.nextState w (evalVar (hn ▸ Fin.append x y) st.var) u) s.val =
        (leftEval p x s).val := by
      have hcongr :
          ((passes.getD p []).filter fun st => decide (st.var < m)).foldl
            (fun u st => st.nextState w (evalVar (hn ▸ Fin.append x y) st.var) u) s.val =
          ((passes.getD p []).filter fun st => decide (st.var < m)).foldl
            (fun u st => st.nextState w (evalVar x st.var) u) s.val := by
        refine foldl_congr_mem fun u st hmem => ?_
        have hlt : st.var < m := of_decide_eq_true (List.mem_filter.1 hmem).2
        rw [evalVar_cast_append hn x y st.var, ite_eq_left hlt]
      rw [hcongr]
      exact (Nat.mod_eq_of_lt (hfold_mod _ _ s.val s.isLt)).symm
    rw [hleft_eq]
    have hright_eq :
        ((passes.getD p []).filter fun st => decide (m ≤ st.var)).foldl
          (fun u st => st.nextState w (evalVar (hn ▸ Fin.append x y) st.var) u)
          (leftEval p x s).val =
        ((passes.getD p []).filter fun st => decide (m ≤ st.var)).foldl
          (fun u st => st.nextState w (evalVar y (st.var - m)) u) (leftEval p x s).val := by
      refine foldl_congr_mem fun u st hmem => ?_
      have hge : m ≤ st.var := of_decide_eq_true (List.mem_filter.1 hmem).2
      have hnot : ¬ st.var < m := by omega
      rw [evalVar_cast_append hn x y st.var, ite_eq_right hnot]
    rw [hright_eq]
    exact (Nat.mod_eq_of_lt (hfold_mod _ _ (leftEval p x s).val (leftEval p x s).isLt)).symm
  let s₀ : Fin w := ⟨P.startState % w, Nat.mod_lt _ hw1⟩
  let prevState (τ : Fin k → Fin w × Fin w) (p : Fin k) : Fin w :=
    if h : p.val = 0 then s₀ else (τ ⟨p.val - 1, by omega⟩).2
  let A (τ : Fin k → Fin w × Fin w) : Finset (BitString m) :=
    univ.filter fun x => ∀ p : Fin k, leftEval p.val x (prevState τ p) = (τ p).1
  let B (τ : Fin k → Fin w × Fin w) : Finset (BitString m) :=
    univ.filter fun y => ∀ p : Fin k, rightEval p.val y (τ p).1 = (τ p).2
  let finalOf (τ : Fin k → Fin w × Fin w) : Fin w :=
    if hk0 : 0 < k then (τ ⟨k - 1, by omega⟩).2 else s₀
  have hmono (τ : Fin k → Fin w × Fin w) :
      ∀ x ∈ A τ, ∀ y ∈ B τ, x ⬝ᵥ y = P.acceptStates.any (· == (finalOf τ).val) := by
    intro x hx y hy
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    have hstate : ∀ (r : ℕ) (hr : r ≤ k),
        evalWidthBPSteps w (((List.range r).map fun p => passes.getD p []).flatten)
          (hn ▸ Fin.append x y) s₀.val =
        (if hr0 : 0 < r then (τ ⟨r - 1, by omega⟩).2 else s₀).val := by
      intro r hr
      induction r with
      | zero => simp only [List.range_zero, List.map_nil, List.flatten_nil, evalWidthBPSteps,
          List.foldl_nil, lt_self_iff_false, ↓reduceDIte]
      | succ r ihr =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, evalWidthBPSteps, List.foldl_append]
        change evalWidthBPSteps w (passes.getD r []) (hn ▸ Fin.append x y)
            (evalWidthBPSteps w _ (hn ▸ Fin.append x y) s₀.val) = _
        rw [ihr (by omega)]
        let pr : Fin k := ⟨r, by omega⟩
        have hprev : (if hr0 : 0 < r then (τ ⟨r - 1, by omega⟩).2 else s₀) = prevState τ pr := by
          dsimp only [prevState, pr]
          rcases eq_or_ne r 0 with rfl | hrne
          · simp only [lt_self_iff_false, ↓reduceDIte]
          · have hpos : 0 < r := Nat.pos_of_ne_zero hrne
            simp only [hpos, hrne, ↓reduceDIte]
        rw [hprev, hpass_xy r x y (prevState τ pr), hx' pr, hy' pr]
        simp only [Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte, pr]
    have hfin := hstate k le_rfl
    rw [hflat_k] at hfin
    rw [← hP x y]
    have hwne : P.width ≠ 0 := by omega
    simp only [WidthBPInstance.eval, hwne, ↓reduceIte]
    change P.acceptStates.any (· == evalWidthBPSteps w P.steps (hn ▸ Fin.append x y) s₀.val) = _
    rw [hfin]
  have hrect_le (τ : Fin k → Fin w × Fin w) : #(A τ) * #(B τ) ≤ 2 ^ m := by
    have h := card_mul_le_two_pow_of_dotProduct_eq (A τ) (B τ)
      (P.acceptStates.any (· == (finalOf τ).val)) (hmono τ)
    simpa only [Fintype.card_fin] using h
  have hcover : ∀ x y : BitString m, ∃ τ : Fin k → Fin w × Fin w, x ∈ A τ ∧ y ∈ B τ := by
    intro x y
    let run : ℕ → Fin w := fun r =>
      ⟨evalWidthBPSteps w (((List.range r).map fun p => passes.getD p []).flatten)
          (hn ▸ Fin.append x y) s₀.val,
        hfold_mod _ _ s₀.val s₀.isLt⟩
    let τ : Fin k → Fin w × Fin w := fun p =>
      (leftEval p.val x (run p.val), rightEval p.val y (leftEval p.val x (run p.val)))
    have hrun_succ (p : Fin k) : run (p.val + 1) = (τ p).2 := by
      apply Fin.ext
      dsimp only [run, τ]
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, evalWidthBPSteps, List.foldl_append]
      exact hpass_xy p.val x y (run p.val)
    have hprev_eq (p : Fin k) : prevState τ p = run p.val := by
      dsimp only [prevState]
      split_ifs with hp0
      · apply Fin.ext
        simp only [run, hp0, List.range_zero, List.map_nil, List.flatten_nil, evalWidthBPSteps,
          List.foldl_nil]
      · have hsucc : (⟨p.val - 1, by omega⟩ : Fin k).val + 1 = p.val := by
          dsimp only; omega
        rw [← hrun_succ ⟨p.val - 1, by omega⟩, hsucc]
    refine ⟨τ, mem_filter.2 ⟨mem_univ x, fun p => ?_⟩, mem_filter.2 ⟨mem_univ y, fun p => rfl⟩⟩
    rw [hprev_eq p]
  have hsub : (univ : Finset (BitString m × BitString m)) ⊆
      univ.biUnion fun τ : Fin k → Fin w × Fin w => A τ ×ˢ B τ := by
    intro xy _
    obtain ⟨τ, hx, hy⟩ := hcover xy.1 xy.2
    exact mem_biUnion.2 ⟨τ, mem_univ τ, mem_product.2 ⟨hx, hy⟩⟩
  have htot : 2 ^ m * 2 ^ m ≤ w ^ (2 * k) * 2 ^ m := by
    calc 2 ^ m * 2 ^ m
        = #(univ : Finset (BitString m × BitString m)) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ #(univ.biUnion fun τ : Fin k → Fin w × Fin w => A τ ×ˢ B τ) := card_le_card hsub
      _ ≤ ∑ τ : Fin k → Fin w × Fin w, #(A τ ×ˢ B τ) := card_biUnion_le
      _ = ∑ τ : Fin k → Fin w × Fin w, #(A τ) * #(B τ) :=
          sum_congr rfl fun _ _ => card_product _ _
      _ ≤ ∑ _τ : Fin k → Fin w × Fin w, 2 ^ m := sum_le_sum fun τ _ => hrect_le τ
      _ = w ^ (2 * k) * 2 ^ m := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, ← sq, ← pow_mul, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right htot (by positivity : 0 < 2 ^ m)

end KPassOBDD

/-! ### Part 5: `E^NP` all-width transfer corollaries (dominated by Part 1) -/

section ENPAllWidth

/-- **`E^NP`-transfer corollary for `WidthBPInstance` (dominated by Part 1)**: transferring
`Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` via `compileWidthBP`
gives `ε > 0` and `L ∈ ENP encBits` such that at infinitely many input lengths `N`, for every width
`w ≥ 2` and every `P : WidthBPInstance` with `P.numInputs = N` and `P.width = w` computing
`L.slice N`, `ε * N * √(log₂ N) < w * ⌈log₂ w⌉ * (P.steps.length + 1)`.

Scope and root note: although stated with no Lean hypotheses, this corollary follows via
`Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` from
`ContractionCounting.exists_circuitSatCounter_sizeBudget` /
`ContractionCounting.exists_modelCounter` (implementing the `¬ETH` fast contraction-counting
algorithm of the non-peer-reviewed manuscript [OpenAI2026ETH]). As a lower bound it is strictly
dominated by Part 1's root-free elementary Nečiporuk bound
`mul_le_length_monoidProgram_elementDistinctness` (which yields a quadratic-order bound on
`elementDistinctness` in `P` for `M = Function.End (Fin w)`); it is included solely for the
`E^NP`-transfer pipeline. -/
theorem exists_mem_ENP_frequently_widthBP_length_gt :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ N : ℕ in atTop,
        ∀ (P : WidthBPInstance) (hn : P.numInputs = N),
          2 ≤ P.width →
          (∀ x : BitString N, P.eval (hn.symm ▸ x) = L.slice N x) →
          ε * (N : ℝ) * Real.sqrt (Real.logb 2 N) <
            (P.width : ℝ) * (Nat.clog 2 P.width : ℝ) * ((P.steps.length : ℝ) + 1) := by
  obtain ⟨L, hL_mem, c, hc, hfreq⟩ := exists_mem_ENP_frequently_lt_circuitComplexity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * Real.sqrt (Real.log 2) / 6, by positivity, L, hL_mem,
    hfreq.mono fun N hN P hn hw hcomp => ?_⟩
  subst hn
  have hcomp_c :
      (compileWidthBP P).Computes Boolean.interpretation (single (L.slice P.numInputs)) := by
    rw [Circuit.computes_single_iff]
    intro x
    rw [eval_compileWidthBP, hcomp x]
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation fun op => by
      cases op <;> simp
  obtain ⟨d, hd_eval, hd_size⟩ := (compileWidthBP P).exists_simulation_le hsim
  have hcomp_d : d.Computes (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) := by
    intro x
    rw [congrFun hd_eval x]
    exact hcomp_c x
  have hle_nat : complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) ≤
      6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) :=
    (complexity_le_of_computes d hcomp_d).trans <|
      (hd_size.trans_eq (Nat.one_mul _)).trans (size_compileWidthBP_le_six_mul hw)
  have hle_r : (complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) : ℝ) ≤
      6 * ((P.width : ℝ) * (Nat.clog 2 P.width : ℝ) * ((P.steps.length : ℝ) + 1)) := by
    have : ((complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) : ℕ) : ℝ) ≤
        ((6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    push_cast at this
    linarith
  have hsqrt : Real.sqrt (Real.log (P.numInputs : ℝ)) =
      Real.sqrt (Real.log 2) * Real.sqrt (Real.logb 2 P.numInputs) := by
    rw [← Real.sqrt_mul hlog2_pos.le, Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  rw [hsqrt] at hN
  have hmul :
      6 * (c * Real.sqrt (Real.log 2) / 6 * (P.numInputs : ℝ) *
        Real.sqrt (Real.logb 2 P.numInputs)) =
        c * (P.numInputs : ℝ) *
          (Real.sqrt (Real.log 2) * Real.sqrt (Real.logb 2 P.numInputs)) := by
    ring
  linarith

/-- **`E^NP`-transfer corollary for single-start-state `MonoidProgram` over `Function.End (Fin w)`
(dominated by Part 1)**: transferring `exists_mem_ENP_frequently_widthBP_length_gt` via
`WidthBPInstance.ofMonoidProgram` gives `ε > 0` and `L ∈ ENP encBits` such that at infinitely many
`N`, for every `w ≥ 2`, `P : MonoidProgram (Fin N) Bool (Function.End (Fin w))`, `s₀ : Fin w`, and
`A : Set (Fin w)` deciding `L.slice N` (`∀ x, L.slice N x = true ↔ P.eval x s₀ ∈ A`),
`ε * N * √(log₂ N) < w * ⌈log₂ w⌉ * (P.toList.length + 1)`.

Scope and root note: follows via `exists_mem_ENP_frequently_widthBP_length_gt` from
`ContractionCounting.exists_circuitSatCounter_sizeBudget` /
`ContractionCounting.exists_modelCounter` (implementing the `¬ETH` fast contraction-counting
algorithm of the non-peer-reviewed manuscript [OpenAI2026ETH]), and is strictly dominated as a
lower bound by Part 1's root-free elementary `mul_le_length_monoidProgram_elementDistinctness`;
included for the `E^NP`-transfer pipeline only. -/
theorem exists_mem_ENP_frequently_end_program_length_gt :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ N : ℕ in atTop,
        ∀ (w : ℕ) (_ : 2 ≤ w) (P : MonoidProgram (Fin N) Bool (Function.End (Fin w)))
          (s₀ : Fin w) (A : Set (Fin w)),
          (∀ x : BitString N, L.slice N x = true ↔ P.eval x s₀ ∈ A) →
          ε * (N : ℝ) * Real.sqrt (Real.logb 2 N) <
            (w : ℝ) * (Nat.clog 2 w : ℝ) * ((P.toList.length : ℝ) + 1) := by
  obtain ⟨ε, hε, L, hL_mem, hfreq⟩ := exists_mem_ENP_frequently_widthBP_length_gt
  refine ⟨ε, hε, L, hL_mem, hfreq.mono fun N hN w hw P s₀ A hdec => ?_⟩
  let inst := WidthBPInstance.ofMonoidProgram P s₀ A
  have hcomp : ∀ x : BitString N, inst.eval x = L.slice N x := fun x => by
    rw [Bool.eq_iff_iff, WidthBPInstance.eval_ofMonoidProgram, ← hdec x]
  have h := hN inst rfl hw hcomp
  simpa only [inst, WidthBPInstance.ofMonoidProgram_width,
    WidthBPInstance.ofMonoidProgram_steps_length] using h

/-- **`E^NP`-transfer corollary for Barrington `σ`-computation over `Function.End (Fin w)`
(dominated by Part 1)**: the same `L ∈ ENP encBits` from
`exists_mem_ENP_frequently_widthBP_length_gt` resists every `σ`-computing program (`σ ≠ 1`) over
`Function.End (Fin w)` for all widths `w ≥ 2`, giving
`ε * N * √(log₂ N) < w * ⌈log₂ w⌉ * (P.toList.length + 1)` infinitely often.

Scope and root note: follows via `exists_mem_ENP_frequently_end_program_length_gt` from
`ContractionCounting.exists_circuitSatCounter_sizeBudget` /
`ContractionCounting.exists_modelCounter` (implementing the `¬ETH` fast contraction-counting
algorithm of the non-peer-reviewed manuscript [OpenAI2026ETH]), and is strictly dominated as a
lower bound by Part 1's root-free elementary `mul_le_length_monoidProgram_elementDistinctness`;
included for the `E^NP`-transfer pipeline only. -/
theorem exists_mem_ENP_frequently_end_computes_length_gt :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ N : ℕ in atTop,
        ∀ (w : ℕ) (_ : 2 ≤ w) (P : MonoidProgram (Fin N) Bool (Function.End (Fin w)))
          (σ : Function.End (Fin w)),
          σ ≠ 1 → P.Computes σ (L.slice N) →
          ε * (N : ℝ) * Real.sqrt (Real.logb 2 N) <
            (w : ℝ) * (Nat.clog 2 w : ℝ) * ((P.toList.length : ℝ) + 1) := by
  obtain ⟨ε, hε, L, hL_mem, hfreq⟩ := exists_mem_ENP_frequently_end_program_length_gt
  refine ⟨ε, hε, L, hL_mem, hfreq.mono fun N hN w hw P σ hσ hcomp => ?_⟩
  have hex : ∃ s₀ : Fin w, σ s₀ ≠ s₀ := by
    by_contra hall
    push Not at hall
    exact hσ (funext hall)
  obtain ⟨s₀, hs₀⟩ := hex
  refine hN w hw P s₀ {σ s₀} fun x => ?_
  rw [hcomp x, Set.mem_singleton_iff]
  cases L.slice N x with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, false_iff]; exact hs₀.symm
  | true => simp only [↓reduceIte]

end ENPAllWidth

end Cslib.BranchingPrograms
