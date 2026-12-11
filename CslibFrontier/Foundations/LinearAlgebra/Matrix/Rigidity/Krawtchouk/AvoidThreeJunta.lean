/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Cslib.Computability.Circuit.Depth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.FieldTheory.Finite.Basic

/-!
# Complete 256-function `NC⁰_3` partition and deterministic Tier-I `Avoid`

This module formalizes two original results on 3-juntas and `NC⁰_3` range avoidance:

* **Complete 256-function / 14-NPN-class partition of 3-juntas:** under input
  permutations, input negations, and output negation (NPN equivalence), all `256` Boolean
  functions `{0, 1}^3 → {0, 1}` partition into exactly `14` invariant NPN classes
  `{0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105}` across four exact tiers:
  - **Tier I (one-sided affine-fiber, `8` classes, `88` functions):** `4` affine classes
    (`0, 15, 60, 105`; `16` functions), `2` unate `AND` classes (`1, 3`; `40` functions), and
    **`2` non-unate, non-affine classes**: `canon = 6` (`(x₁ ⊕ x₂) ∧ ¬x₃`, `24` functions,
    `|L| = 1`) and `canon = 24` (`EQ_3 / NAE_3`, `8` functions, `|L| = 0`).
  - **Tier II (unate non-affine-fiber, `2` classes `7, 23`, `56` functions).**
  - **Tier III (balanced non-unate quadratic with `|L| ≥ 1`, `2` classes `27` (`MUX`, `|L| = 1`)
    and `30` (`g_3`, `|L| = 2`), `48` functions).**
  - **Tier IV (unbalanced non-unate cubic with `|L| = 0`, `2` classes `22, 25`, `64` functions).**
  Total: `88 + 56 + 48 + 64 = 256`, with NPN invariance of unateness, one-sided affine-fiber
  status, and linearizer count `|L(f)|` verified across all `256` truth tables by kernel `decide`
  (zero `native_decide`).
* **Executable greedy affine-fiber rank-climbing `Avoid` solver at minimal stretch `m = n + 1`:**
  for any `n, m` with `n + 1 ≤ m` and any `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m`
  whose gates all lie in Tier I (allowing arbitrary mixes of non-unate `canon = 6` and
  `EQ_3 / NAE_3` `canon = 24` gates, as well as repeated input wires), `solveTier1Avoid C` computes
  an output vector `y : Fin m → ZMod 2` proved to lie strictly outside
  `Set.range (evalNC03Circuit C)` (`solveTier1Avoid_not_mem_range`).

Note on scope: `NC03Circuit` is a local flat 3-junta circuit model for `1 ≤ n` inputs (when
`1 ≤ m`, `wires : Fin 3 → Fin n` inherently forces `1 ≤ n`, proved in `NC03Circuit.one_le_inputs`),
bridged directly to canonical `Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 3 (ZMod 2))`
via `NC03Circuit.toCircuit` (size `m`, fan-in `≤ 3`, depth `≤ 1`, identical evaluation). We prove
functional correctness (`y ∉ Set.range (evalNC03Circuit C)` and
`y ∉ Set.range (C.toCircuit.eval Cslib.Circuits.fullInterpretation)`) of the executable sorted
row-echelon algorithm (which performs at most `n + 1` row-echelon insertions; lowering
`solveTier1Avoid` to a canonical `WordRAM` / `MultiTapeTM` runtime bound remains tracked in issue
#1231). Valiant linear-rank rigidity, `PH^{cc}` separation, and `P ≠ NP` remain open.

## Main definitions

* `Cslib.KrawtchoukRigidity.JuntaTier`: the four 3-junta tiers (`tierI`, `tierII`, `tierIII`,
  `tierIV`).
* `Cslib.KrawtchoukRigidity.evalJunta3`, `Cslib.KrawtchoukRigidity.evalJunta3Vec`: evaluation of a
  truth table `tt : Fin 256` on `Bool` / `Fin 3 → ZMod 2`.
* `Cslib.KrawtchoukRigidity.isUnate3`, `Cslib.KrawtchoukRigidity.hasAffineFiber3`,
  `Cslib.KrawtchoukRigidity.linearizerCount3`, `Cslib.KrawtchoukRigidity.tierOfJunta3`:
  computable NPN-invariant classifiers.
* `Cslib.KrawtchoukRigidity.NC03Gate`, `Cslib.KrawtchoukRigidity.NC03Circuit`,
  `Cslib.KrawtchoukRigidity.evalNC03Circuit`: local flat `NC⁰_3` circuit model over `ZMod 2` (with
  arbitrary wire reuse), bridged via `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit` to canonical
  `Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 3 (ZMod 2))`.
* `Cslib.KrawtchoukRigidity.solveTier1Avoid`: executable sorted row-echelon affine-fiber
  rank-climbing `Avoid` solver.

## Main results

* `Cslib.KrawtchoukRigidity.junta3_tier_counts`: `88 + 56 + 48 + 64 = 256`.
* `Cslib.KrawtchoukRigidity.junta3_npnCanons14_pairwise_inequiv`,
  `Cslib.KrawtchoukRigidity.junta3_npnCanons14_orbit_sizes`,
  `Cslib.KrawtchoukRigidity.junta3_npn_partition_14`: the `14` canonical representatives
  `[0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105]` are pairwise NPN-inequivalent, uniquely
  partition all `256` truth tables (`∀ tt : Fin 256, ∃! c, c ∈ npnCanons14 ∧ isNpnEquiv3 c tt`),
  and have orbit sizes summing to `256`.
* `Cslib.KrawtchoukRigidity.junta3_nonunate_tierI_and_tierIII_classes`: exact verification of the
  two non-unate non-affine Tier-I NPN classes `canon = 6` (`24` functions) and `canon = 24`
  (`EQ_3 / NAE_3`, `8` functions), alongside affine `XOR_2` (`6`), `XOR_3` (`2`), total `40`
  non-unate Tier-I functions, and Tier-III classes `canon = 27` (`24`) and `canon = 30` (`24`).
* `Cslib.KrawtchoukRigidity.junta3_npn_generators_invariant`: NPN invariance of `isUnate3`,
  `hasAffineFiber3`, `linearizerCount3`, and `tierOfJunta3` under all NPN generators.
* `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit_eval`,
  `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit_depth_le_one`,
  `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit_fanInAtMost`: semantic and depth/fan-in bridge
  from `NC03Circuit` to canonical `Cslib.Circuits.Circuit`.
* `Cslib.KrawtchoukRigidity.solveTier1Avoid_not_mem_range`,
  `Cslib.KrawtchoukRigidity.solveTier1Avoid_not_mem_range_toCircuit`: unconditional soundness of
  `solveTier1Avoid` for all mixed Tier-I circuits with `n + 1 ≤ m` (including via canonical
  `Cslib.Circuits.Circuit.eval`).
-/

public section

namespace Cslib.KrawtchoukRigidity

open Finset

/-! ### 3-junta truth tables, NPN symmetries, and computable classifiers -/

/-- The four `NC⁰_3` 3-junta tiers. -/
inductive JuntaTier : Type
  | tierI
  | tierII
  | tierIII
  | tierIV
  deriving DecidableEq, Repr

/-- Read bit `x ∈ {0..7}` of a 3-junta truth table `tt : Fin 256`. -/
@[expose] def evalJunta3Bit (tt : Fin 256) (x : Nat) : Bool :=
  ((tt.val >>> x) &&& 1) == 1

/-- Evaluate a 3-junta truth table `tt : Fin 256` on three Booleans `(b₀, b₁, b₂)`. -/
@[expose] def evalJunta3 (tt : Fin 256) (b₀ b₁ b₂ : Bool) : Bool :=
  let idx : Nat := (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0)
  evalJunta3Bit tt idx

/-- Evaluate a 3-junta truth table `tt : Fin 256` on `x : Fin 3 → ZMod 2`. -/
@[expose] def evalJunta3Vec (tt : Fin 256) (x : Fin 3 → ZMod 2) : ZMod 2 :=
  if evalJunta3 tt (x 0 == 1) (x 1 == 1) (x 2 == 1) then 1 else 0

/-- Hamming weight of a 3-junta truth table `tt : Fin 256`. -/
@[expose] def weight3 (tt : Fin 256) : Nat :=
  (List.range 8).countP (evalJunta3Bit tt)

/-- Exact unateness check on a 3-junta truth table `tt : Fin 256`: there exists an input-negation
mask `flips ∈ {0..7}` making `x ↦ tt(x ⊕ flips)` monotone on `{0, 1}^3`. -/
@[expose] def isUnate3 (tt : Fin 256) : Bool :=
  (List.range 8).any fun flips =>
    (List.range 8).all fun x =>
      let fx := evalJunta3Bit tt (x ^^^ flips)
      (List.range 3).all fun b =>
        if (x &&& (1 <<< b)) == 0 then
          !fx || evalJunta3Bit tt ((x ||| (1 <<< b)) ^^^ flips)
        else
          true

/-- Count single-variable linearizers `v ∈ {0, 1, 2}` such that both restrictions `x_v = 0` and
`x_v = 1` are `𝔽_2`-affine (equivalently, have even parity across all 4 assignments). -/
@[expose] def linearizerCount3 (tt : Fin 256) : Nat :=
  let remPairs : List (Nat × Nat × Nat) := [(0, 1, 2), (1, 0, 2), (2, 0, 1)]
  remPairs.countP fun (v, r0, r1) =>
    [0, 1].all fun val =>
      let b0 := evalJunta3Bit tt (val <<< v)
      let b1 := evalJunta3Bit tt ((val <<< v) ||| (1 <<< r0))
      let b2 := evalJunta3Bit tt ((val <<< v) ||| (1 <<< r1))
      let b3 := evalJunta3Bit tt ((val <<< v) ||| (1 <<< r0) ||| (1 <<< r1))
      xor (xor b0 b1) (xor b2 b3) == false

/-- Exact `𝔽_2`-affine subspace test for a duplicate-free (`Nodup`) list of points in `{0..7}`
(such as `(List.range 8).filter ...`); lists containing duplicates may return `false`. -/
@[expose] def isAffinePts3 (pts : List Nat) : Bool :=
  match pts with
  | [] => true
  | p0 :: _ =>
      let len := pts.length
      (len == 1 || len == 2 || len == 4 || len == 8) &&
        pts.all fun a => pts.all fun b => pts.contains (a ^^^ b ^^^ p0)

/-- Exact check whether a 3-junta `tt : Fin 256` is one-sided affine-fiber (`f⁻¹(0)` or `f⁻¹(1)`
is an `𝔽_2`-affine subspace of `{0, 1}^3`, possibly empty). -/
@[expose] def hasAffineFiber3 (tt : Fin 256) : Bool :=
  [false, true].any fun r =>
    isAffinePts3 ((List.range 8).filter fun x => evalJunta3Bit tt x == r)

/-- Exact degree-3 ANF check: a 3-junta has `𝔽_2`-degree `3` iff its truth table has odd weight. -/
@[expose] def isCubic3 (tt : Fin 256) : Bool :=
  weight3 tt % 2 == 1

/-- Tier classification of every 3-junta `tt : Fin 256`. -/
@[expose] def tierOfJunta3 (tt : Fin 256) : JuntaTier :=
  if hasAffineFiber3 tt then .tierI
  else if isUnate3 tt then .tierII
  else if !isCubic3 tt && weight3 tt == 4 && linearizerCount3 tt ≥ 1 then .tierIII
  else .tierIV

/-! ### NPN group action and 14 canonical representatives -/

/-- The 6 permutations of `{0, 1, 2}` encoded as triples `(p₀, p₁, p₂)`. -/
private def perms3 : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- Apply an NPN symmetry `(perm, inFlip, outFlip)` to a 3-junta truth table `tt : Fin 256`. -/
@[expose] def applyNpn3 (perm : Nat × Nat × Nat) (inFlip : Nat) (outFlip : Bool)
    (tt : Fin 256) : Fin 256 :=
  let (p0, p1, p2) := perm
  let bitOf (x : Nat) : Nat :=
    let b0 := ((x >>> p0) &&& 1) ^^^ (inFlip &&& 1)
    let b1 := ((x >>> p1) &&& 1) ^^^ ((inFlip >>> 1) &&& 1)
    let b2 := ((x >>> p2) &&& 1) ^^^ ((inFlip >>> 2) &&& 1)
    let y := b0 + 2 * b1 + 4 * b2
    let v := xor (evalJunta3Bit tt y) outFlip
    if v then (1 <<< x) else 0
  let val := bitOf 0 + bitOf 1 + bitOf 2 + bitOf 3 + bitOf 4 + bitOf 5 + bitOf 6 + bitOf 7
  ⟨val % 256, Nat.mod_lt _ (by omega)⟩

/-- Check whether `tt₁` and `tt₂` are NPN-equivalent (`∃` perm, input flip, output flip). -/
def isNpnEquiv3 (tt₁ tt₂ : Fin 256) : Bool :=
  perms3.any fun perm =>
    (List.range 8).any fun inFlip =>
      [false, true].any fun outFlip =>
        applyNpn3 perm inFlip outFlip tt₁ == tt₂

/-- The 14 canonical NPN representatives of all 256 3-juntas. -/
@[expose] def npnCanons14 : List (Fin 256) :=
  [0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105]

/-- Depth-`d` binary-tree universal check over `[lo, lo + 2^d)`. -/
private def allPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2 p d lo && allPow2 p d (lo + 2 ^ d)

private theorem allPow2_spec (p : Nat → Bool) :
    ∀ (d lo : Nat), allPow2 p d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, h, k, hlo, hhi => by
      have hk : k = lo := by omega
      subst hk; exact h
  | d + 1, lo, h, k, hlo, hhi => by
      have h12 := (Bool.and_eq_true _ _).mp h
      by_cases hlt : k < lo + 2 ^ d
      · exact allPow2_spec p d lo h12.1 k hlo hlt
      · exact allPow2_spec p d (lo + 2 ^ d) h12.2 k (by omega)
          (by rw [Nat.pow_succ] at hhi; omega)

private theorem forall_fin256_of_allPow2 (p : Fin 256 → Bool)
    (h : allPow2 (fun k => if hk : k < 256 then p ⟨k, hk⟩ else false) 8 0 = true) :
    ∀ x : Fin 256, p x = true := fun x => by
  have hx := allPow2_spec _ 8 0 h x.val (Nat.zero_le _) (by simp)
  simpa [x.isLt] using hx

/-- Depth-`d` binary-tree count over `[lo, lo + 2^d)`. -/
private def countPow2 (p : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if p lo then 1 else 0
  | d + 1, lo => countPow2 p d lo + countPow2 p d (lo + 2 ^ d)

private theorem countPow2_eq (p : Nat → Bool) :
    ∀ (d lo : Nat),
      countPow2 p d lo = #((Finset.Ico lo (lo + 2 ^ d)).filter fun k => p k = true)
  | 0, lo => by
      have hsing : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton, Nat.pow_zero]; omega
      simp only [countPow2, hsing, Finset.filter_singleton]
      split_ifs <;> simp
  | d + 1, lo => by
      simp only [countPow2]
      rw [countPow2_eq p d lo, countPow2_eq p d (lo + 2 ^ d)]
      have hunion : Finset.Ico lo (lo + 2 ^ (d + 1)) =
          Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union]; rw [Nat.pow_succ]; omega
      have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d))
          (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) :=
        Finset.Ico_disjoint_Ico_consecutive lo (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]

private theorem card_filter_fin256_eq_countPow2 (p : Fin 256 → Bool) :
    #(univ.filter fun x : Fin 256 => p x = true) =
      countPow2 (fun k => if hk : k < 256 then p ⟨k, hk⟩ else false) 8 0 := by
  rw [countPow2_eq]
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ h => Fin.ext h) ?_
  · simp only [mem_filter, mem_univ, true_and, Finset.mem_Ico] at hx ⊢
    exact ⟨⟨Nat.zero_le _, by simp⟩, by simp [x.isLt, hx]⟩
  · intro k hk
    simp only [mem_filter, Finset.mem_Ico] at hk
    have hlt : k < 256 := by simpa using hk.1.2
    refine ⟨⟨k, hlt⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    simpa [hlt] using hk.2

private theorem testBit_foldl_or {α : Type*} (L : List α) (f : α → Nat) (init k : Nat) :
    (L.foldl (fun acc a => acc ||| f a) init).testBit k =
      (init.testBit k || L.any fun a => (f a).testBit k) := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

/-- 256-bit bitmask encoding the forward NPN orbit of a 3-junta `c : Fin 256`. -/
private def npnOrbitMask3 (c : Fin 256) : Nat :=
  perms3.foldl (fun acc perm =>
    acc ||| ((List.range 8).foldl (fun acc2 inFlip =>
      acc2 ||| ([false, true].foldl (fun acc3 outFlip =>
        acc3 ||| (1 <<< (applyNpn3 perm inFlip outFlip c).val)) 0)) 0)) 0

private theorem testBit_npnOrbitMask3 (c tt : Fin 256) :
    (npnOrbitMask3 c).testBit tt.val = isNpnEquiv3 c tt := by
  have hbeq (x y : Fin 256) : decide (x.val = y.val) = (x == y) := by
    by_cases h : x.val = y.val
    · rw [decide_eq_true h]
      exact (beq_iff_eq.mpr (Fin.ext h)).symm
    · rw [decide_eq_false h]
      exact (beq_false_of_ne fun heq => h (congrArg Fin.val heq)).symm
  simp only [npnOrbitMask3, isNpnEquiv3, testBit_foldl_or, Nat.zero_testBit, Bool.false_or,
    Nat.one_shiftLeft, Nat.testBit_two_pow, hbeq]

private theorem card_filter_isNpnEquiv3_eq (c : Fin 256) :
    #(univ.filter fun tt : Fin 256 => isNpnEquiv3 c tt = true) =
      countPow2 (fun k => (npnOrbitMask3 c).testBit k) 8 0 := by
  rw [card_filter_fin256_eq_countPow2]
  have hcongr : ∀ (d lo : Nat), lo + 2 ^ d ≤ 256 →
      countPow2 (fun k => if hk : k < 256 then isNpnEquiv3 c ⟨k, hk⟩ else false) d lo =
        countPow2 (fun k => (npnOrbitMask3 c).testBit k) d lo := by
    intro d
    induction d with
    | zero =>
        intro lo hlo
        have hlt : lo < 256 := by simp at hlo; omega
        simp only [countPow2, hlt, ↓reduceDIte, ← testBit_npnOrbitMask3 c ⟨lo, hlt⟩]
    | succ d ih =>
        intro lo hlo
        rw [Nat.pow_succ] at hlo
        simp only [countPow2]
        rw [ih lo (by omega), ih (lo + 2 ^ d) (by omega)]
  exact hcongr 8 0 (by decide)

/-- Exact tier sizes `88 + 56 + 48 + 64 = 256` across all 3-juntas. -/
theorem junta3_tier_counts :
    #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierI) = 88 ∧
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierII) = 56 ∧
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierIII) = 48 ∧
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierIV) = 64 := by
  have h1 : #(univ.filter fun tt : Fin 256 => (tierOfJunta3 tt == .tierI) = true) = 88 := by
    rw [card_filter_fin256_eq_countPow2]; decide
  have h2 : #(univ.filter fun tt : Fin 256 => (tierOfJunta3 tt == .tierII) = true) = 56 := by
    rw [card_filter_fin256_eq_countPow2]; decide
  have h3 : #(univ.filter fun tt : Fin 256 => (tierOfJunta3 tt == .tierIII) = true) = 48 := by
    rw [card_filter_fin256_eq_countPow2]; decide
  have h4 : #(univ.filter fun tt : Fin 256 => (tierOfJunta3 tt == .tierIV) = true) = 64 := by
    rw [card_filter_fin256_eq_countPow2]; decide
  simpa only [beq_iff_eq] using ⟨h1, h2, h3, h4⟩

/-- Every Tier-IV 3-junta is unbalanced (`wt ∈ {3, 5}`), non-unate, cubic (`deg = 3`), and has
zero single-variable linearizers (`|L(f)| = 0`). -/
theorem junta3_tierIV_characterization :
    ∀ tt : Fin 256, tierOfJunta3 tt = .tierIV →
      isUnate3 tt = false ∧ isCubic3 tt = true ∧
        (weight3 tt = 3 ∨ weight3 tt = 5) ∧ linearizerCount3 tt = 0 := by
  have hall : ∀ tt : Fin 256,
      (!(tierOfJunta3 tt == .tierIV) ||
        (!isUnate3 tt && isCubic3 tt &&
          (weight3 tt == 3 || weight3 tt == 5) && linearizerCount3 tt == 0)) = true :=
    forall_fin256_of_allPow2 _ (by decide)
  intro tt htt
  have h := hall tt
  simp only [htt, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- NPN invariance of all classifiers under NPN group generators:
`swap01`, `swap12`, `flipIn0`, and `flipOut` generate the full `6 × 8 × 2 = 96`-element NPN group
and preserve `isUnate3`, `hasAffineFiber3`, `linearizerCount3`, and `tierOfJunta3` on all `256`
truth tables. -/
theorem junta3_npn_generators_invariant :
    let gens : List ((Nat × Nat × Nat) × Nat × Bool) :=
      [((1, 0, 2), 0, false), ((0, 2, 1), 0, false), ((0, 1, 2), 1, false), ((0, 1, 2), 0, true)]
    ∀ tt : Fin 256, gens.all (fun (perm, inFlip, outFlip) =>
      let tt' := applyNpn3 perm inFlip outFlip tt
      isUnate3 tt' == isUnate3 tt &&
        hasAffineFiber3 tt' == hasAffineFiber3 tt &&
        linearizerCount3 tt' == linearizerCount3 tt &&
        tierOfJunta3 tt' == tierOfJunta3 tt) = true := by
  exact forall_fin256_of_allPow2 _ (by decide)

/-- Pairwise NPN-inequivalence of the 14 canonical representatives. -/
theorem junta3_npnCanons14_pairwise_inequiv :
    npnCanons14.length = 14 ∧
      npnCanons14.all (fun c₁ =>
        npnCanons14.all fun c₂ =>
          if c₁ == c₂ then true else !isNpnEquiv3 c₁ c₂) = true := by
  decide

/-- Exact non-unate Tier-I and Tier-III NPN classes:
- `canon = 6` (`(x₁ ⊕ x₂) ∧ ¬x₃`): size `24`, non-unate, non-affine, one-sided affine-fiber,
  `|L| = 1`.
- `canon = 24` (`EQ_3 / NAE_3`): size `8`, non-unate, non-affine, one-sided affine-fiber, `|L| = 0`.
- Total non-unate Tier-I functions: `40 = 24 + 8 + 6 + 2` (`32` non-affine plus `6` `XOR_2`
  in `canon = 60` and `2` `XOR_3` in `canon = 105`).
- Tier-III representatives: `canon = 27` (`MUX`, `|L| = 1`, size `24`) and `canon = 30`
  (`g_3`, `|L| = 2`, size `24`). -/
theorem junta3_nonunate_tierI_and_tierIII_classes :
    isUnate3 6 = false ∧ hasAffineFiber3 6 = true ∧ linearizerCount3 6 = 1 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 6 tt = true) = 24 ∧
    isUnate3 24 = false ∧ hasAffineFiber3 24 = true ∧ linearizerCount3 24 = 0 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 24 tt = true) = 8 ∧
    #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierI ∧ isUnate3 tt = false) = 40 ∧
    #(univ.filter fun tt : Fin 256 => isNpnEquiv3 60 tt = true) = 6 ∧
    #(univ.filter fun tt : Fin 256 => isNpnEquiv3 105 tt = true) = 2 ∧
    linearizerCount3 27 = 1 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 27 tt = true) = 24 ∧
    linearizerCount3 30 = 2 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 30 tt = true) = 24 := by
  have h40 : #(univ.filter fun tt : Fin 256 =>
      ((tierOfJunta3 tt == .tierI) && !isUnate3 tt) = true) = 40 := by
    rw [card_filter_fin256_eq_countPow2]; decide
  have h40' : #(univ.filter fun tt : Fin 256 =>
      tierOfJunta3 tt = .tierI ∧ isUnate3 tt = false) = 40 := by
    simpa only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] using h40
  rw [card_filter_isNpnEquiv3_eq 6, card_filter_isNpnEquiv3_eq 24,
    card_filter_isNpnEquiv3_eq 60, card_filter_isNpnEquiv3_eq 105,
    card_filter_isNpnEquiv3_eq 27, card_filter_isNpnEquiv3_eq 30]
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, h40',
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Complete coverage: summing the exact NPN orbit sizes of the 14 canonical representatives in
`npnCanons14` gives `256` (every 3-junta lies in one of the 14 orbits). -/
theorem junta3_npnCanons14_orbit_sizes :
    npnCanons14.map (fun c => #(univ.filter fun tt : Fin 256 => isNpnEquiv3 c tt = true)) =
      [2, 16, 24, 24, 48, 6, 16, 8, 8, 48, 24, 24, 6, 2] := by
  simp_rw [card_filter_isNpnEquiv3_eq]
  decide

/-- **Unique NPN orbit partition of all 256 3-juntas:** every 3-junta truth table `tt : Fin 256`
belongs to the forward NPN orbit of a unique canonical representative `c ∈ npnCanons14`. -/
theorem junta3_npn_partition_14 :
    ∀ tt : Fin 256, ∃! c, c ∈ npnCanons14 ∧ isNpnEquiv3 c tt = true := by
  have hcover : npnCanons14.foldl (fun acc c => acc ||| npnOrbitMask3 c) 0 = 2 ^ 256 - 1 := by
    decide
  have hdisj :
      npnCanons14.all (fun c₁ =>
        npnCanons14.all fun c₂ =>
          if c₁ == c₂ then true
          else (npnOrbitMask3 c₁ &&& npnOrbitMask3 c₂) == 0) = true := by
    decide
  intro tt
  have hbit := congrArg (fun m => m.testBit tt.val) hcover
  rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or, Nat.testBit_two_pow_sub_one] at hbit
  simp only [testBit_npnOrbitMask3, tt.isLt, decide_true] at hbit
  obtain ⟨c, hc_mem, hc_eq⟩ := List.any_eq_true.mp hbit
  refine ⟨c, ⟨hc_mem, hc_eq⟩, fun c' ⟨hc'_mem, hc'_eq⟩ => ?_⟩
  by_contra hne
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp hdisj c' hc'_mem) c hc_mem
  have hbeq : (c' == c) = false := beq_false_of_ne hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpair
  have hand := congrArg (fun m => m.testBit tt.val) hpair
  rw [Nat.testBit_and, Nat.zero_testBit, testBit_npnOrbitMask3, testBit_npnOrbitMask3,
    hc'_eq, hc_eq] at hand
  cases hand

/-! ### Exact affine-fiber extractor for Tier-I 3-juntas -/

/-- Exact affine-fiber specification of a Tier-I 3-junta:
- `.impossible r`: the function never takes value `r` (it is constant `r + 1`),
- `.affine r eqs`: `f(x) = r ↔ ∀ (mask, rhs) ∈ eqs, ⟨mask, x⟩ = rhs` over `ZMod 2`. -/
private inductive FiberSpec3 : Type
  | impossible (r : ZMod 2)
  | affine (r : ZMod 2) (eqs : List (Nat × ZMod 2))
  deriving DecidableEq, Repr

/-- Inner product modulo 2 of a 3-bit mask `m ∈ {0..7}` and `x ∈ {0..7}`. -/
private def dotMask3 (m x : Nat) : ZMod 2 :=
  let b0 : ZMod 2 := if ((m &&& x) &&& 1) == 1 then 1 else 0
  let b1 : ZMod 2 := if (((m &&& x) >>> 1) &&& 1) == 1 then 1 else 0
  let b2 : ZMod 2 := if (((m &&& x) >>> 2) &&& 1) == 1 then 1 else 0
  b0 + b1 + b2

/-- Computable affine-fiber extractor returning `some spec` iff `hasAffineFiber3 tt = true`. -/
private def fiberSpec3 (tt : Fin 256) : Option FiberSpec3 :=
  let pts0 := (List.range 8).filter fun x => evalJunta3Bit tt x == false
  if pts0.isEmpty then
    some (.impossible 0)
  else if isAffinePts3 pts0 then
    match pts0 with
    | [] => some (.impossible 0)
    | p0 :: _ =>
        let eqs := [1, 2, 3, 4, 5, 6, 7].filterMap fun m =>
          let rhs := dotMask3 m p0
          if pts0.all (fun x => dotMask3 m x == rhs) then some (m, rhs) else none
        some (.affine 0 eqs)
  else
    let pts1 := (List.range 8).filter fun x => evalJunta3Bit tt x == true
    if pts1.isEmpty then
      some (.impossible 1)
    else if isAffinePts3 pts1 then
      match pts1 with
      | [] => some (.impossible 1)
      | p0 :: _ =>
          let eqs := [1, 2, 3, 4, 5, 6, 7].filterMap fun m =>
            let rhs := dotMask3 m p0
            if pts1.all (fun x => dotMask3 m x == rhs) then some (m, rhs) else none
          some (.affine 1 eqs)
    else
      none

/-- Decode a 3-bit mask `m` into its coordinate vector `Fin 3 → ZMod 2`. -/
private def maskToVec3 (m : Nat) : Fin 3 → ZMod 2 :=
  fun j => if ((m >>> j.val) &&& 1) == 1 then 1 else 0

private def vec3ToNat (x : Fin 3 → ZMod 2) : Nat :=
  (if x 0 == 1 then 1 else 0) + (if x 1 == 1 then 2 else 0) + (if x 2 == 1 then 4 else 0)

private def fiberSpec3Ok (tt : Fin 256) : Bool :=
  match fiberSpec3 tt with
  | none => !hasAffineFiber3 tt
  | some (.impossible r) =>
      hasAffineFiber3 tt &&
        (List.range 8).all fun x => (if evalJunta3Bit tt x then (1 : ZMod 2) else 0) != r
  | some (.affine r eqs) =>
      hasAffineFiber3 tt &&
        eqs.all (fun e => decide (e.1 < 8)) &&
        (List.range 8).all fun x =>
          ((if evalJunta3Bit tt x then (1 : ZMod 2) else 0) == r) ==
            eqs.all fun e => dotMask3 e.1 x == e.2

private theorem fiberSpec3_check_all : ∀ tt : Fin 256, fiberSpec3Ok tt = true :=
  forall_fin256_of_allPow2 fiberSpec3Ok (by decide)

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem dotMask3_eq_sum_fin :
    ∀ (m : Fin 8) (b0 b1 b2 : ZMod 2),
      dotMask3 m.val (vec3ToNat ![b0, b1, b2]) =
        ∑ j : Fin 3, maskToVec3 m.val j * ![b0, b1, b2] j := by
  decide

private theorem dotMask3_eq_sum {m : Nat} (hm : m < 8) (x : Fin 3 → ZMod 2) :
    dotMask3 m (vec3ToNat x) = ∑ j : Fin 3, maskToVec3 m j * x j := by
  have hx : x = ![x 0, x 1, x 2] := by
    ext j; fin_cases j <;> rfl
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  exact dotMask3_eq_sum_fin ⟨m, hm⟩ (x 0) (x 1) (x 2)

private theorem fiberSpec3_isSome_of_tierI {tt : Fin 256} (ht : tierOfJunta3 tt = .tierI) :
    (fiberSpec3 tt).isSome = true := by
  have haff : hasAffineFiber3 tt = true := by
    by_contra h
    have hf : hasAffineFiber3 tt = false := Bool.eq_false_iff.mpr h
    simp only [tierOfJunta3, hf, Bool.false_eq_true, ↓reduceIte] at ht
    split_ifs at ht
  have hall := fiberSpec3_check_all tt
  simp only [fiberSpec3Ok] at hall
  cases hs : fiberSpec3 tt with
  | none =>
      rw [hs] at hall
      simp [haff] at hall
  | some _ => rfl

private theorem fiberSpec3_impossible_sound {tt : Fin 256} {r : ZMod 2}
    (hs : fiberSpec3 tt = some (.impossible r)) (x : Fin 3 → ZMod 2) :
    evalJunta3Vec tt x ≠ r := by
  have hall := fiberSpec3_check_all tt
  simp only [fiberSpec3Ok, hs] at hall
  have hbits := (Bool.and_eq_true _ _).mp hall |>.2
  have hlt : vec3ToNat x < 8 := by
    have h0 : x 0 = 0 ∨ x 0 = 1 := zmod2_eq_zero_or_one (x 0)
    have h1 : x 1 = 0 ∨ x 1 = 1 := zmod2_eq_zero_or_one (x 1)
    have h2 : x 2 = 0 ∨ x 2 = 1 := zmod2_eq_zero_or_one (x 2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [vec3ToNat, h0, h1, h2]
  have hx := List.all_eq_true.mp hbits (vec3ToNat x) (List.mem_range.mpr hlt)
  simpa [evalJunta3Vec, evalJunta3, vec3ToNat] using hx

private theorem fiberSpec3_affine_sound {tt : Fin 256} {r : ZMod 2} {eqs : List (Nat × ZMod 2)}
    (hs : fiberSpec3 tt = some (.affine r eqs)) (x : Fin 3 → ZMod 2) :
    evalJunta3Vec tt x = r ↔ ∀ e ∈ eqs, (∑ j : Fin 3, maskToVec3 e.1 j * x j) = e.2 := by
  have hall := fiberSpec3_check_all tt
  simp only [fiberSpec3Ok, hs, Bool.and_eq_true] at hall
  have hlt8 : ∀ e ∈ eqs, e.1 < 8 := fun e he => by
    simpa using List.all_eq_true.mp hall.1.2 e he
  have hbits := hall.2
  have hlt : vec3ToNat x < 8 := by
    have h0 : x 0 = 0 ∨ x 0 = 1 := zmod2_eq_zero_or_one (x 0)
    have h1 : x 1 = 0 ∨ x 1 = 1 := zmod2_eq_zero_or_one (x 1)
    have h2 : x 2 = 0 ∨ x 2 = 1 := zmod2_eq_zero_or_one (x 2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [vec3ToNat, h0, h1, h2]
  have hx := List.all_eq_true.mp hbits (vec3ToNat x) (List.mem_range.mpr hlt)
  have hiff : (evalJunta3Vec tt x == r) = true ↔
      (eqs.all fun e => dotMask3 e.1 (vec3ToNat x) == e.2) = true := by
    have : (evalJunta3Vec tt x == r) = (eqs.all fun e => dotMask3 e.1 (vec3ToNat x) == e.2) := by
      simpa [evalJunta3Vec, evalJunta3, vec3ToNat] using beq_iff_eq.mp hx
    rw [this]
  rw [beq_iff_eq, List.all_eq_true] at hiff
  refine hiff.trans ⟨fun h e he => ?_, fun h e he => ?_⟩
  · rw [← dotMask3_eq_sum (hlt8 e he)]; exact beq_iff_eq.mp (h e he)
  · rw [beq_iff_eq, dotMask3_eq_sum (hlt8 e he)]; exact h e he

/-! ### `NC⁰_3` circuits over `ZMod 2` -/

/-- A single `NC⁰_3` gate reading three (not necessarily distinct) input wires `v0, v1, v2 : Fin n`
and computing the 3-junta with truth table `tt : Fin 256`. -/
structure NC03Gate (n : ℕ) : Type where
  /-- Truth table of the 3-junta gate. -/
  tt : Fin 256
  /-- Wire tuple `(v₀, v₁, v₂)` in `Fin n` (repeated wires are permitted). -/
  wires : Fin 3 → Fin n
  deriving DecidableEq

/-- An `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m`. Because each gate stores `wires : Fin 3 → Fin n`,
`NC03Circuit 0 m` is uninhabited whenever `1 ≤ m`. -/
structure NC03Circuit (n m : ℕ) : Type where
  /-- Output gates indexed by `Fin m`. -/
  gates : Fin m → NC03Gate n

/-- Evaluate an `NC⁰_3` circuit on input `x : Fin n → ZMod 2`. -/
@[expose] def evalNC03Circuit {n m : ℕ} (C : NC03Circuit n m) (x : Fin n → ZMod 2) :
    Fin m → ZMod 2 :=
  fun i => evalJunta3Vec (C.gates i).tt (fun j => x ((C.gates i).wires j))

/-- Any nonempty-output `NC03Circuit n m` (`1 ≤ m`) necessarily has `1 ≤ n` inputs. -/
theorem NC03Circuit.one_le_inputs {n m : ℕ} (C : NC03Circuit n m) (hm : 1 ≤ m) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  exact Fin.elim0 ((C.gates ⟨0, hm⟩).wires 0)

/-- Build a flat depth-`≤ 1` straight-line program of `k` 3-junta gates directly from inputs. -/
private def nc03Program {n m : ℕ} (C : NC03Circuit n m) :
    (k : ℕ) → k ≤ m → Cslib.Circuits.Program (Cslib.Circuits.fullSignature 3 (ZMod 2)) n k
  | 0, _ => .empty
  | k + 1, hk =>
      .gate (nc03Program C k (Nat.le_of_succ_le hk))
        ⟨.fn (evalJunta3Vec (C.gates ⟨k, hk⟩).tt),
         fun j => .input ((C.gates ⟨k, hk⟩).wires j)⟩

private theorem nc03Program_fanInAtMost {n m : ℕ} (C : NC03Circuit n m) :
    ∀ (k : ℕ) (hk : k ≤ m), (nc03Program C k hk).FanInAtMost 3
  | 0, _ => trivial
  | k + 1, hk => ⟨nc03Program_fanInAtMost C k (Nat.le_of_succ_le hk), le_rfl⟩

private theorem nc03Program_depth_le_one {n m : ℕ} (C : NC03Circuit n m) :
    ∀ (k : ℕ) (hk : k ≤ m), (nc03Program C k hk).depth ≤ 1
  | 0, _ => Nat.zero_le 1
  | k + 1, hk => by
      rw [nc03Program, Cslib.Circuits.Program.depth_gate, max_le_iff]
      exact ⟨nc03Program_depth_le_one C k (Nat.le_of_succ_le hk),
        (Cslib.Circuits.Line.depth_le_add_one_iff _ _).mpr fun _ => le_rfl⟩

private theorem nc03Program_eval {n m : ℕ} (C : NC03Circuit n m) (x : Fin n → ZMod 2) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin k),
      (nc03Program C k hk).eval Cslib.Circuits.fullInterpretation x i =
        evalNC03Circuit C x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
      cases i using Fin.lastCases with
      | last =>
          simp only [nc03Program, Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval,
            Cslib.Circuits.fullInterpretation, evalNC03Circuit]
          rfl
      | cast j =>
          simpa [nc03Program, Cslib.Circuits.Program.eval_gate_castSucc] using
            nc03Program_eval C x k (Nat.le_of_succ_le hk) j

/-- Canonical `Cslib.Circuits.Circuit` realization of an `NC03Circuit n m` over
`Cslib.Circuits.fullSignature 3 (ZMod 2)` with size `m`, fan-in `≤ 3`, and depth `≤ 1`. -/
def NC03Circuit.toCircuit {n m : ℕ} (C : NC03Circuit n m) :
    Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 3 (ZMod 2)) n m where
  size := m
  program := nc03Program C m le_rfl
  outputs := fun i => .gate i

theorem NC03Circuit.toCircuit_size {n m : ℕ} (C : NC03Circuit n m) :
    C.toCircuit.size = m := by
  simp [NC03Circuit.toCircuit]

theorem NC03Circuit.toCircuit_fanInAtMost {n m : ℕ} (C : NC03Circuit n m) :
    C.toCircuit.FanInAtMost 3 :=
  nc03Program_fanInAtMost C m le_rfl

theorem NC03Circuit.toCircuit_depth_le_one {n m : ℕ} (C : NC03Circuit n m) :
    C.toCircuit.depth ≤ 1 :=
  C.toCircuit.depth_le_program_depth.trans (nc03Program_depth_le_one C m le_rfl)

theorem NC03Circuit.toCircuit_eval {n m : ℕ} (C : NC03Circuit n m) (x : Fin n → ZMod 2) :
    C.toCircuit.eval Cslib.Circuits.fullInterpretation x = evalNC03Circuit C x := by
  funext i
  exact nc03Program_eval C x m le_rfl i

/-! ### Executable sorted row-echelon basis over `ZMod 2` -/

/-- A single reduced row-echelon equation `∑ u, coeff u * x u = rhs` over `ZMod 2` with leading
pivot index `piv : Fin n`. -/
private structure EchelonRow (n : ℕ) : Type where
  /-- Smallest index `u : Fin n` with `coeff u ≠ 0`. -/
  piv : Fin n
  /-- Linear coefficient vector over `ZMod 2`. -/
  coeff : Fin n → ZMod 2
  /-- Right-hand side bit over `ZMod 2`. -/
  rhs : ZMod 2

/-- Outcome of attempting to insert a batch of affine equations into an `EchelonRow` basis. -/
private inductive InsertOutcome (n : ℕ) : Type
  | inconsistent
  | redundant
  | extended (basis : List (EchelonRow n))

/-- Standard inner product `∑ u : Fin n, c u * x u` over `ZMod 2`. -/
private def dotZMod2 {n : ℕ} (c x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ u : Fin n, c u * x u

/-- Lift a 3-variable equation `(mask, rhs)` along a wire tuple `w : Fin 3 → Fin n`, correctly
summing coefficients whenever input wires repeat. -/
private def liftEq3 {n : ℕ} (w : Fin 3 → Fin n) (e : Nat × ZMod 2) :
    (Fin n → ZMod 2) × ZMod 2 :=
  (fun u => ∑ j : Fin 3, if w j = u then maskToVec3 e.1 j else 0, e.2)

private theorem dotZMod2_liftEq3 {n : ℕ} (w : Fin 3 → Fin n) (e : Nat × ZMod 2)
    (x : Fin n → ZMod 2) :
    dotZMod2 (liftEq3 w e).1 x = ∑ j : Fin 3, maskToVec3 e.1 j * x (w j) := by
  simp only [dotZMod2, liftEq3, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem dotZMod2_add {n : ℕ} (c₁ c₂ x : Fin n → ZMod 2) :
    dotZMod2 (fun u => c₁ u + c₂ u) x = dotZMod2 c₁ x + dotZMod2 c₂ x := by
  simp only [dotZMod2, add_mul, sum_add_distrib]

/-- Single-pass reduction of an affine equation `(c, r)` against a pivot-sorted echelon basis. -/
private def reduceEq {n : ℕ} (E : List (EchelonRow n)) (c : Fin n → ZMod 2) (r : ZMod 2) :
    (Fin n → ZMod 2) × ZMod 2 :=
  E.foldl (fun (acc : (Fin n → ZMod 2) × ZMod 2) row =>
    if acc.1 row.piv = 1 then
      (fun u => acc.1 u + row.coeff u, acc.2 + row.rhs)
    else
      acc) (c, r)

/-- Find the smallest coordinate `u : Fin n` with `c u ≠ 0`. -/
private def firstNonzero {n : ℕ} (c : Fin n → ZMod 2) : Option (Fin n) :=
  (List.finRange n).find? fun u => decide (c u ≠ 0)

/-- Insert a new echelon row into a strictly pivot-sorted list. -/
private def insertSortedRow {n : ℕ} (row : EchelonRow n) :
    List (EchelonRow n) → List (EchelonRow n)
  | [] => [row]
  | h :: t => if row.piv < h.piv then row :: h :: t else h :: insertSortedRow row t

/-- Recursive worker for `insertEqs`, reducing and inserting equations sequentially into `cur`
while tracking whether at least one new pivot was added (`grew`). -/
private def insertEqsGo {n : ℕ} (cur : List (EchelonRow n)) (grew : Bool) :
    List ((Fin n → ZMod 2) × ZMod 2) → InsertOutcome n
  | [] => if grew then .extended cur else .redundant
  | (c, r) :: rest =>
      let (c', r') := reduceEq cur c r
      match firstNonzero c' with
      | none =>
          if r' = 0 then insertEqsGo cur grew rest else .inconsistent
      | some p =>
          insertEqsGo (insertSortedRow ⟨p, c', r'⟩ cur) true rest

/-- Insert a list of equations into a pivot-sorted echelon basis, tracking whether the system
becomes inconsistent, stays at unchanged rank (redundant), or strictly gains rank. -/
private def insertEqs {n : ℕ} (E : List (EchelonRow n))
    (eqs : List ((Fin n → ZMod 2) × ZMod 2)) : InsertOutcome n :=
  insertEqsGo E false eqs

/-- Predicate that an input `x : Fin n → ZMod 2` satisfies every equation in `E`. -/
private def SatisfiesBasis {n : ℕ} (E : List (EchelonRow n)) (x : Fin n → ZMod 2) : Prop :=
  ∀ row ∈ E, dotZMod2 row.coeff x = row.rhs

/-- Invariant of a strictly pivot-sorted row-echelon basis over `ZMod 2`. -/
private def ValidBasis {n : ℕ} (E : List (EchelonRow n)) : Prop :=
  (E.map EchelonRow.piv).Pairwise (· < ·) ∧
    ∀ row ∈ E, row.coeff row.piv = 1 ∧ ∀ j : Fin n, j < row.piv → row.coeff j = 0

private theorem zmod2_add_cancel_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem reduceEq_equiv {n : ℕ} {E : List (EchelonRow n)} {x : Fin n → ZMod 2}
    (hx : SatisfiesBasis E x) (c : Fin n → ZMod 2) (r : ZMod 2) :
    (dotZMod2 (reduceEq E c r).1 x = (reduceEq E c r).2) ↔ dotZMod2 c x = r := by
  unfold reduceEq
  induction E generalizing c r with
  | nil => simp
  | cons row rest ih =>
      simp only [List.foldl_cons]
      have hrow : dotZMod2 row.coeff x = row.rhs := hx row List.mem_cons_self
      have hrest : SatisfiesBasis rest x := fun e he => hx e (List.mem_cons_of_mem row he)
      split_ifs with h1
      · refine (ih hrest _ _).trans ?_
        rw [dotZMod2_add, hrow]
        exact ⟨fun h => add_right_cancel h, fun h => congrArg (· + row.rhs) h⟩
      · exact ih hrest c r

private theorem reduceEq_zero_at_pivots {n : ℕ} {E : List (EchelonRow n)} (hE : ValidBasis E)
    (c : Fin n → ZMod 2) (r : ZMod 2) :
    ∀ row ∈ E, (reduceEq E c r).1 row.piv = 0 := by
  unfold reduceEq
  induction E generalizing c r with
  | nil => intro row h; cases h
  | cons hd tl ih =>
      rcases hE with ⟨hpw, hrows⟩
      simp only [List.map_cons, List.pairwise_cons] at hpw
      have hhd_spec := hrows hd List.mem_cons_self
      have htl_valid : ValidBasis tl := ⟨hpw.2, fun e he => hrows e (List.mem_cons_of_mem hd he)⟩
      -- Helper: folding over `tl` preserves any coordinate `< all pivots in tl`.
      have hpres : ∀ (L : List (EchelonRow n)) (u : Fin n) (c₀ : Fin n → ZMod 2) (r₀ : ZMod 2),
          (∀ e ∈ L, u < e.piv ∧ ∀ j, j < e.piv → e.coeff j = 0) →
          (L.foldl (fun (acc : (Fin n → ZMod 2) × ZMod 2) row =>
            if acc.1 row.piv = 1 then (fun k => acc.1 k + row.coeff k, acc.2 + row.rhs)
            else acc) (c₀, r₀)).1 u = c₀ u := by
        intro L u
        induction L with
        | nil => intro c₀ r₀ _; rfl
        | cons e es ihes =>
            intro c₀ r₀ hL
            simp only [List.foldl_cons]
            have he := hL e List.mem_cons_self
            have hes := fun e' he' => hL e' (List.mem_cons_of_mem e he')
            split_ifs
            · rw [ihes _ _ hes, he.2 u he.1, add_zero]
            · exact ihes c₀ r₀ hes
      simp only [List.foldl_cons]
      intro row hmem
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · have hL : ∀ e ∈ tl, row.piv < e.piv ∧ ∀ j, j < e.piv → e.coeff j = 0 := fun e he =>
          ⟨hpw.1 e.piv (List.mem_map_of_mem he), (hrows e (List.mem_cons_of_mem row he)).2⟩
        split_ifs with h1
        · rw [hpres tl row.piv _ _ hL, h1, hhd_spec.1, zmod2_add_cancel_self]
        · rw [hpres tl row.piv c r hL]
          rcases zmod2_eq_zero_or_one (c row.piv) with h0 | h1'
          · exact h0
          · exact absurd h1' h1
      · split_ifs
        · exact ih htl_valid _ _ row hmem_tl
        · exact ih htl_valid c r row hmem_tl

private theorem firstNonzero_none_iff {n : ℕ} (c : Fin n → ZMod 2) :
    firstNonzero c = none → ∀ u : Fin n, c u = 0 := by
  intro h u
  unfold firstNonzero at h
  have h' := List.find?_eq_none.mp h u (List.mem_finRange u)
  simpa using h'

private theorem firstNonzero_some_spec {n : ℕ} {c : Fin n → ZMod 2} {p : Fin n}
    (h : firstNonzero c = some p) :
    c p = 1 ∧ ∀ j : Fin n, j < p → c j = 0 := by
  unfold firstNonzero at h
  have hp_ne : c p ≠ 0 := by
    have := List.find?_some h
    simpa using this
  have hp1 : c p = 1 := (zmod2_eq_zero_or_one (c p)).resolve_left hp_ne
  refine ⟨hp1, fun j hj => ?_⟩
  by_contra hj_ne
  -- Walk `List.finRange n` index characterization using `List.find?_eq_some_iff_getElem`.
  obtain ⟨_, idx, hidx, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  have hp_eq : idx = p.val := by
    have := congrArg Fin.val hget
    simpa [List.getElem_finRange] using this
  have hj_lt : j.val < idx := by rw [hp_eq]; exact hj
  have hjb := hbefore j.val hj_lt
  simp [List.getElem_finRange, hj_ne] at hjb

private theorem insertSortedRow_length {n : ℕ} (row : EchelonRow n) (E : List (EchelonRow n)) :
    (insertSortedRow row E).length = E.length + 1 := by
  induction E with
  | nil => rfl
  | cons h t ih =>
      simp only [insertSortedRow]
      split_ifs <;> simp [ih]

private theorem mem_insertSortedRow {n : ℕ} (row e : EchelonRow n) (E : List (EchelonRow n)) :
    e ∈ insertSortedRow row E ↔ e = row ∨ e ∈ E := by
  induction E with
  | nil => simp [insertSortedRow]
  | cons h t ih =>
      simp only [insertSortedRow]
      split_ifs
      · simp
      · simp only [List.mem_cons, ih]; tauto

private theorem insertSortedRow_valid {n : ℕ} {E : List (EchelonRow n)} {row : EchelonRow n}
    (hE : ValidBasis E)
    (hrow : row.coeff row.piv = 1 ∧ ∀ j : Fin n, j < row.piv → row.coeff j = 0)
    (hne : ∀ e ∈ E, row.piv ≠ e.piv) :
    ValidBasis (insertSortedRow row E) := by
  refine ⟨?_, fun e he => ?_⟩
  · have hpw := hE.1
    induction E with
    | nil => simp [insertSortedRow]
    | cons h t ih =>
        simp only [insertSortedRow, List.map_cons, List.pairwise_cons] at hpw ⊢
        split_ifs with hlt
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun p hp => ?_, hpw.1, hpw.2⟩
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact hlt
          · exact hlt.trans (hpw.1 p hpt)
        · simp only [List.map_cons, List.pairwise_cons]
          have hgt : h.piv < row.piv :=
            lt_of_le_of_ne (not_lt.mp hlt) (hne h List.mem_cons_self).symm
          refine ⟨fun p hp => ?_, ih ⟨hpw.2, fun e he => hE.2 e (List.mem_cons_of_mem h he)⟩
            (fun e he => hne e (List.mem_cons_of_mem h he)) hpw.2⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          rcases (mem_insertSortedRow row e t).mp he with rfl | het
          · exact hgt
          · exact hpw.1 e.piv (List.mem_map_of_mem het)
  · rcases (mem_insertSortedRow row e E).mp he with rfl | heE
    · exact hrow
    · exact hE.2 e heE

private theorem validBasis_length_le {n : ℕ} {E : List (EchelonRow n)} (hE : ValidBasis E) :
    E.length ≤ n := by
  have hnd : (E.map EchelonRow.piv).Nodup := hE.1.imp (fun h => ne_of_lt h)
  have hcard : (E.map EchelonRow.piv).toFinset.card ≤ Fintype.card (Fin n) := card_le_univ _
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Fintype.card_fin] at hcard
  exact hcard

private theorem insertEqs_sound {n : ℕ} (E : List (EchelonRow n)) (hE : ValidBasis E)
    (eqs : List ((Fin n → ZMod 2) × ZMod 2)) :
    match insertEqs E eqs with
    | .inconsistent =>
        ∀ x : Fin n → ZMod 2, SatisfiesBasis E x → ¬ (∀ e ∈ eqs, dotZMod2 e.1 x = e.2)
    | .redundant =>
        ∀ x : Fin n → ZMod 2, SatisfiesBasis E x → ∀ e ∈ eqs, dotZMod2 e.1 x = e.2
    | .extended E' =>
        ValidBasis E' ∧ E.length + 1 ≤ E'.length ∧
          ∀ x : Fin n → ZMod 2, SatisfiesBasis E x → (∀ e ∈ eqs, dotZMod2 e.1 x = e.2) →
            SatisfiesBasis E' x := by
  suffices hgo : ∀ (cur : List (EchelonRow n)) (grew : Bool)
      (rest : List ((Fin n → ZMod 2) × ZMod 2)),
      ValidBasis cur →
      (grew = true → E.length + 1 ≤ cur.length) →
      (grew = false → cur.length = E.length) →
      match insertEqsGo cur grew rest with
      | .inconsistent =>
          ∀ x : Fin n → ZMod 2, SatisfiesBasis cur x → ¬ (∀ e ∈ rest, dotZMod2 e.1 x = e.2)
      | .redundant =>
          ∀ x : Fin n → ZMod 2, SatisfiesBasis cur x → ∀ e ∈ rest, dotZMod2 e.1 x = e.2
      | .extended E' =>
          ValidBasis E' ∧ E.length + 1 ≤ E'.length ∧
            ∀ x : Fin n → ZMod 2, SatisfiesBasis cur x → (∀ e ∈ rest, dotZMod2 e.1 x = e.2) →
              SatisfiesBasis E' x by
    exact hgo E false eqs hE (fun h => by cases h) (fun _ => rfl)
  intro cur grew rest
  induction rest generalizing cur grew with
  | nil =>
      intro hcur hgt hgf
      cases grew with
      | false =>
          simp only [insertEqsGo, Bool.false_eq_true, ↓reduceIte]
          intro _ _ _ he; cases he
      | true =>
          simp only [insertEqsGo, ↓reduceIte]
          exact ⟨hcur, hgt rfl, fun _ hx _ => hx⟩
  | cons hd tl ih =>
      intro hcur hgt hgf
      rcases hd with ⟨c, r⟩
      simp only [insertEqsGo]
      set cr := reduceEq cur c r
      cases hfn : firstNonzero cr.1 with
      | none =>
          have hcz : ∀ u : Fin n, cr.1 u = 0 := firstNonzero_none_iff cr.1 hfn
          have hdot0 (x : Fin n → ZMod 2) : dotZMod2 cr.1 x = 0 := by
            simp [dotZMod2, hcz]
          split_ifs with hr0
          · have hsub := ih cur grew hcur hgt hgf
            cases ho : insertEqsGo cur grew tl with
            | inconsistent =>
                rw [ho] at hsub
                intro x hx hall
                exact hsub x hx fun e he => hall e (List.mem_cons_of_mem _ he)
            | redundant =>
                rw [ho] at hsub
                intro x hx e he
                rcases List.mem_cons.mp he with rfl | het
                · exact (reduceEq_equiv hx c r).mp (by rw [hdot0, hr0])
                · exact hsub x hx e het
            | extended E' =>
                rw [ho] at hsub
                exact ⟨hsub.1, hsub.2.1, fun x hx hall =>
                  hsub.2.2 x hx fun e he => hall e (List.mem_cons_of_mem _ he)⟩
          · intro x hx hall
            have heq := (reduceEq_equiv hx c r).mpr (hall (c, r) List.mem_cons_self)
            rw [hdot0] at heq
            exact hr0 heq.symm
      | some p =>
          have hp_spec := firstNonzero_some_spec hfn
          have hp_ne : ∀ e ∈ cur, p ≠ e.piv := fun e he heq => by
            have hz := reduceEq_zero_at_pivots hcur c r e he
            rw [← heq] at hz
            have h1 := hp_spec.1
            rw [h1] at hz
            exact one_ne_zero hz
          set cur' := insertSortedRow ⟨p, cr.1, cr.2⟩ cur
          have hcur'_valid : ValidBasis cur' := insertSortedRow_valid hcur hp_spec hp_ne
          have hcur'_len : E.length + 1 ≤ cur'.length := by
            rw [insertSortedRow_length]
            cases grew with
            | false => have := hgf rfl; omega
            | true => have := hgt rfl; omega
          have hsub := ih cur' true hcur'_valid (fun _ => hcur'_len) (fun h => by cases h)
          have hsat_step (x : Fin n → ZMod 2) (hx : SatisfiesBasis cur x) (hhd : dotZMod2 c x = r) :
              SatisfiesBasis cur' x := by
            intro row hrow
            rcases (mem_insertSortedRow _ row cur).mp hrow with rfl | hrc
            · exact (reduceEq_equiv hx c r).mpr hhd
            · exact hx row hrc
          dsimp only
          cases ho : insertEqsGo cur' true tl with
          | inconsistent =>
              rw [ho] at hsub
              dsimp only at hsub ⊢
              intro x hx hall
              exact hsub x (hsat_step x hx (hall (c, r) List.mem_cons_self))
                fun e he => hall e (List.mem_cons_of_mem _ he)
          | redundant =>
              rw [ho] at hsub
              dsimp only at hsub ⊢
              intro x hx e he
              -- Note `grew = true` can never return `.redundant`, handled seamlessly by `go`.
              exfalso
              clear hsub
              suffices ∀ (L : List (EchelonRow n)) (es : List ((Fin n → ZMod 2) × ZMod 2)),
                  insertEqsGo L true es ≠ .redundant from this cur' tl ho
              intro L es
              induction es generalizing L with
              | nil => simp [insertEqsGo]
              | cons e' es' ihes =>
                  rcases e' with ⟨c₁, r₁⟩
                  simp only [insertEqsGo]
                  cases firstNonzero (reduceEq L c₁ r₁).1 with
                  | none =>
                      split_ifs
                      · exact ihes L
                      · simp
                  | some p₁ => exact ihes _
          | extended E' =>
              rw [ho] at hsub
              dsimp only at hsub ⊢
              exact ⟨hsub.1, hsub.2.1, fun x hx hall =>
                hsub.2.2 x (hsat_step x hx (hall (c, r) List.mem_cons_self))
                  fun e he => hall e (List.mem_cons_of_mem _ he)⟩

/-! ### Executable Tier-I `Avoid` solver and soundness proof -/

/-- Auxiliary loop for `solveTier1Avoid`, scanning outputs `i = 0, 1, ..., m - 1`. -/
private def solveTier1AvoidAux {n m : ℕ} (C : NC03Circuit n m) :
    (i : ℕ) → List (EchelonRow n) → (Fin m → ZMod 2) → Fin m → ZMod 2
  | i, E, y =>
      if hi : i < m then
        let g := C.gates ⟨i, hi⟩
        match fiberSpec3 g.tt with
        | none => y
        | some (.impossible r) => Function.update y ⟨i, hi⟩ r
        | some (.affine r eqs3) =>
            let lifted := eqs3.map (liftEq3 g.wires)
            match insertEqs E lifted with
            | .inconsistent => Function.update y ⟨i, hi⟩ r
            | .redundant => Function.update y ⟨i, hi⟩ (r + 1)
            | .extended E' =>
                solveTier1AvoidAux C (i + 1) E' (Function.update y ⟨i, hi⟩ r)
      else
        y
termination_by i _ _ => m - i

/-- **Executable deterministic greedy affine-fiber rank-climbing `Avoid` solver** (original).
Given any `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m`, returns an output vector `y : Fin m → ZMod 2`.
Whenever `n + 1 ≤ m` and every gate of `C` is in Tier I (including arbitrary mixes of non-unate
`canon = 6`, `EQ_3 / NAE_3` `canon = 24`, and repeated wires), `y` is proved outside
`Set.range (evalNC03Circuit C)`. -/
def solveTier1Avoid {n m : ℕ} (C : NC03Circuit n m) : Fin m → ZMod 2 :=
  solveTier1AvoidAux C 0 [] (fun _ => 0)

/-- **Unconditional functional soundness of `solveTier1Avoid` at minimal stretch `m = n + 1`**
(original result; optional machine-model runtime lowering is tracked in #1231).
For every `n, m : ℕ` with `n + 1 ≤ m` and every `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m` whose gates
all belong to Tier I (`88` functions, `8` NPN classes, including non-unate `canon = 6` and
`EQ_3 / NAE_3` `canon = 24` and repeated input wires),
`solveTier1Avoid C ∉ Set.range (evalNC03Circuit C)`. -/
theorem solveTier1Avoid_not_mem_range {n m : ℕ} (C : NC03Circuit n m)
    (hm : n + 1 ≤ m) (hT1 : ∀ i : Fin m, tierOfJunta3 (C.gates i).tt = .tierI) :
    solveTier1Avoid C ∉ Set.range (evalNC03Circuit C) := by
  suffices haux : ∀ (rem i : ℕ) (E : List (EchelonRow n)) (y : Fin m → ZMod 2),
      m - i = rem →
      i ≤ m →
      ValidBasis E →
      i ≤ E.length →
      (∀ x : Fin n → ZMod 2,
        (∀ j : Fin m, j.val < i → evalNC03Circuit C x j = y j) → SatisfiesBasis E x) →
      solveTier1AvoidAux C i E y ∉ Set.range (evalNC03Circuit C) by
    exact haux m 0 [] (fun _ => 0) (by omega) (by omega)
      ⟨by simp, fun _ h => by cases h⟩ (by simp) (fun _ _ _ h => by cases h)
  intro rem
  induction rem with
  | zero =>
      intro i E y hrem him hvalid hlen _
      have hi_eq : i = m := by omega
      have hle_n : E.length ≤ n := validBasis_length_le hvalid
      omega
  | succ rem ih =>
      intro i E y hrem him hvalid hlen hpref
      have hi : i < m := by omega
      rw [solveTier1AvoidAux]
      simp only [hi, ↓reduceDIte]
      set g := C.gates ⟨i, hi⟩
      have hisSome := fiberSpec3_isSome_of_tierI (hT1 ⟨i, hi⟩)
      cases hs : fiberSpec3 g.tt with
      | none => rw [hs] at hisSome; cases hisSome
      | some spec =>
          cases spec with
          | impossible r =>
              rintro ⟨x, hx⟩
              have hxi := congrFun hx ⟨i, hi⟩
              simp only [Function.update_self] at hxi
              exact fiberSpec3_impossible_sound hs (fun j => x (g.wires j)) hxi
          | affine r eqs3 =>
              dsimp only
              have hins := insertEqs_sound E hvalid (eqs3.map (liftEq3 g.wires))
              cases ho : insertEqs E (eqs3.map (liftEq3 g.wires)) with
              | inconsistent =>
                  rw [ho] at hins
                  dsimp only at hins ⊢
                  rintro ⟨x, hx⟩
                  have hsatE : SatisfiesBasis E x := hpref x fun j hj => by
                    have hxj := congrFun hx j
                    have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; simp at hj
                    simpa [Function.update_of_ne hne] using hxj
                  have hxi : evalJunta3Vec g.tt (fun j => x (g.wires j)) = r := by
                    have := congrFun hx ⟨i, hi⟩
                    simpa [evalNC03Circuit, g] using this
                  have heqs := (fiberSpec3_affine_sound hs _).mp hxi
                  refine hins x hsatE fun e he => ?_
                  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
                  rw [dotZMod2_liftEq3]
                  exact heqs e₀ he₀
              | redundant =>
                  rw [ho] at hins
                  dsimp only at hins ⊢
                  rintro ⟨x, hx⟩
                  have hsatE : SatisfiesBasis E x := hpref x fun j hj => by
                    have hxj := congrFun hx j
                    have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; simp at hj
                    simpa [Function.update_of_ne hne] using hxj
                  have hall := hins x hsatE
                  have heqs : ∀ e₀ ∈ eqs3,
                      (∑ j : Fin 3, maskToVec3 e₀.1 j * x (g.wires j)) = e₀.2 := fun e₀ he₀ => by
                    rw [← dotZMod2_liftEq3 g.wires e₀ x]
                    exact hall (liftEq3 g.wires e₀) (List.mem_map_of_mem he₀)
                  have hval_r : evalJunta3Vec g.tt (fun j => x (g.wires j)) = r :=
                    (fiberSpec3_affine_sound hs _).mpr heqs
                  have hval_r1 : evalJunta3Vec g.tt (fun j => x (g.wires j)) = r + 1 := by
                    have := congrFun hx ⟨i, hi⟩
                    simpa [evalNC03Circuit, g] using this
                  rw [hval_r] at hval_r1
                  have : (0 : ZMod 2) = 1 := by
                    have := congrArg (fun z => r + z) hval_r1
                    rw [zmod2_add_cancel_self, ← add_assoc, zmod2_add_cancel_self,
                      zero_add] at this
                    exact this
                  exact zero_ne_one this
              | extended E' =>
                  rw [ho] at hins
                  dsimp only at hins ⊢
                  refine ih (i + 1) E' (Function.update y ⟨i, hi⟩ r) (by omega) (by omega)
                    hins.1 (by omega) fun x hxj => ?_
                  have hsatE : SatisfiesBasis E x := hpref x fun j hj => by
                    have := hxj j (by omega)
                    have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; simp at hj
                    simpa [Function.update_of_ne hne] using this
                  have hxi : evalJunta3Vec g.tt (fun j => x (g.wires j)) = r := by
                    have := hxj ⟨i, hi⟩ (Nat.lt_succ_self i)
                    simpa [evalNC03Circuit, g] using this
                  have heqs := (fiberSpec3_affine_sound hs _).mp hxi
                  refine hins.2.2 x hsatE fun e he => ?_
                  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
                  rw [dotZMod2_liftEq3]
                  exact heqs e₀ he₀

/-- Canonical `Cslib.Circuits.Circuit` form of `solveTier1Avoid_not_mem_range`:
`solveTier1Avoid C` lies outside the range of `C.toCircuit.eval Cslib.Circuits.fullInterpretation`
(functional soundness only; machine-model runtime lowering is tracked in #1231). -/
theorem solveTier1Avoid_not_mem_range_toCircuit {n m : ℕ} (C : NC03Circuit n m)
    (hm : n + 1 ≤ m) (hT1 : ∀ i : Fin m, tierOfJunta3 (C.gates i).tt = .tierI) :
    solveTier1Avoid C ∉ Set.range (C.toCircuit.eval Cslib.Circuits.fullInterpretation) := by
  have heq : C.toCircuit.eval Cslib.Circuits.fullInterpretation = evalNC03Circuit C :=
    funext C.toCircuit_eval
  rw [heq]
  exact solveTier1Avoid_not_mem_range C hm hT1

end Cslib.KrawtchoukRigidity
