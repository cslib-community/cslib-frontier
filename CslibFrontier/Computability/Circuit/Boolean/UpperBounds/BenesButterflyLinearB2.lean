/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit `O(n log n)`-Size, `O(log n)`-Depth Universal Beneš and Zeta Butterfly `B₂` Circuits

Canonical multi-output circuit upper bounds over the full binary basis `B₂`
(`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`), formalizing
data-oblivious programmable permutation routing [Benes1964], [Waksman1968] and canonical
subset-zeta / Möbius / Yates butterfly bridges [Yates1937] in the standard circuit-complexity
setting [Jukna2012], [Savage1998], [Wegener1987]:

1. **Universal data-oblivious programmable Beneš permutation network (`benesNetwork`,
   `benesRoute`, `universalBenesCircuit`):** For every `k : ℕ` (`N = 2 ^ k`) and
   `π : Equiv.Perm (Fin (2 ^ k))`, constructs an explicit computable routing `benesRoute k π` for
   the recursive `(2k - 1)`-layer Beneš 2×2-switch network via orbit-minimum 2-coloring of the
   bipartite routing involutions [Benes1964], [Waksman1968], compiles each 2×2 switch into a
   4-gate, depth-3 `B₂` XOR-mux gadget, and builds the
   **universal data-oblivious programmable permutation circuit** `universalBenesCircuit k` (`2 ^ k`
   data + `benesSwitchCount k` control inputs, exact size
   `4 * benesSwitchCount k ≤ 4 * k * 2 ^ k`, depth `≤ 3 * (2 * k - 1)`).
2. **Canonical subset-zeta / Möbius / Yates bridge for the `B₂` XOR butterfly
   (`SparsePolyShiftFFT.hypercubeEvalB2`):** Connects the deduplicated `k * 2 ^ (k - 1)`-gate,
   exact-depth-`k` pure-XOR butterfly `SparsePolyShiftFFT.hypercubeEvalB2` directly to canonical
   `Cslib.BitString.subsetZeta`, `Cslib.BitString.subsetMobius`, and
   `Cslib.Algorithms.Lean.Yates.zeta` [Yates1937] via `Yates.maskSet` and `Yates.maskIndex`, and
   proves the matching fan-in-2 depth lower bound `(hypercubeEvalB2 k).depth = k`.

## Main definitions

* `Cslib.Circuits.Boolean.UpperBounds.benesSwitchCount`,
  `Cslib.Circuits.Boolean.UpperBounds.benesNetwork`,
  `Cslib.Circuits.Boolean.UpperBounds.benesRoute`: switch count, recursive `(2k - 1)`-layer Beneš
  network semantics, and computable bipartite 2-coloring router.
* `Cslib.Circuits.Boolean.UpperBounds.universalBenesCircuit`: universal programmable Beneš `B₂`
  circuit.

## Main results

* `Cslib.Circuits.Boolean.UpperBounds.benesSwitchCount_succ`,
  `Cslib.Circuits.Boolean.UpperBounds.benesSwitchCount_le`,
  `Cslib.Circuits.Boolean.UpperBounds.benesNetwork_benesRoute`: exact switch count, `k * 2 ^ k`
  bound, and rearrangeability of `benesNetwork`.
* `Cslib.Circuits.Boolean.UpperBounds.eval_universalBenesCircuit`,
  `Cslib.Circuits.Boolean.UpperBounds.eval_universalBenesCircuit_benesRoute`,
  `Cslib.Circuits.Boolean.UpperBounds.size_universalBenesCircuit`,
  `Cslib.Circuits.Boolean.UpperBounds.size_universalBenesCircuit_le`,
  `Cslib.Circuits.Boolean.UpperBounds.depth_universalBenesCircuit_le`: semantics, universal
  permutation routing, exact size, `4 * k * 2 ^ k` bound, and `3 * (2 * k - 1)` depth bound of
  `universalBenesCircuit`.
* `Cslib.Circuits.Boolean.UpperBounds.eval_hypercubeEvalB2_eq_subsetZeta`,
  `Cslib.Circuits.Boolean.UpperBounds.eval_hypercubeEvalB2_eq_subsetMobius`,
  `Cslib.Circuits.Boolean.UpperBounds.eval_hypercubeEvalB2_eq_yates_zeta`,
  `Cslib.Circuits.Boolean.UpperBounds.depth_hypercubeEvalB2`: canonical bridges identifying
  `SparsePolyShiftFFT.hypercubeEvalB2` with the `ZMod 2` subset zeta, subset Möbius, and Yates
  transforms in exact size `k * 2 ^ (k - 1)` and exact depth `k`.

## References

* [V. E. Beneš, *Optimal Rearrangeable Multistage Connecting Networks*][Benes1964]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998]
* [A. Waksman, *A Permutation Network*][Waksman1968]
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
* [F. Yates, *The Design and Analysis of Factorial Experiments*][Yates1937]
-/

public section

namespace Cslib.Circuits.Boolean.UpperBounds

open Cslib.Circuits
open Cslib.Circuits.Boolean.SparsePolyShiftFFT (hypercubePolyEval hypercubeEvalB2
  eval_hypercubeEvalB2 depth_hypercubeEvalB2_le)

/-! ### Part 1: Internal 4-gate, depth-3 `B₂` 2×2 switch gadget -/

/-- Binary XOR operation in the full binary basis `B₂`. -/
private def xorOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => xor (v 0) (v 1)

/-- Binary AND operation in the full binary basis `B₂`. -/
private def andOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 && v 1

/-- Programmable 2×2 switch in `B₂` using 4 gates and depth 3:
given `(a, b, s)`, computes `d = a ⊕ b`, `t = s ∧ d`, and outputs `(a ⊕ t, b ⊕ t)`. -/
private def switch2B2 : Circuit (fullSignature 2 Bool) 3 2 :=
  let p0 : Program (fullSignature 2 Bool) 3 0 := .empty
  let p1 := p0.gate ⟨xorOpB2, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨andOpB2, ![.input 2, .gate 0]⟩
  let p3 := p2.gate ⟨xorOpB2, ![.input 0, .gate 1]⟩
  let p4 := p3.gate ⟨xorOpB2, ![.input 1, .gate 1]⟩
  ⟨p4, ![.gate 2, .gate 3]⟩

private theorem size_switch2B2 : switch2B2.size = 4 := rfl

private theorem depth_switch2B2 : switch2B2.depth = 3 := by decide

private theorem eval_switch2B2_zero (x : Fin 3 → Bool) :
    switch2B2.eval fullInterpretation x 0 = if x 2 then x 1 else x 0 := by
  change xor (x 0) (x 2 && xor (x 0) (x 1)) = if x 2 then x 1 else x 0
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

private theorem eval_switch2B2_one (x : Fin 3 → Bool) :
    switch2B2.eval fullInterpretation x 1 = if x 2 then x 0 else x 1 := by
  change xor (x 1) (x 2 && xor (x 0) (x 1)) = if x 2 then x 0 else x 1
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-! ### Part 2: Bipartite 2-coloring and recursive `(2k - 1)`-layer Beneš network -/

private def castHalf (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k + 2 ^ k) :=
  finCongr (by rw [Nat.pow_succ, Nat.mul_two])

private def sumLayerPerm {m : ℕ} (s : Fin m → Bool) : Equiv.Perm (Fin m ⊕ Fin m) where
  toFun
    | .inl j => if s j then .inr j else .inl j
    | .inr j => if s j then .inl j else .inr j
  invFun
    | .inl j => if s j then .inr j else .inl j
    | .inr j => if s j then .inl j else .inr j
  left_inv
    | .inl j | .inr j => by cases hs : s j <;> simp only [hs, ↓reduceIte, Bool.false_eq_true]
  right_inv
    | .inl j | .inr j => by cases hs : s j <;> simp only [hs, ↓reduceIte, Bool.false_eq_true]

private def layerPerm (m : ℕ) (s : Fin m → Bool) : Equiv.Perm (Fin (m + m)) :=
  finSumFinEquiv.symm.trans ((sumLayerPerm s).trans finSumFinEquiv)

private def orbitSet {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun k : Fin n => g^[k.val] x

private def orbitMin {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (orbitSet g x).min' ⟨x, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

private def involutionTwoColor {n : ℕ} (hn : 0 < n)
    (f₁ f₂ : Equiv.Perm (Fin n)) (x : Fin n) : Bool :=
  let g := f₁.trans f₂
  decide (orbitMin hn g x < orbitMin hn g (f₁ x))

private theorem exists_pos_period_le {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ g^[p] x = x := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (n + 1) => g^[r.val] x) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · refine ⟨j.val - i.val, by omega, by omega, (g.injective.iterate i.val) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
    exact heq.symm
  · refine ⟨i.val - j.val, by omega, by omega, (g.injective.iterate j.val) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
    exact heq

private theorem iterate_mem_orbitSet {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    g^[k] x ∈ orbitSet g x := by
  obtain ⟨p, hp0, hpn, hpx⟩ := exists_pos_period_le g x
  have hmod : ∀ q : ℕ, g^[p * q + k % p] x = g^[k % p] x := by
    intro q
    induction q with
    | zero => simp only [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      rw [show p * (q + 1) + k % p = p * q + k % p + p by ring,
        Function.iterate_add_apply, hpx, ih]
  refine Finset.mem_image.mpr
    ⟨⟨k % p, lt_of_lt_of_le (Nat.mod_lt k hp0) hpn⟩, Finset.mem_univ _, ?_⟩
  rw [← hmod (k / p), Nat.div_add_mod]

private theorem orbitMin_apply {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitMin hn g (g x) = orbitMin hn g x := by
  unfold orbitMin
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← Function.iterate_succ_apply]
    exact iterate_mem_orbitSet g x (k.val + 1)
  · intro hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    cases hk : k.val with
    | zero =>
      obtain ⟨p, hp0, _, hpx⟩ := exists_pos_period_le g x
      have hx : g^[p - 1] (g x) = x := by
        rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hpx]
      have hm := iterate_mem_orbitSet g (g x) (p - 1)
      rw [hx] at hm
      simpa only [Function.iterate_zero_apply] using hm
    | succ k' =>
      rw [Function.iterate_succ_apply]
      exact iterate_mem_orbitSet g (g x) k'

private theorem iterate_trans_ne_left {n : ℕ} (f₁ f₂ : Equiv.Perm (Fin n))
    (hf₁ : ∀ x, f₁ (f₁ x) = x) (hf₂ : ∀ x, f₂ (f₂ x) = x)
    (hf₁_ne : ∀ x, f₁ x ≠ x) (hf₂_ne : ∀ x, f₂ x ≠ x) :
    ∀ (k : ℕ) (x : Fin n), (f₁.trans f₂)^[k] x ≠ f₁ x := by
  have hf₁s : ∀ y, f₁.symm y = f₁ y := fun y => f₁.injective (by rw [f₁.apply_symm_apply, hf₁])
  have hf₂s : ∀ y, f₂.symm y = f₂ y := fun y => f₂.injective (by rw [f₂.apply_symm_apply, hf₂])
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x h
    match k with
    | 0 => exact hf₁_ne x h.symm
    | 1 => exact hf₂_ne (f₁ x) h
    | k + 2 =>
      let g := f₁.trans f₂
      have h1 : g (g^[k] (g x)) = f₁ x := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
        exact h
      exact ih k (by omega) (g x) <| by
        calc g^[k] (g x) = g.symm (g (g^[k] (g x))) := (g.symm_apply_apply _).symm
          _ = g.symm (f₁ x) := congrArg g.symm h1
          _ = f₁ (g x) := by
            change f₁.symm (f₂.symm (f₁ x)) = f₁ (f₂ (f₁ x))
            rw [hf₁s, hf₂s]

private theorem orbitMin_ne_apply_left {n : ℕ} (hn : 0 < n) (f₁ f₂ : Equiv.Perm (Fin n))
    (hf₁ : ∀ x, f₁ (f₁ x) = x) (hf₂ : ∀ x, f₂ (f₂ x) = x)
    (hf₁_ne : ∀ x, f₁ x ≠ x) (hf₂_ne : ∀ x, f₂ x ≠ x) (x : Fin n) :
    orbitMin hn (f₁.trans f₂) x ≠ orbitMin hn (f₁.trans f₂) (f₁ x) := by
  let g := f₁.trans f₂
  have hf₁s : ∀ y, f₁.symm y = f₁ y := fun y => f₁.injective (by rw [f₁.apply_symm_apply, hf₁])
  have hf₂s : ∀ y, f₂.symm y = f₂ y := fun y => f₂.injective (by rw [f₂.apply_symm_apply, hf₂])
  have hconj : ∀ (b : ℕ) (y : Fin n), g^[b] (f₁ y) = f₁ ((g.symm)^[b] y) := fun b => by
    induction b with
    | zero => exact fun _ => rfl
    | succ b ih =>
      intro y
      have hgs : g (f₁ y) = f₁ (g.symm y) := by
        change f₂ (f₁ (f₁ y)) = f₁ (f₁.symm (f₂.symm y))
        rw [hf₁, hf₁s, hf₂s, hf₁]
      rw [Function.iterate_succ_apply, hgs, ih (g.symm y), ← Function.iterate_succ_apply]
  have hinv : ∀ (r : ℕ) (z : Fin n), g^[r] ((g.symm)^[r] z) = z := fun r => by
    induction r with
    | zero => exact fun _ => rfl
    | succ r ihr =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihr, g.apply_symm_apply]
  intro hmin
  have hmem1 : orbitMin hn g x ∈ orbitSet g x := Finset.min'_mem _ _
  have hmem2 : orbitMin hn g x ∈ orbitSet g (f₁ x) := hmin ▸ Finset.min'_mem _ _
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem2
  exact iterate_trans_ne_left f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne (a.val + b.val) ((g.symm)^[b.val] x) <| by
    rw [Function.iterate_add_apply, hinv b.val x, ha.trans hb.symm, hconj b.val x]

private theorem involutionTwoColor_spec {n : ℕ} (hn : 0 < n) (f₁ f₂ : Equiv.Perm (Fin n))
    (hf₁ : ∀ x, f₁ (f₁ x) = x) (hf₂ : ∀ x, f₂ (f₂ x) = x)
    (hf₁_ne : ∀ x, f₁ x ≠ x) (hf₂_ne : ∀ x, f₂ x ≠ x) :
    (∀ x, involutionTwoColor hn f₁ f₂ (f₁ x) = !involutionTwoColor hn f₁ f₂ x) ∧
    (∀ x, involutionTwoColor hn f₁ f₂ (f₂ x) = !involutionTwoColor hn f₁ f₂ x) := by
  let g := f₁.trans f₂
  have horb_ne := orbitMin_ne_apply_left hn f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne
  have hflip : ∀ u v : Fin n, u ≠ v → decide (v < u) = !decide (u < v) := fun u v hne => by
    rcases lt_or_gt_of_ne hne with h | h <;>
      simp only [h, decide_true, not_lt.mpr (le_of_lt h), decide_false, Bool.not_true,
        Bool.not_false]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change decide (orbitMin hn g (f₁ x) < orbitMin hn g (f₁ (f₁ x))) =
      !decide (orbitMin hn g x < orbitMin hn g (f₁ x))
    rw [hf₁ x]
    exact hflip _ _ (horb_ne x)
  · have hm1 : orbitMin hn g (f₂ x) = orbitMin hn g (f₁ x) := by
      have hfg : f₂ x = g (f₁ x) := by
        change f₂ x = f₂ (f₁ (f₁ x))
        rw [hf₁]
      rw [hfg, orbitMin_apply]
    have hm2 : orbitMin hn g (f₁ (f₂ x)) = orbitMin hn g x := by
      have hgx : g (f₁ (f₂ x)) = x := by
        change f₂ (f₁ (f₁ (f₂ x))) = x
        rw [hf₁, hf₂]
      rw [← orbitMin_apply hn g (f₁ (f₂ x)), hgx]
    change decide (orbitMin hn g (f₂ x) < orbitMin hn g (f₁ (f₂ x))) =
      !decide (orbitMin hn g x < orbitMin hn g (f₁ x))
    rw [hm1, hm2]
    exact hflip _ _ (horb_ne x)

/-- Total number of 2×2 switches in the order-`k` Beneš network: `0` for `k = 0`, `1` for `k = 1`,
and `(2k - 1) * 2 ^ (k - 1)` for `k ≥ 1`. -/
@[expose] def benesSwitchCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    2 ^ (k + 1) + (benesSwitchCount (k + 1) + benesSwitchCount (k + 1)) + 2 ^ (k + 1)

/-- Exact switch count formula for `k + 1`: `(2k + 1) * 2 ^ k`. -/
theorem benesSwitchCount_succ (k : ℕ) :
    benesSwitchCount (k + 1) = (2 * k + 1) * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [benesSwitchCount, ih, pow_succ]
    ring

/-- The order-`k` Beneš network uses at most `k * 2 ^ k` 2×2 switches. -/
theorem benesSwitchCount_le (k : ℕ) :
    benesSwitchCount k ≤ k * 2 ^ k := by
  cases k with
  | zero => simp only [benesSwitchCount, zero_mul, le_refl]
  | succ k =>
    rw [benesSwitchCount_succ, pow_succ]
    calc (2 * k + 1) * 2 ^ k ≤ (2 * k + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1) * (2 ^ k * 2) := by ring

private def extractLeft {m : ℕ} : (u : Fin m ⊕ Fin m) → u.isRight = false → Fin m
  | .inl k, _ => k

private def extractRight {m : ℕ} : (u : Fin m ⊕ Fin m) → u.isRight = true → Fin m
  | .inr k, _ => k

private theorem inl_extractLeft {m : ℕ} (u : Fin m ⊕ Fin m) (hu : u.isRight = false) :
    Sum.inl (extractLeft u hu) = u := by
  cases u with
  | inl _ => rfl
  | inr _ => cases hu

private theorem inr_extractRight {m : ℕ} (u : Fin m ⊕ Fin m) (hu : u.isRight = true) :
    Sum.inr (extractRight u hu) = u := by
  cases u with
  | inl _ => cases hu
  | inr _ => rfl

private def restrictLeftPerm {m : ℕ} (M : Equiv.Perm (Fin m ⊕ Fin m))
    (hM : ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight) : Equiv.Perm (Fin m) where
  toFun j := extractLeft (M (.inl j)) (hM (.inl j))
  invFun j := extractLeft (M.symm (.inl j)) (by
    have h := hM (M.symm (.inl j))
    rw [M.apply_symm_apply] at h
    exact h.symm)
  left_inv j :=
    Sum.inl.inj <| (inl_extractLeft _ _).trans
      ((congrArg M.symm (inl_extractLeft _ _)).trans (M.symm_apply_apply _))
  right_inv j :=
    Sum.inl.inj <| (inl_extractLeft _ _).trans
      ((congrArg M (inl_extractLeft _ _)).trans (M.apply_symm_apply _))

private def restrictRightPerm {m : ℕ} (M : Equiv.Perm (Fin m ⊕ Fin m))
    (hM : ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight) : Equiv.Perm (Fin m) where
  toFun j := extractRight (M (.inr j)) (hM (.inr j))
  invFun j := extractRight (M.symm (.inr j)) (by
    have h := hM (M.symm (.inr j))
    rw [M.apply_symm_apply] at h
    exact h.symm)
  left_inv j :=
    Sum.inr.inj <| (inr_extractRight _ _).trans
      ((congrArg M.symm (inr_extractRight _ _)).trans (M.symm_apply_apply _))
  right_inv j :=
    Sum.inr.inj <| (inr_extractRight _ _).trans
      ((congrArg M (inr_extractRight _ _)).trans (M.apply_symm_apply _))

/-- Recursive `(2k - 1)`-layer Beneš permutation network semantics: maps a vector of
`benesSwitchCount k` switch bits to the permutation `Equiv.Perm (Fin (2 ^ k))` it routes. -/
def benesNetwork : (k : ℕ) → (Fin (benesSwitchCount k) → Bool) → Equiv.Perm (Fin (2 ^ k))
  | 0, _ => Equiv.refl _
  | 1, cfg => (castHalf 0).trans ((layerPerm 1 cfg).trans (castHalf 0).symm)
  | k + 2, cfg =>
    let m := 2 ^ (k + 1)
    let c := benesSwitchCount (k + 1)
    let sIn : Fin m → Bool := fun j => cfg (Fin.castAdd m (Fin.castAdd (c + c) j))
    let cTop : Fin c → Bool := fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.castAdd c j)))
    let cBot : Fin c → Bool := fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.natAdd c j)))
    let sOut : Fin m → Bool := fun j => cfg (Fin.natAdd (m + (c + c)) j)
    let pTop := benesNetwork (k + 1) cTop
    let pBot := benesNetwork (k + 1) cBot
    let mid : Equiv.Perm (Fin (m + m)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr pTop pBot).trans finSumFinEquiv)
    (castHalf (k + 1)).trans
      (((layerPerm m sOut).trans (mid.trans (layerPerm m sIn))).trans (castHalf (k + 1)).symm)

private def benesStepColor {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) :
    Fin m ⊕ Fin m → Bool :=
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let f₁ : Equiv.Perm (Fin (m + m)) := e.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans e)
  let π' : Equiv.Perm (Fin (m + m)) := e.symm.trans (π.trans e)
  let f₂ : Equiv.Perm (Fin (m + m)) := π'.trans (f₁.trans π'.symm)
  fun u => involutionTwoColor (by omega) f₁ f₂ (e u)

private theorem benesStepColor_spec {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) :
    (∀ v : Fin m ⊕ Fin m,
      benesStepColor hm π (Equiv.sumComm (Fin m) (Fin m) v) = !benesStepColor hm π v) ∧
    (∀ v : Fin m ⊕ Fin m,
      benesStepColor hm π (π.symm (Equiv.sumComm (Fin m) (Fin m) (π v))) =
        !benesStepColor hm π v) := by
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let f₁ : Equiv.Perm (Fin (m + m)) := e.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans e)
  let π' : Equiv.Perm (Fin (m + m)) := e.symm.trans (π.trans e)
  let f₂ : Equiv.Perm (Fin (m + m)) := π'.trans (f₁.trans π'.symm)
  have hf₁ : ∀ x, f₁ (f₁ x) = x := fun x => by
    simp only [f₁, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_swap,
      Equiv.apply_symm_apply]
  have hf₁_ne : ∀ x, f₁ x ≠ x := fun x h => by
    have h' : Equiv.sumComm (Fin m) (Fin m) (e.symm x) = e.symm x :=
      e.injective (by simpa only [f₁, Equiv.trans_apply, Equiv.apply_symm_apply] using h)
    cases hu : e.symm x <;>
      simp only [hu, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, reduceCtorEq] at h'
  have hf₂ : ∀ x, f₂ (f₂ x) = x := fun x => by
    simp only [f₂, Equiv.trans_apply, Equiv.apply_symm_apply, hf₁, Equiv.symm_apply_apply]
  have hf₂_ne : ∀ x, f₂ x ≠ x := fun x h =>
    hf₁_ne (π' x) (π'.symm.injective
      (by simpa only [f₂, Equiv.trans_apply, Equiv.symm_apply_apply] using h))
  obtain ⟨hcol1, hcol2⟩ := involutionTwoColor_spec (by omega) f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne
  refine ⟨fun v => ?_, fun v => ?_⟩
  · simpa only [benesStepColor, f₁, Equiv.trans_apply, Equiv.symm_apply_apply] using hcol1 (e v)
  · have hstep : f₂ (e v) = e (π.symm (Equiv.sumComm (Fin m) (Fin m) (π v))) := by
      simp only [f₂, f₁, π', Equiv.trans_apply, Equiv.symm_apply_apply]
      change (e.symm.trans (π.trans e)).symm (e (Equiv.sumComm (Fin m) (Fin m) (π v))) = _
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    simpa only [benesStepColor, hstep] using hcol2 (e v)

private theorem benesStep_preserves_side {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) :
    let col := benesStepColor hm π
    let sOut : Fin m → Bool := fun j => col (.inl j)
    let sIn : Fin m → Bool := fun j => col (π.symm (.inl j))
    let M := (sumLayerPerm sOut).trans (π.trans (sumLayerPerm sIn))
    ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight := by
  intro col sOut sIn M u
  obtain ⟨hc_swap, hc_pi⟩ := benesStepColor_spec hm π
  have hOut : ∀ v : Fin m ⊕ Fin m, col (sumLayerPerm sOut v) = v.isRight := fun v => by
    cases v with
    | inl j =>
      change col (if col (.inl j) then .inr j else .inl j) = false
      cases h : col (.inl j)
      · simp only [Bool.false_eq_true, ↓reduceIte, h]
      · simp only [↓reduceIte]
        simpa only [col, Equiv.sumComm_apply, Sum.swap_inl, h, Bool.not_true] using
          hc_swap (.inl j)
    | inr j =>
      change col (if col (.inl j) then .inl j else .inr j) = true
      have hswap : col (.inr j) = !col (.inl j) := by
        simpa only [col, Equiv.sumComm_apply, Sum.swap_inl] using hc_swap (.inl j)
      cases h : col (.inl j)
      · simp only [Bool.false_eq_true, ↓reduceIte, hswap, h, Bool.not_false]
      · simp only [↓reduceIte, h]
  have hIn : ∀ w : Fin m ⊕ Fin m, (sumLayerPerm sIn w).isRight = col (π.symm w) := fun w => by
    cases w with
    | inl j =>
      change (if col (π.symm (.inl j)) then (Sum.inr j : Fin m ⊕ Fin m) else .inl j).isRight =
        col (π.symm (.inl j))
      cases col (π.symm (.inl j)) <;> rfl
    | inr j =>
      change (if col (π.symm (.inl j)) then (Sum.inl j : Fin m ⊕ Fin m) else .inr j).isRight =
        col (π.symm (.inr j))
      have hswap : col (π.symm (.inr j)) = !col (π.symm (.inl j)) := by
        simpa only [col, Equiv.apply_symm_apply, Equiv.sumComm_apply, Sum.swap_inl] using
          hc_pi (π.symm (.inl j))
      rw [hswap]
      cases col (π.symm (.inl j)) <;> rfl
  change (sumLayerPerm sIn (π (sumLayerPerm sOut u))).isRight = u.isRight
  rw [hIn, π.symm_apply_apply, hOut]

/-- Computable recursive Beneš switch-routing algorithm: produces `benesSwitchCount k` switch bits
routing an arbitrary permutation `π : Equiv.Perm (Fin (2 ^ k))` [Benes1964], [Waksman1968]. -/
def benesRoute : (k : ℕ) → Equiv.Perm (Fin (2 ^ k)) → Fin (benesSwitchCount k) → Bool
  | 0, _ => Fin.elim0
  | 1, π => fun _ => decide (π 0 ≠ 0)
  | k + 2, π =>
    let m := 2 ^ (k + 1)
    let hm : 0 < m := Nat.two_pow_pos (k + 1)
    let eSum : Fin m ⊕ Fin m ≃ Fin (2 ^ (k + 2)) :=
      finSumFinEquiv.trans (castHalf (k + 1)).symm
    let πSum : Equiv.Perm (Fin m ⊕ Fin m) := eSum.trans (π.trans eSum.symm)
    let col := benesStepColor hm πSum
    let sOut : Fin m → Bool := fun j => col (.inl j)
    let sIn : Fin m → Bool := fun j => col (πSum.symm (.inl j))
    let M : Equiv.Perm (Fin m ⊕ Fin m) :=
      (sumLayerPerm sOut).trans (πSum.trans (sumLayerPerm sIn))
    let hM := benesStep_preserves_side hm πSum
    let cTop := benesRoute (k + 1) (restrictLeftPerm M hM)
    let cBot := benesRoute (k + 1) (restrictRightPerm M hM)
    Fin.append (Fin.append sIn (Fin.append cTop cBot)) sOut

private theorem sumLayerPerm_self {m : ℕ} (s : Fin m → Bool) (u : Fin m ⊕ Fin m) :
    sumLayerPerm s (sumLayerPerm s u) = u :=
  (sumLayerPerm s).left_inv u

private theorem sumCongr_restrict {m : ℕ} (M : Equiv.Perm (Fin m ⊕ Fin m))
    (hM : ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight) :
    Equiv.sumCongr (restrictLeftPerm M hM) (restrictRightPerm M hM) = M := by
  ext u
  cases u with
  | inl j => exact inl_extractLeft (M (.inl j)) (hM (.inl j))
  | inr j => exact inr_extractRight (M (.inr j)) (hM (.inr j))

private theorem benesNetwork_benesRoute_one (π : Equiv.Perm (Fin (2 ^ 1))) :
    benesNetwork 1 (benesRoute 1 π) = π := by
  ext i
  have h0 : (π 0).val = 0 ∨ (π 0).val = 1 := by
    have := (π 0).isLt
    omega
  have h1 : (π 1).val = 0 ∨ (π 1).val = 1 := by
    have := (π 1).isLt
    omega
  have hne : (π 0).val ≠ (π 1).val := fun h => absurd (π.injective (Fin.ext h)) (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · have hpi0 : π 0 = 0 := Fin.ext h0
    have hroute : benesRoute 1 π = fun _ => false := by
      funext _
      simp only [benesRoute, hpi0, ne_eq, not_true_eq_false, decide_false]
    rw [hroute]
    fin_cases i
    · change (benesNetwork 1 (fun _ => false) 0).val = (π 0).val
      rw [h0]
      decide
    · change (benesNetwork 1 (fun _ => false) 1).val = (π 1).val
      rw [h1]
      decide
  · have hpi0 : π 0 = 1 := Fin.ext h0
    have hroute : benesRoute 1 π = fun _ => true := by
      funext _
      have h10 : (1 : Fin (2 ^ 1)) ≠ 0 := by decide
      simp only [benesRoute, hpi0, ne_eq, h10, not_false_eq_true, decide_true]
    rw [hroute]
    fin_cases i
    · change (benesNetwork 1 (fun _ => true) 0).val = (π 0).val
      rw [h0]
      decide
    · change (benesNetwork 1 (fun _ => true) 1).val = (π 1).val
      rw [h1]
      decide
  · exact absurd (h0.trans h1.symm) hne

/-- **Beneš–Waksman rearrangeability theorem:** for every `k : ℕ` and every permutation
`π : Equiv.Perm (Fin (2 ^ k))`, `benesRoute k π` routes `π` exactly through `benesNetwork k`
[Benes1964], [Waksman1968]. -/
theorem benesNetwork_benesRoute (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) :
    benesNetwork k (benesRoute k π) = π := by
  induction k with
  | zero =>
    ext i
    have h1 := (benesNetwork 0 (benesRoute 0 π) i).isLt
    have h2 := (π i).isLt
    omega
  | succ k ih =>
    cases k with
    | zero => exact benesNetwork_benesRoute_one π
    | succ k =>
      set m := 2 ^ (k + 1)
      set eSum : Fin m ⊕ Fin m ≃ Fin (2 ^ (k + 2)) :=
        finSumFinEquiv.trans (castHalf (k + 1)).symm
      set πSum : Equiv.Perm (Fin m ⊕ Fin m) := eSum.trans (π.trans eSum.symm)
      set col := benesStepColor (Nat.two_pow_pos (k + 1)) πSum
      set sOut : Fin m → Bool := fun j => col (.inl j)
      set sIn : Fin m → Bool := fun j => col (πSum.symm (.inl j))
      set M : Equiv.Perm (Fin m ⊕ Fin m) :=
        (sumLayerPerm sOut).trans (πSum.trans (sumLayerPerm sIn))
      set hM := benesStep_preserves_side (Nat.two_pow_pos (k + 1)) πSum
      set cTop := benesRoute (k + 1) (restrictLeftPerm M hM)
      set cBot := benesRoute (k + 1) (restrictRightPerm M hM)
      set cfg : Fin (benesSwitchCount (k + 2)) → Bool :=
        Fin.append (Fin.append sIn (Fin.append cTop cBot)) sOut
      have hIn : (fun j => cfg (Fin.castAdd m (Fin.castAdd (benesSwitchCount (k + 1) +
          benesSwitchCount (k + 1)) j))) = sIn := funext fun j =>
        (Fin.append_left _ sOut _).trans (Fin.append_left sIn _ j)
      have hTop : (fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.castAdd
          (benesSwitchCount (k + 1)) j)))) = cTop := funext fun j =>
        (Fin.append_left _ sOut _).trans ((Fin.append_right sIn _ _).trans
          (Fin.append_left cTop cBot j))
      have hBot : (fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.natAdd
          (benesSwitchCount (k + 1)) j)))) = cBot := funext fun j =>
        (Fin.append_left _ sOut _).trans ((Fin.append_right sIn _ _).trans
          (Fin.append_right cTop cBot j))
      have hOut : (fun j => cfg (Fin.natAdd (m + (benesSwitchCount (k + 1) +
          benesSwitchCount (k + 1))) j)) = sOut := funext fun j => Fin.append_right _ sOut j
      ext i
      change (benesNetwork (k + 2) cfg i).val = (π i).val
      dsimp only [benesNetwork]
      rw [hIn, hTop, hBot, hOut, ih, ih, sumCongr_restrict M hM]
      simp only [layerPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
      change (eSum (sumLayerPerm sIn (M (sumLayerPerm sOut (eSum.symm i))))).val = (π i).val
      dsimp only [M, πSum]
      simp only [Equiv.trans_apply, sumLayerPerm_self, Equiv.apply_symm_apply]

/-! ### Part 3: Compiling Beneš networks to `B₂` circuits -/

private def appendPairs {σ : Signature} {n : ℕ} :
    (r : ℕ) → (Fin r → Circuit σ n 2) → Circuit σ n (2 * r)
  | 0, _ => Circuit.wiring σ Fin.elim0
  | r + 1, cs =>
    (Circuit.wiring σ (finCongr (by omega))).comp
      ((appendPairs r (fun j => cs j.castSucc)).append (cs (Fin.last r)))

private def switchLayerB2 (m : ℕ) : Circuit (fullSignature 2 Bool) (m + m + m) (m + m) :=
  let sw (j : Fin m) : Circuit (fullSignature 2 Bool) (m + m + m) 2 :=
    switch2B2.comp (Circuit.wiring (fullSignature 2 Bool)
      ![Fin.castAdd m (Fin.castAdd m j),
        Fin.castAdd m (Fin.natAdd m j),
        Fin.natAdd (m + m) j])
  let reindex : Fin (m + m) → Fin (2 * m) :=
    Fin.addCases (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
  (Circuit.wiring (fullSignature 2 Bool) reindex).comp (appendPairs m sw)

/-- **Universal data-oblivious programmable Beneš `B₂` circuit:** takes `2 ^ k` data bits followed
by `benesSwitchCount k` control bits and outputs the `2 ^ k` permuted bits. -/
def universalBenesCircuit :
    (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k + benesSwitchCount k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd 0)
  | 1 =>
    let inWire : Fin (1 + 1 + 1) → Fin (2 ^ 1 + benesSwitchCount 1) :=
      Fin.addCases (fun i => Fin.castAdd (benesSwitchCount 1) ((castHalf 0).symm i))
        (fun j => Fin.natAdd (2 ^ 1) j)
    ((Circuit.wiring (fullSignature 2 Bool) (fun i => castHalf 0 i)).comp (switchLayerB2 1)).comp
      (Circuit.wiring (fullSignature 2 Bool) inWire)
  | k + 2 =>
    let m := 2 ^ (k + 1)
    let cSub := benesSwitchCount (k + 1)
    let totIn := 2 ^ (k + 2) + benesSwitchCount (k + 2)
    let stage1In : Fin (m + m + m) → Fin totIn :=
      Fin.addCases
        (fun i => Fin.castAdd (benesSwitchCount (k + 2)) ((castHalf (k + 1)).symm i))
        (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.castAdd m (Fin.castAdd (cSub + cSub) j)))
    let passRest : Fin (cSub + cSub + m) → Fin totIn :=
      Fin.addCases
        (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.castAdd m (Fin.natAdd m j)))
        (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.natAdd (m + (cSub + cSub)) j))
    let stage1 : Circuit (fullSignature 2 Bool) totIn ((m + m) + (cSub + cSub + m)) :=
      ((switchLayerB2 m).comp (Circuit.wiring (fullSignature 2 Bool) stage1In)).append
        (Circuit.wiring (fullSignature 2 Bool) passRest)
    let midIn := (m + m) + (cSub + cSub + m)
    let topIn : Fin (m + cSub) → Fin midIn :=
      Fin.addCases
        (fun j => Fin.castAdd (cSub + cSub + m) (Fin.castAdd m j))
        (fun j => Fin.natAdd (m + m) (Fin.castAdd m (Fin.castAdd cSub j)))
    let botIn : Fin (m + cSub) → Fin midIn :=
      Fin.addCases
        (fun j => Fin.castAdd (cSub + cSub + m) (Fin.natAdd m j))
        (fun j => Fin.natAdd (m + m) (Fin.castAdd m (Fin.natAdd cSub j)))
    let outCtrlIn : Fin m → Fin midIn :=
      fun j => Fin.natAdd (m + m) (Fin.natAdd (cSub + cSub) j)
    let stage2 : Circuit (fullSignature 2 Bool) midIn (m + m + m) :=
      (((universalBenesCircuit (k + 1)).comp (Circuit.wiring (fullSignature 2 Bool) topIn)).append
        ((universalBenesCircuit (k + 1)).comp (Circuit.wiring (fullSignature 2 Bool) botIn))).append
        (Circuit.wiring (fullSignature 2 Bool) outCtrlIn)
    let stage3 : Circuit (fullSignature 2 Bool) (m + m + m) (2 ^ (k + 2)) :=
      (Circuit.wiring (fullSignature 2 Bool) (fun i => castHalf (k + 1) i)).comp (switchLayerB2 m)
    stage3.comp (stage2.comp stage1)

private theorem size_appendPairs {σ : Signature} {n : ℕ} (r : ℕ) (cs : Fin r → Circuit σ n 2) :
    (appendPairs r cs).size = ∑ j : Fin r, (cs j).size := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [appendPairs, circuit_simps, Nat.add_zero, ih, Fin.sum_univ_castSucc]

private theorem depth_appendPairs_le {σ : Signature} {n : ℕ} (r : ℕ) (cs : Fin r → Circuit σ n 2)
    {D : ℕ} (h : ∀ j, (cs j).depth ≤ D) : (appendPairs r cs).depth ≤ D := by
  induction r with
  | zero => simp only [appendPairs, circuit_simps, Nat.zero_le]
  | succ r ih =>
    have h1 := ih (fun j => cs j.castSucc) fun j => h j.castSucc
    have h2 := h (Fin.last r)
    circuit_bound [appendPairs]

private theorem eval_appendPairs {σ : Signature} {U : Type*} {n : ℕ}
    (I : Interpretation σ U) (r : ℕ) (cs : Fin r → Circuit σ n 2) (x : Fin n → U)
    (j : Fin r) (b : Fin 2) :
    (appendPairs r cs).eval I x ⟨2 * j.val + b.val, by omega⟩ = (cs j).eval I x b := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [appendPairs, circuit_simps, finCongr_apply]
      rw [show Fin.cast (show 2 * (r + 1) = 2 * r + 2 by omega)
          ⟨2 * (Fin.last r).val + b.val, by omega⟩ = Fin.natAdd (2 * r) b from
          Fin.ext (by simp only [Fin.val_cast, Fin.val_last, Fin.val_natAdd]), Fin.append_right]
    · simp only [appendPairs, circuit_simps, finCongr_apply]
      rw [show Fin.cast (show 2 * (r + 1) = 2 * r + 2 by omega)
          ⟨2 * j.castSucc.val + b.val, by omega⟩ = Fin.castAdd 2 ⟨2 * j.val + b.val, by omega⟩
          from Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd]),
        Fin.append_left]
      exact ih (fun i => cs i.castSucc) j

private theorem size_switchLayerB2 (m : ℕ) : (switchLayerB2 m).size = 4 * m := by
  simp only [switchLayerB2, circuit_simps, size_appendPairs, size_switch2B2, Nat.zero_add,
    Nat.add_zero, mul_comm]

private theorem depth_switchLayerB2_le (m : ℕ) : (switchLayerB2 m).depth ≤ 3 := by
  unfold switchLayerB2
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, Nat.zero_add]
  refine depth_appendPairs_le m _ fun _ => ?_
  have hs : switch2B2.depth ≤ 3 := depth_switch2B2.le
  circuit_bound

private theorem layerPerm_castAdd (m : ℕ) (s : Fin m → Bool) (j : Fin m) :
    layerPerm m s (Fin.castAdd m j) = if s j then Fin.natAdd m j else Fin.castAdd m j := by
  simp only [layerPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  cases hs : s j <;> simp only [sumLayerPerm, Equiv.coe_fn_mk, hs, Bool.false_eq_true, ↓reduceIte,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private theorem layerPerm_natAdd (m : ℕ) (s : Fin m → Bool) (j : Fin m) :
    layerPerm m s (Fin.natAdd m j) = if s j then Fin.castAdd m j else Fin.natAdd m j := by
  simp only [layerPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  cases hs : s j <;> simp only [sumLayerPerm, Equiv.coe_fn_mk, hs, Bool.false_eq_true, ↓reduceIte,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private theorem eval_switchLayerB2 (m : ℕ) (x : Fin (m + m) → Bool) (s : Fin m → Bool)
    (i : Fin (m + m)) :
    (switchLayerB2 m).eval fullInterpretation (Fin.append x s) i = x (layerPerm m s i) := by
  induction i using Fin.addCases with
  | left j =>
    simp only [switchLayerB2, circuit_simps, Fin.addCases_left]
    rw [show (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val + (0 : Fin 2).val, by omega⟩
      from rfl, eval_appendPairs]
    simp only [circuit_simps, eval_switch2B2_zero, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, layerPerm_castAdd]
    cases s j <;> rfl
  | right j =>
    simp only [switchLayerB2, circuit_simps, Fin.addCases_right]
    rw [show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val + (1 : Fin 2).val, by omega⟩
      from rfl, eval_appendPairs]
    simp only [circuit_simps, eval_switch2B2_one, Matrix.cons_val_two, Matrix.cons_val_succ,
      Matrix.vecHead, Matrix.vecTail, layerPerm_natAdd]
    cases s j <;> rfl

private theorem eval_append_comp_addCases {a b c d : ℕ} (x : Fin a → Bool)
    (y : Fin b → Bool) (f : Fin c → Fin a) (g : Fin d → Fin b) :
    (Fin.append x y ∘ Fin.addCases (fun j => Fin.castAdd b (f j))
      (fun j => Fin.natAdd a (g j))) =
      Fin.append (fun j => x (f j)) (fun j => y (g j)) := funext fun u => by
  induction u using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, Fin.addCases_left]
    rw [Fin.append_left (fun j => x (f j)) _ j]
    exact Fin.append_left x y (f j)
  | right j =>
    simp only [Function.comp_apply, Fin.addCases_right]
    rw [Fin.append_right (fun j => x (f j)) _ j]
    exact Fin.append_right x y (g j)

private theorem eval_universalBenesCircuit_step (k : ℕ)
    (ih : ∀ (x : Fin (2 ^ (k + 1)) → Bool) (cfg : Fin (benesSwitchCount (k + 1)) → Bool)
      (i : Fin (2 ^ (k + 1))),
      (universalBenesCircuit (k + 1)).eval fullInterpretation (Fin.append x cfg) i =
        x (benesNetwork (k + 1) cfg i))
    (x : Fin (2 ^ (k + 2)) → Bool) (cfg : Fin (benesSwitchCount (k + 2)) → Bool)
    (i : Fin (2 ^ (k + 2))) :
    (universalBenesCircuit (k + 2)).eval fullInterpretation (Fin.append x cfg) i =
      x (benesNetwork (k + 2) cfg i) := by
  set m := 2 ^ (k + 1)
  set cSub := benesSwitchCount (k + 1)
  set sIn : Fin m → Bool := fun j => cfg (Fin.castAdd m (Fin.castAdd (cSub + cSub) j))
  set cTop : Fin cSub → Bool := fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.castAdd cSub j)))
  set cBot : Fin cSub → Bool := fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.natAdd cSub j)))
  set sOut : Fin m → Bool := fun j => cfg (Fin.natAdd (m + (cSub + cSub)) j)
  simp only [universalBenesCircuit, circuit_simps]
  rw [eval_append_comp_addCases x cfg (fun i => (castHalf (k + 1)).symm i)
    (fun j => Fin.castAdd m (Fin.castAdd (cSub + cSub) j))]
  set data1 : Fin (m + m) → Bool := fun u => x ((castHalf (k + 1)).symm (layerPerm m sIn u))
  rw [show (switchLayerB2 m).eval fullInterpretation
      (Fin.append (fun i => x ((castHalf (k + 1)).symm i)) sIn) = data1 from
      funext fun u => eval_switchLayerB2 m _ sIn u]
  set rest : Fin (cSub + cSub + m) → Bool := Fin.append x cfg ∘ Fin.addCases
    (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.castAdd m (Fin.natAdd m j)))
    (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.natAdd (m + (cSub + cSub)) j))
  have htop : (fun j => rest (Fin.castAdd m (Fin.castAdd cSub j))) = cTop := funext fun j => by
    simp only [rest, Function.comp_apply, Fin.addCases_left]
    exact Fin.append_right x cfg _
  have hbot : (fun j => rest (Fin.castAdd m (Fin.natAdd cSub j))) = cBot := funext fun j => by
    simp only [rest, Function.comp_apply, Fin.addCases_left]
    exact Fin.append_right x cfg _
  have hout : (Fin.append data1 rest ∘
      fun j => Fin.natAdd (m + m) (Fin.natAdd (cSub + cSub) j)) = sOut := funext fun j => by
    simp only [Function.comp_apply]
    rw [Fin.append_right data1 rest]
    simp only [rest, Function.comp_apply, Fin.addCases_right]
    exact Fin.append_right x cfg _
  rw [eval_append_comp_addCases data1 rest (Fin.castAdd m)
        (fun j => Fin.castAdd m (Fin.castAdd cSub j)),
      eval_append_comp_addCases data1 rest (Fin.natAdd m)
        (fun j => Fin.castAdd m (Fin.natAdd cSub j)),
      htop, hbot, hout, eval_switchLayerB2]
  generalize hu : layerPerm m sOut (castHalf (k + 1) i) = u
  induction u using Fin.addCases with
  | left j =>
    rw [Fin.append_left, ih]
    dsimp only [data1, benesNetwork]
    simp only [Equiv.trans_apply]
    change x ((castHalf (k + 1)).symm ((layerPerm m sIn)
      (Fin.castAdd m ((benesNetwork (k + 1) cTop) j)))) = _
    rw [hu, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
  | right j =>
    rw [Fin.append_right, ih]
    dsimp only [data1, benesNetwork]
    simp only [Equiv.trans_apply]
    change x ((castHalf (k + 1)).symm ((layerPerm m sIn)
      (Fin.natAdd m ((benesNetwork (k + 1) cBot) j)))) = _
    rw [hu, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]

/-- Semantic correctness of `universalBenesCircuit`: evaluates to `x ∘ benesNetwork k cfg`. -/
theorem eval_universalBenesCircuit (k : ℕ) (x : Fin (2 ^ k) → Bool)
    (cfg : Fin (benesSwitchCount k) → Bool) (i : Fin (2 ^ k)) :
    (universalBenesCircuit k).eval fullInterpretation (Fin.append x cfg) i =
      x (benesNetwork k cfg i) := by
  induction k with
  | zero => exact Fin.append_left x cfg i
  | succ k ih =>
    cases k with
    | zero =>
      simp only [universalBenesCircuit, circuit_simps]
      have harg : (Fin.append x cfg ∘ Fin.addCases
          (fun i => Fin.castAdd (benesSwitchCount 1) ((castHalf 0).symm i))
          (fun j => Fin.natAdd (2 ^ 1) j)) =
          Fin.append (fun i => x ((castHalf 0).symm i)) cfg := funext fun u => by
        fin_cases u <;> rfl
      exact (congrFun (congrArg ((switchLayerB2 1).eval fullInterpretation) harg) _).trans
        (eval_switchLayerB2 1 _ cfg _)
    | succ k => exact eval_universalBenesCircuit_step k ih x cfg i

/-- Evaluating `universalBenesCircuit k` with control vector `benesRoute k π` computes `x ∘ π`. -/
theorem eval_universalBenesCircuit_benesRoute (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k)))
    (x : Fin (2 ^ k) → Bool) (i : Fin (2 ^ k)) :
    (universalBenesCircuit k).eval fullInterpretation (Fin.append x (benesRoute k π)) i =
      x (π i) := by
  rw [eval_universalBenesCircuit, benesNetwork_benesRoute]

/-- Exact gate count of `universalBenesCircuit k`: `4 * benesSwitchCount k`. -/
theorem size_universalBenesCircuit (k : ℕ) :
    (universalBenesCircuit k).size = 4 * benesSwitchCount k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      simp only [universalBenesCircuit, benesSwitchCount, circuit_simps, size_switchLayerB2,
        Nat.zero_add, Nat.add_zero]
    | succ k =>
      simp only [universalBenesCircuit, benesSwitchCount, circuit_simps, size_switchLayerB2, ih]
      ring

/-- Tight `O(N log N)` gate-count upper bound `4 * k * 2 ^ k` for `universalBenesCircuit k`. -/
theorem size_universalBenesCircuit_le (k : ℕ) :
    (universalBenesCircuit k).size ≤ 4 * k * 2 ^ k := by
  rw [size_universalBenesCircuit, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (benesSwitchCount_le k)

/-- Depth bound of `universalBenesCircuit k`: at most `3` per switch layer (`0` for `k = 0`,
`3 * (2 * k - 1)` for all `k`). -/
theorem depth_universalBenesCircuit_le (k : ℕ) :
    (universalBenesCircuit k).depth ≤ 3 * (2 * k - 1) := by
  induction k with
  | zero => exact (Circuit.depth_wiring (Fin.castAdd 0)).le
  | succ k ih =>
    cases k with
    | zero =>
      have hsw := depth_switchLayerB2_le 1
      circuit_bound [universalBenesCircuit]
    | succ k =>
      have hsw := depth_switchLayerB2_le (2 ^ (k + 1))
      circuit_bound [universalBenesCircuit]

/-! ### Part 4: Canonical subset-zeta / Möbius / Yates bridges for `hypercubeEvalB2` -/

open Cslib.BitString
open Cslib.Algorithms.Lean

private theorem maskSet_subset_iff_testBit {k : ℕ} (i u : Fin (2 ^ k)) :
    Yates.maskSet k i.val ⊆ Yates.maskSet k u.val ↔
      ∀ j : Fin k, i.val.testBit j.val = true → u.val.testBit j.val = true := by
  simp only [Finset.subset_iff, Yates.mem_maskSet]

/-- The pure-XOR `B₂` butterfly `SparsePolyShiftFFT.hypercubeEvalB2 k` (exact size
`k * 2 ^ (k - 1)`, exact depth `k`) computes `Cslib.BitString.subsetZeta` over `ZMod 2`. -/
theorem eval_hypercubeEvalB2_eq_subsetZeta (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u =
      bitEquiv (subsetZeta (fun S : Finset (Fin k) => bitEquiv.symm (c (Yates.maskIndex S)))
        (Yates.maskSet k u.val)) := by
  rw [eval_hypercubeEvalB2]
  unfold hypercubePolyEval subsetZeta
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i : Fin (2 ^ k) => Yates.maskSet k i.val)
    (fun S : Finset (Fin k) => Yates.maskIndex S) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_powerset.mpr ((maskSet_subset_iff_testBit i u).mpr (Finset.mem_filter.mp hi).2)
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (maskSet_subset_iff_testBit _ u).mp ?_⟩
    simpa only [Yates.maskSet_maskIndex] using Finset.mem_powerset.mp hS
  · intro i _
    exact Yates.maskIndex_maskSet i
  · intro S _
    exact Yates.maskSet_maskIndex S
  · intro i _
    rw [Yates.maskIndex_maskSet]

/-- The pure-XOR `B₂` butterfly `SparsePolyShiftFFT.hypercubeEvalB2 k` computes
`Cslib.BitString.subsetMobius` over `ZMod 2`. -/
theorem eval_hypercubeEvalB2_eq_subsetMobius (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u =
      bitEquiv (subsetMobius (fun S : Finset (Fin k) => bitEquiv.symm (c (Yates.maskIndex S)))
        (Yates.maskSet k u.val)) := by
  rw [eval_hypercubeEvalB2_eq_subsetZeta]
  congr 1
  unfold subsetZeta subsetMobius
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one, one_pow,
    one_mul]

/-- The pure-XOR `B₂` butterfly `SparsePolyShiftFFT.hypercubeEvalB2 k` computes `Yates.zeta` over
`ZMod 2` [Yates1937]. -/
theorem eval_hypercubeEvalB2_eq_yates_zeta (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u =
      bitEquiv ((Yates.zeta (Vector.ofFn fun i : Fin (2 ^ k) => bitEquiv.symm (c i)))[u.val]'(
        u.isLt)) := by
  rw [eval_hypercubeEvalB2_eq_subsetZeta, Yates.getElem_zeta]
  intro m hm
  simpa only [Vector.getElem_ofFn] using
    congrArg (fun j => bitEquiv.symm (c j)) (Yates.maskIndex_maskSet (⟨m, hm⟩ : Fin (2 ^ k))).symm

/-- **Exact depth of `SparsePolyShiftFFT.hypercubeEvalB2`:** `k = Nat.log 2 (2 ^ k)`.
The upper bound is `SparsePolyShiftFFT.depth_hypercubeEvalB2_le`; the matching lower bound follows
from `Program.card_wireSupport_le_pow` since the all-ones output depends on all `2 ^ k` inputs. -/
theorem depth_hypercubeEvalB2 (k : ℕ) : (hypercubeEvalB2 k).depth = k := by
  refine le_antisymm (depth_hypercubeEvalB2_le k) ?_
  let o : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) (by decide)⟩
  let S := (hypercubeEvalB2 k).program.wireSupport ((hypercubeEvalB2 k).outputs o)
  have hmem : ∀ i : Fin (2 ^ k), i ∈ S := fun i => by
    by_contra hi
    let x : BitString (2 ^ k) := fun _ => false
    let y : BitString (2 ^ k) := fun j => decide (j = i)
    have hagree : ∀ j ∈ S, x j = y j := fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [x, y, hne]
    have heq : (hypercubeEvalB2 k).eval fullInterpretation x o =
        (hypercubeEvalB2 k).eval fullInterpretation y o :=
      Program.trace_congr _ fullInterpretation x y _ hagree
    rw [eval_hypercubeEvalB2, eval_hypercubeEvalB2] at heq
    have hx : hypercubePolyEval k x o = false := by
      unfold hypercubePolyEval
      have h0 : (∑ t : Fin (2 ^ k),
          if ∀ j : Fin k, t.val.testBit j.val = true → o.val.testBit j.val = true then
            bitEquiv.symm (x t)
          else 0) = 0 := by
        simp [x]
      rw [h0]
      rfl
    have hy : hypercubePolyEval k y o = true := by
      unfold hypercubePolyEval
      have hsum : (∑ t : Fin (2 ^ k),
          if ∀ j : Fin k, t.val.testBit j.val = true → o.val.testBit j.val = true then
            bitEquiv.symm (y t)
          else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [y, o]
        · intro t _ hti
          simp [y, hti]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      rw [hsum]
      rfl
    rw [hx, hy] at heq
    cases heq
  have hfan : (hypercubeEvalB2 k).program.FanInAtMost 2 :=
    Program.fanInAtMost_of_arity_le (fun op => by cases op <;> simp [fullSignature]) _
  have hcard : 2 ^ k ≤ 2 ^ (hypercubeEvalB2 k).depth := by
    calc 2 ^ k = (Finset.univ : Finset (Fin (2 ^ k))).card := by simp
      _ ≤ S.card := Finset.card_le_card fun i _ => hmem i
      _ ≤ 2 ^ (hypercubeEvalB2 k).outputDepths o :=
          Program.card_wireSupport_le_pow hfan _
      _ ≤ 2 ^ (hypercubeEvalB2 k).depth :=
          Nat.pow_le_pow_right (by decide) (Circuit.outputDepths_le_depth _ o)
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp hcard

end Cslib.Circuits.Boolean.UpperBounds
