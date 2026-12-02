/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Interval-Split Parse-Tree Sum Identity

Combinatorial unique-decomposition induction for interval-split encodings of binary parse trees
with `b - a + 1` leaves. Summing local root-indicator and bilinear node-weight products over all
in-bounds `SliceCfg W a b` configurations recovers any graded family `H : W → ℕ → P` satisfying
an algebraic bilinear recurrence.

## Main definitions

* `Cslib.Circuits.Arithmetic.intervalRootInd`: root indicator on `[a, b]` for wire `w`.
* `Cslib.Circuits.Arithmetic.intervalNodeWeight`: local bilinear node weight at split `m`.
* `Cslib.Circuits.Arithmetic.SliceCfg`: bounded interval-split configuration on `[a, b]`.
* `Cslib.Circuits.Arithmetic.SliceCfg.weight`: weighted contribution of a bounded slice
  configuration.

## Main results

* `Cslib.Circuits.Arithmetic.sum_sliceCfg_eq_homog`: summing over all in-bounds `SliceCfg W a b`
  equals `H w (b - a + 1)`.

## Implementation notes

Proofs work with the `ℕ`-indexed functions `SliceCfg.l`, `SliceCfg.r`, `SliceCfg.Wint` and
`SliceCfg.Wleaf` rather than the `Fin`-offset fields: `SliceCfg.ofFun` builds a configuration
from such functions and `SliceCfg.Agrees` records agreement on a sub-interval. The main identity
expands the root indicator over root splits `m₀`. By `interval_split_unique_decomp`, nonzero
contributions at root split `m₀` come from configurations split at `m₀` (`SliceCfg.SplitsAt`),
and those split configurations are in bijection via `SliceCfg.glue` with pairs of child
configurations on `[a, m₀]` and `[m₀ + 1, b]`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset

section ParseTreeSlice

variable {K : Type*} [CommRing K]

/-- Unique-decomposition lemma for interval-split binary trees: if every internal split `m` in
`[a, b)` satisfies `l m ≤ m < r m` and has valid left/right child splits whenever its left/right
sub-interval has length `≥ 2`, and some `m₀ ∈ [a, b)` spans `[a, b]`, then every `m ∈ [a, b)`
stays inside `[a, b]`, every `m < m₀` has `r m ≤ m₀`, and every `m > m₀` has `m₀ + 1 ≤ l m`. -/
private theorem interval_split_unique_decomp (l r : ℕ → ℕ) :
    ∀ (len a b : ℕ), b - a = len → a < b →
      (∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m) →
      (∀ m, a ≤ m → m < b → l m < m →
        ∃ mL, l m ≤ mL ∧ mL < m ∧ l mL = l m ∧ r mL = m) →
      (∀ m, a ≤ m → m < b → m + 1 < r m →
        ∃ mR, m + 1 ≤ mR ∧ mR < r m ∧ l mR = m + 1 ∧ r mR = r m) →
      ∀ m₀, a ≤ m₀ → m₀ < b → l m₀ = a → r m₀ = b →
        (∀ m, a ≤ m → m < b → a ≤ l m ∧ r m ≤ b) ∧
        (∀ m, a ≤ m → m < m₀ → a ≤ l m ∧ r m ≤ m₀) ∧
        (∀ m, m₀ + 1 ≤ m → m < b → m₀ + 1 ≤ l m ∧ r m ≤ b) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro a b hlen hab hbounds hL hR m₀ ham₀ hm₀b hlm₀ hrm₀
    have hLeft : ∀ m, a ≤ m → m < m₀ → a ≤ l m ∧ r m ≤ m₀ := by
      by_cases hlt : a < m₀
      · obtain ⟨mL, hmLa, hmLm, hlL, hrL⟩ := hL m₀ ham₀ hm₀b (by omega)
        rw [hlm₀] at hmLa hlL
        have hsub := ih (m₀ - a) (by omega) a m₀ rfl hlt
          (fun m h1 h2 => hbounds m h1 (by omega))
          (fun m h1 h2 => hL m h1 (by omega))
          (fun m h1 h2 => hR m h1 (by omega))
          mL hmLa hmLm hlL hrL
        exact hsub.1
      · intro m h1 h2; omega
    have hRight : ∀ m, m₀ + 1 ≤ m → m < b → m₀ + 1 ≤ l m ∧ r m ≤ b := by
      by_cases hlt : m₀ + 1 < b
      · obtain ⟨mR, hmRm, hmRb, hlR, hrR⟩ := hR m₀ ham₀ hm₀b (by omega)
        rw [hrm₀] at hmRb hrR
        have hsub := ih (b - (m₀ + 1)) (by omega) (m₀ + 1) b rfl hlt
          (fun m h1 h2 => hbounds m (by omega) h2)
          (fun m h1 h2 => hL m (by omega) h2)
          (fun m h1 h2 => hR m (by omega) h2)
          mR hmRm hmRb hlR hrR
        exact hsub.1
      · intro m h1 h2; omega
    refine ⟨?_, hLeft, hRight⟩
    intro m h1 h2
    rcases lt_trichotomy m m₀ with hlt | rfl | hgt
    · have h := hLeft m h1 hlt; omega
    · omega
    · have h := hRight m (by omega) h2; omega

/-- Root-interval indicator on `[a, b]` inside a slice `(l, r, Wint, Wleaf)`. -/
@[expose] noncomputable def intervalRootInd {W : Type*} [DecidableEq W]
    (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) (a b : ℕ) (w : W) : K :=
  if a = b then
    if Wleaf a = w then 1 else 0
  else
    ∑ m ∈ Finset.Ico a b, if l m = a ∧ r m = b ∧ Wint m = w then 1 else 0

/-- Local node weight at split `m` given `(l, r, Wint, Wleaf)` and bilinear table `β`. -/
@[expose] noncomputable def intervalNodeWeight {W : Type*} [Fintype W] [DecidableEq W]
    (β : W → ℕ → ℕ → W → W → K) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) (m : ℕ) : K :=
  ∑ u : W, ∑ v : W,
    β (Wint m) (r m - l m + 1) (m - l m + 1) u v *
      intervalRootInd l r Wint Wleaf (l m) m u *
      intervalRootInd l r Wint Wleaf (m + 1) (r m) v

theorem intervalRootInd_self {W : Type*} [DecidableEq W]
    (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) (a : ℕ) (w : W) :
    intervalRootInd (K := K) l r Wint Wleaf a a w = if Wleaf a = w then 1 else 0 := by
  simp [intervalRootInd]

theorem intervalRootInd_of_ne {W : Type*} [DecidableEq W]
    (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) {a b : ℕ} (hab : a ≠ b) (w : W) :
    intervalRootInd (K := K) l r Wint Wleaf a b w =
      ∑ m ∈ Finset.Ico a b, if l m = a ∧ r m = b ∧ Wint m = w then 1 else 0 := by
  simp [intervalRootInd, hab]

/-- A nonzero root indicator on a nondegenerate interval `[x, y]` exhibits a split spanning it. -/
private theorem exists_split_of_intervalRootInd_ne_zero {W : Type*} [DecidableEq W]
    {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W} {x y : ℕ} {u : W}
    (h : intervalRootInd (K := K) l r Wint Wleaf x y u ≠ 0) (hxy : x ≠ y) :
    ∃ k, x ≤ k ∧ k < y ∧ l k = x ∧ r k = y := by
  rw [intervalRootInd_of_ne _ _ _ _ hxy] at h
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hne with hk'
  · exact ⟨k, (mem_Ico.1 hk).1, (mem_Ico.1 hk).2, hk'.1, hk'.2.1⟩
  · exact absurd rfl hne

/-- A nonzero node weight at `m` exhibits a left child spanning `[l m, m]` and a right child
spanning `[m + 1, r m]` whenever these intervals are nondegenerate. -/
private theorem children_of_intervalNodeWeight_ne_zero {W : Type*} [Fintype W] [DecidableEq W]
    {β : W → ℕ → ℕ → W → W → K} {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W} {m : ℕ}
    (h : intervalNodeWeight β l r Wint Wleaf m ≠ 0) :
    (l m ≠ m → ∃ mL, l m ≤ mL ∧ mL < m ∧ l mL = l m ∧ r mL = m) ∧
      (m + 1 ≠ r m → ∃ mR, m + 1 ≤ mR ∧ mR < r m ∧ l mR = m + 1 ∧ r mR = r m) := by
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact ⟨exists_split_of_intervalRootInd_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hv)),
    exists_split_of_intervalRootInd_ne_zero (right_ne_zero_of_mul hv)⟩

/-- The root indicator on `[x, y]` only reads splits in `[x, y)` and the leaf `x`. -/
private theorem intervalRootInd_congr {W : Type*} [DecidableEq W]
    {l r l' r' : ℕ → ℕ} {Wint Wleaf Wint' Wleaf' : ℕ → W} {x y : ℕ} (u : W)
    (hl : Set.EqOn l l' (Set.Ico x y)) (hr : Set.EqOn r r' (Set.Ico x y))
    (hw : Set.EqOn Wint Wint' (Set.Ico x y)) (hleaf : Wleaf x = Wleaf' x) :
    intervalRootInd (K := K) l r Wint Wleaf x y u = intervalRootInd l' r' Wint' Wleaf' x y u := by
  unfold intervalRootInd
  rw [hleaf, Finset.sum_congr rfl fun k hk => by
    rw [hl (mem_Ico.1 hk), hr (mem_Ico.1 hk), hw (mem_Ico.1 hk)]]

/-- Node weights at `m ∈ [lo, hi)` only read the data on `[lo, hi]` when `l m` and `r m` lie in
`[lo, hi]`. -/
private theorem intervalNodeWeight_congr {W : Type*} [Fintype W] [DecidableEq W]
    (β : W → ℕ → ℕ → W → W → K) {l r l' r' : ℕ → ℕ} {Wint Wleaf Wint' Wleaf' : ℕ → W}
    {lo hi m : ℕ} (hl : Set.EqOn l l' (Set.Ico lo hi)) (hr : Set.EqOn r r' (Set.Ico lo hi))
    (hw : Set.EqOn Wint Wint' (Set.Ico lo hi)) (hleaf : Set.EqOn Wleaf Wleaf' (Set.Icc lo hi))
    (hm : m ∈ Set.Ico lo hi) (hlm : l m ∈ Set.Icc lo hi) (hrm : r m ≤ hi) :
    intervalNodeWeight β l r Wint Wleaf m = intervalNodeWeight β l' r' Wint' Wleaf' m := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := And.intro hm hlm
  have hL := Set.Ico_subset_Ico h3 h2.le
  have hR := Set.Ico_subset_Ico (show lo ≤ m + 1 by omega) hrm
  unfold intervalNodeWeight
  rw [← hl hm, ← hr hm, ← hw hm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [intervalRootInd_congr u (hl.mono hL) (hr.mono hL) (hw.mono hL) (hleaf hlm),
    intervalRootInd_congr v (hl.mono hR) (hr.mono hR) (hw.mono hR) (hleaf ⟨by omega, by omega⟩)]

/-- Weight of an interval parse tree on `[a, b]` without its root indicator: the node-weight and
leaf-value products when every split of `[a, b)` is in bounds, and zero otherwise. -/
private noncomputable def intervalTreeWeight {W : Type*} [Fintype W] [DecidableEq W]
    {P : Type*} [CommRing P] [Algebra K P]
    (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W)
    (a b : ℕ) : P :=
  open scoped Classical in
  if ∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m then
    algebraMap K P (∏ m ∈ Finset.Ico a b, intervalNodeWeight β l r Wint Wleaf m) *
      ∏ i ∈ Finset.Icc a b, H (Wleaf i) 1
  else 0

section TreeWeight

variable {W : Type*} [Fintype W] [DecidableEq W] {P : Type*} [CommRing P] [Algebra K P]
  (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)

/-- The tree weight on `[a, b]` only reads the data on `[a, b]` when endpoints stay in `[a, b]`. -/
private theorem intervalTreeWeight_congr {l r l' r' : ℕ → ℕ} {Wint Wleaf Wint' Wleaf' : ℕ → W}
    {a b : ℕ} (hl : Set.EqOn l l' (Set.Ico a b)) (hr : Set.EqOn r r' (Set.Ico a b))
    (hw : Set.EqOn Wint Wint' (Set.Ico a b)) (hleaf : Set.EqOn Wleaf Wleaf' (Set.Icc a b))
    (hbd : ∀ m ∈ Set.Ico a b, l m ∈ Set.Icc a b ∧ r m ≤ b) :
    intervalTreeWeight H β l r Wint Wleaf a b = intervalTreeWeight H β l' r' Wint' Wleaf' a b := by
  have hB : (∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m) ↔
      ∀ m, a ≤ m → m < b → l' m ≤ m ∧ m < r' m :=
    forall_congr' fun m => imp_congr_right fun h1 => imp_congr_right fun h2 => by
      rw [hl ⟨h1, h2⟩, hr ⟨h1, h2⟩]
  simp only [intervalTreeWeight, hB, Finset.prod_congr rfl fun m hm =>
      intervalNodeWeight_congr β hl hr hw hleaf (mem_Ico.1 hm) (hbd m (mem_Ico.1 hm)).1
        (hbd m (mem_Ico.1 hm)).2,
    Finset.prod_congr rfl fun i hi => congrArg (H · 1) (hleaf (mem_Icc.1 hi))]

/-- If the tree weight on `[a, b]` is nonzero and the split `m₀` spans `[a, b]`, then every split
of `[a, m₀)` has endpoints `≤ m₀` and every split of `(m₀, b)` has endpoints `> m₀`. -/
private theorem splits_of_intervalTreeWeight_ne_zero {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W}
    {a b m₀ : ℕ} (h : intervalTreeWeight H β l r Wint Wleaf a b ≠ 0) (hm₀ : m₀ ∈ Ico a b)
    (hl : l m₀ = a) (hr : r m₀ = b) :
    (∀ m, a ≤ m → m < m₀ → l m ≤ m₀ ∧ r m ≤ m₀) ∧
      (∀ m, m₀ < m → m < b → m₀ < l m ∧ m₀ < r m) := by
  obtain ⟨ha, hb⟩ := mem_Ico.1 hm₀
  unfold intervalTreeWeight at h
  split_ifs at h with hB
  · have hch (m) (h1 : a ≤ m) (h2 : m < b) := children_of_intervalNodeWeight_ne_zero
      fun h0 => h (by rw [Finset.prod_eq_zero (mem_Ico.2 ⟨h1, h2⟩) h0, map_zero, zero_mul])
    obtain ⟨-, hL, hR⟩ := interval_split_unique_decomp l r (b - a) a b rfl (ha.trans_lt hb) hB
      (fun m h1 h2 hlt => (hch m h1 h2).1 hlt.ne) (fun m h1 h2 hlt => (hch m h1 h2).2 hlt.ne)
      m₀ ha hb hl hr
    exact ⟨fun m h1 h2 => by have := hL m h1 h2; have := hB m h1 (by omega); omega,
      fun m h1 h2 => by have := hR m h1 h2; have := hB m (by omega) h2; omega⟩
  · exact absurd rfl h

/-- Factorisation of a tree weight at a root split `m₀` spanning `[a, b]`. -/
private theorem intervalTreeWeight_eq_sum_of_root {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W}
    {a b m₀ : ℕ} {w : W} (hm₀ : m₀ ∈ Ico a b) (hl : l m₀ = a) (hr : r m₀ = b)
    (hw : Wint m₀ = w) :
    intervalTreeWeight H β l r Wint Wleaf a b =
      ∑ u : W, ∑ v : W, algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
        (algebraMap K P (intervalRootInd l r Wint Wleaf a m₀ u) *
          intervalTreeWeight H β l r Wint Wleaf a m₀) *
        (algebraMap K P (intervalRootInd l r Wint Wleaf (m₀ + 1) b v) *
          intervalTreeWeight H β l r Wint Wleaf (m₀ + 1) b) := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hm₀
  have hB : (∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m) ↔
      (∀ m, a ≤ m → m < m₀ → l m ≤ m ∧ m < r m) ∧
        ∀ m, m₀ + 1 ≤ m → m < b → l m ≤ m ∧ m < r m :=
    ⟨fun h => ⟨fun m h₁ h₂ => h m h₁ (by omega), fun m h₁ h₂ => h m (by omega) h₂⟩,
      fun ⟨hL, hR⟩ m h₁ h₂ => by
        rcases lt_trichotomy m m₀ with h | rfl | h
        exacts [hL m h₁ h, by omega, hR m h h₂]⟩
  have hnw : intervalNodeWeight β l r Wint Wleaf m₀ = ∑ u : W, ∑ v : W,
      β w (b - a + 1) (m₀ - a + 1) u v * intervalRootInd l r Wint Wleaf a m₀ u *
        intervalRootInd l r Wint Wleaf (m₀ + 1) b v := by
    simp only [intervalNodeWeight, hl, hr, hw]
  unfold intervalTreeWeight
  rw [← Finset.prod_Ico_consecutive _ h1 h2.le, Finset.prod_eq_prod_Ico_succ_bot h2, hnw,
    ← Finset.Ico_add_one_right_eq_Icc a b,
    ← Finset.prod_Ico_consecutive _ (show a ≤ m₀ + 1 by omega) (show m₀ + 1 ≤ b + 1 by omega),
    Finset.Ico_add_one_right_eq_Icc, Finset.Ico_add_one_right_eq_Icc]
  simp only [hB, ite_and]
  split_ifs <;> simp only [map_mul, map_sum, mul_zero, zero_mul, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end TreeWeight

/-- Bounded interval-split configurations on `[a, b]` (`a ≤ b`): functions `l, r, Wint` on
`Fin (b - a)` (representing splits `a + j` with `a ≤ l ≤ a + j < r ≤ b`) and `Wleaf` on
`Fin (b - a + 1)` (representing leaves `a + i`). -/
@[ext]
structure SliceCfg (W : Type*) (a b : ℕ) where
  /-- Left endpoint offset for each internal split `a + j`. -/
  lOff : Fin (b - a) → Fin (b - a + 1)
  /-- Right endpoint offset for each internal split `a + j`. -/
  rOff : Fin (b - a) → Fin (b - a + 1)
  /-- Wire label for each internal split `a + j`. -/
  wInt : Fin (b - a) → W
  /-- Wire label for each leaf `a + i`. -/
  wLeaf : Fin (b - a + 1) → W

instance SliceCfg.instFintype {W : Type*} [Fintype W] (a b : ℕ) : Fintype (SliceCfg W a b) :=
  Fintype.ofEquiv
    ((Fin (b - a) → Fin (b - a + 1)) × (Fin (b - a) → Fin (b - a + 1)) ×
      (Fin (b - a) → W) × (Fin (b - a + 1) → W))
    { toFun := fun ⟨lOff, rOff, wInt, wLeaf⟩ => ⟨lOff, rOff, wInt, wLeaf⟩
      invFun := fun c => (c.lOff, c.rOff, c.wInt, c.wLeaf)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Left endpoint function `l : ℕ → ℕ` induced by a bounded slice configuration. -/
@[expose] def SliceCfg.l {W : Type*} {a b : ℕ} (c : SliceCfg W a b) (m : ℕ) : ℕ :=
  if h : a ≤ m ∧ m < b then a + (c.lOff ⟨m - a, by omega⟩).val else a

/-- Right endpoint function `r : ℕ → ℕ` induced by a bounded slice configuration. -/
@[expose] def SliceCfg.r {W : Type*} {a b : ℕ} (c : SliceCfg W a b) (m : ℕ) : ℕ :=
  if h : a ≤ m ∧ m < b then a + (c.rOff ⟨m - a, by omega⟩).val else b

/-- Internal-node wire label function `Wint : ℕ → W` induced by a bounded slice configuration. -/
@[expose] noncomputable def SliceCfg.Wint {W : Type*} [Nonempty W] {a b : ℕ}
    (c : SliceCfg W a b) (m : ℕ) : W :=
  if h : a ≤ m ∧ m < b then c.wInt ⟨m - a, by omega⟩ else Classical.arbitrary W

/-- Leaf wire label function `Wleaf : ℕ → W` induced by a bounded slice configuration. -/
@[expose] noncomputable def SliceCfg.Wleaf {W : Type*} [Nonempty W] {a b : ℕ}
    (c : SliceCfg W a b) (i : ℕ) : W :=
  if h : a ≤ i ∧ i ≤ b then c.wLeaf ⟨i - a, by omega⟩ else Classical.arbitrary W

theorem SliceCfg.l_apply_of_mem {W : Type*} {a b m : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ m) (hb : m < b) :
    c.l m = a + (c.lOff ⟨m - a, by omega⟩).val := by
  simp [SliceCfg.l, ha, hb]

theorem SliceCfg.r_apply_of_mem {W : Type*} {a b m : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ m) (hb : m < b) :
    c.r m = a + (c.rOff ⟨m - a, by omega⟩).val := by
  simp [SliceCfg.r, ha, hb]

theorem SliceCfg.Wint_apply_of_mem {W : Type*} [Nonempty W] {a b m : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ m) (hb : m < b) :
    c.Wint m = c.wInt ⟨m - a, by omega⟩ := by
  simp [SliceCfg.Wint, ha, hb]

theorem SliceCfg.Wleaf_apply_of_mem {W : Type*} [Nonempty W] {a b i : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ i) (hb : i ≤ b) :
    c.Wleaf i = c.wLeaf ⟨i - a, by omega⟩ := by
  simp [SliceCfg.Wleaf, ha, hb]

/-- Predicate asserting that every internal split `j` satisfies `lOff j ≤ j < rOff j`. -/
@[expose] def SliceCfg.inBounds {W : Type*} {a b : ℕ} (c : SliceCfg W a b) : Prop :=
  ∀ j : Fin (b - a), (c.lOff j).val ≤ j.val ∧ j.val < (c.rOff j).val

instance SliceCfg.instDecidableInBounds {W : Type*} {a b : ℕ} (c : SliceCfg W a b) :
    Decidable c.inBounds :=
  Fintype.decidableForallFintype

/-- Weighted contribution of a single interval parse-tree configuration `c : SliceCfg W a b`
for root wire `w`, bilinear coefficients `β`, and leaf values `H · 1` (zero when out of bounds). -/
@[expose] noncomputable def SliceCfg.weight {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {P : Type*} [CommRing P] [Algebra K P]
    (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K) {a b : ℕ}
    (w : W) (c : SliceCfg W a b) : P :=
  open scoped Classical in
  if c.inBounds then
    algebraMap K P (intervalRootInd c.l c.r c.Wint c.Wleaf a b w *
      ∏ m ∈ Finset.Ico a b, intervalNodeWeight β c.l c.r c.Wint c.Wleaf m) *
    ∏ i ∈ Finset.Icc a b, H (c.Wleaf i) 1
  else 0

namespace SliceCfg

variable {W : Type*} {a b : ℕ}

/-- Induced endpoints of splits in `[a, b)` lie in `[a, b]`. -/
private theorem l_r_mem (c : SliceCfg W a b) {m : ℕ} (hm : m ∈ Set.Ico a b) :
    c.l m ∈ Set.Icc a b ∧ c.r m ∈ Set.Icc a b := by
  obtain ⟨h1, h2⟩ := hm
  have := (c.lOff ⟨m - a, by omega⟩).isLt
  have := (c.rOff ⟨m - a, by omega⟩).isLt
  rw [c.l_apply_of_mem h1 h2, c.r_apply_of_mem h1 h2, Set.mem_Icc, Set.mem_Icc]
  omega

/-- `inBounds` stated through the induced endpoint functions. -/
private theorem inBounds_iff (c : SliceCfg W a b) :
    c.inBounds ↔ ∀ m, a ≤ m → m < b → c.l m ≤ m ∧ m < c.r m := by
  refine ⟨fun h m h1 h2 => ?_, fun h j => ?_⟩
  · have := h ⟨m - a, by omega⟩
    rw [c.l_apply_of_mem h1 h2, c.r_apply_of_mem h1 h2]
    dsimp only at this
    omega
  · have := h (a + j) (by omega) (by omega)
    rw [c.l_apply_of_mem (by omega) (by omega), c.r_apply_of_mem (by omega) (by omega)] at this
    simp only [Nat.add_sub_cancel_left, Fin.eta] at this
    omega

/-- The slice configuration on `[a, b]` reading endpoints and labels from `ℕ`-indexed data, with
endpoints clamped into `[a, b]`. -/
private def ofFun (a b : ℕ) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) : SliceCfg W a b where
  lOff j := ⟨min (l (a + j) - a) (b - a), by omega⟩
  rOff j := ⟨min (r (a + j) - a) (b - a), by omega⟩
  wInt j := Wint (a + j)
  wLeaf i := Wleaf (a + i)

variable [Nonempty W]

/-- `c` reads `l, r, Wint` on `[lo, hi)` and `Wleaf` on `[lo, hi]` as the given functions. -/
private structure Agrees (c : SliceCfg W a b) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W)
    (lo hi : ℕ) : Prop where
  l : Set.EqOn c.l l (Set.Ico lo hi)
  r : Set.EqOn c.r r (Set.Ico lo hi)
  wint : Set.EqOn c.Wint Wint (Set.Ico lo hi)
  wleaf : Set.EqOn c.Wleaf Wleaf (Set.Icc lo hi)

private theorem Agrees.trans {a' b' : ℕ} {c : SliceCfg W a b} {c' : SliceCfg W a' b'}
    {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W} {lo hi : ℕ}
    (h : c.Agrees c'.l c'.r c'.Wint c'.Wleaf lo hi) (h' : c'.Agrees l r Wint Wleaf lo hi) :
    c.Agrees l r Wint Wleaf lo hi :=
  ⟨h.l.trans h'.l, h.r.trans h'.r, h.wint.trans h'.wint, h.wleaf.trans h'.wleaf⟩

private theorem Agrees.symm {a' b' : ℕ} {c : SliceCfg W a b} {c' : SliceCfg W a' b'}
    {lo hi : ℕ} (h : c.Agrees c'.l c'.r c'.Wint c'.Wleaf lo hi) :
    c'.Agrees c.l c.r c.Wint c.Wleaf lo hi :=
  ⟨h.l.symm, h.r.symm, h.wint.symm, h.wleaf.symm⟩

/-- A configuration on `[a, b]` is determined by the functions it induces on `[a, b]`. -/
private theorem eq_of_agrees {c c' : SliceCfg W a b} (hab : a ≤ b)
    (h : c.Agrees c'.l c'.r c'.Wint c'.Wleaf a b) : c = c' := by
  ext j
  · have := h.l (x := a + j) ⟨by omega, by omega⟩
    rw [c.l_apply_of_mem (by omega) (by omega), c'.l_apply_of_mem (by omega) (by omega)] at this
    simpa only [Nat.add_sub_cancel_left, Fin.eta, Nat.add_left_cancel_iff] using this
  · have := h.r (x := a + j) ⟨by omega, by omega⟩
    rw [c.r_apply_of_mem (by omega) (by omega), c'.r_apply_of_mem (by omega) (by omega)] at this
    simpa only [Nat.add_sub_cancel_left, Fin.eta, Nat.add_left_cancel_iff] using this
  · have := h.wint (x := a + j) ⟨by omega, by omega⟩
    rw [c.Wint_apply_of_mem (by omega) (by omega),
      c'.Wint_apply_of_mem (by omega) (by omega)] at this
    simpa only [Nat.add_sub_cancel_left, Fin.eta] using this
  · have := h.wleaf (x := a + j) ⟨by omega, by omega⟩
    rw [c.Wleaf_apply_of_mem (by omega) (by omega),
      c'.Wleaf_apply_of_mem (by omega) (by omega)] at this
    simpa only [Nat.add_sub_cancel_left, Fin.eta] using this

/-- `ofFun` induces the given functions wherever their endpoints already lie in `[a, b]`. -/
private theorem agrees_ofFun {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W}
    (hbd : ∀ m ∈ Set.Ico a b, l m ∈ Set.Icc a b ∧ r m ∈ Set.Icc a b) :
    (ofFun a b l r Wint Wleaf).Agrees l r Wint Wleaf a b := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, fun i hi => ?_⟩
  · have := hbd m hm
    rw [l_apply_of_mem _ hm.1 hm.2]
    simp only [ofFun, Nat.add_sub_cancel' hm.1, Set.mem_Icc] at this ⊢
    omega
  · have := hbd m hm
    rw [r_apply_of_mem _ hm.1 hm.2]
    simp only [ofFun, Nat.add_sub_cancel' hm.1, Set.mem_Icc] at this ⊢
    omega
  · rw [Wint_apply_of_mem _ hm.1 hm.2]
    simp only [ofFun, Nat.add_sub_cancel' hm.1]
  · rw [Wleaf_apply_of_mem _ hi.1 hi.2]
    simp only [ofFun, Nat.add_sub_cancel' hi.1]

section Weight

variable [Fintype W] [DecidableEq W] {P : Type*} [CommRing P] [Algebra K P]
  (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)

/-- The weight of a configuration only reads the functions it induces on `[a, b]`. -/
private theorem weight_eq_of_agrees (u : W) {c : SliceCfg W a b} {l r : ℕ → ℕ}
    {Wint Wleaf : ℕ → W} (hab : a ≤ b) (h : c.Agrees l r Wint Wleaf a b) :
    c.weight H β u = algebraMap K P (intervalRootInd l r Wint Wleaf a b u) *
      intervalTreeWeight H β l r Wint Wleaf a b := by
  have hroot := intervalRootInd_congr (K := K) u h.l h.r h.wint (h.wleaf ⟨le_rfl, hab⟩)
  rw [← hroot, ← intervalTreeWeight_congr H β h.l h.r h.wint h.wleaf fun m hm =>
    ⟨(c.l_r_mem hm).1, (c.l_r_mem hm).2.2⟩]
  simp only [weight, intervalTreeWeight, c.inBounds_iff]
  split_ifs
  exacts [by rw [map_mul, mul_assoc], (mul_zero _).symm]

end Weight

/-- `c` has root `w` at the split `m₀` and every other split stays on its side of `m₀`. -/
private structure SplitsAt (c : SliceCfg W a b) (m₀ : ℕ) (w : W) : Prop where
  root : c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w
  left : ∀ m, a ≤ m → m < m₀ → c.l m ≤ m₀ ∧ c.r m ≤ m₀
  right : ∀ m, m₀ < m → m < b → m₀ < c.l m ∧ m₀ < c.r m

private theorem agrees_ofFun_left {m₀ : ℕ} {w : W} {c : SliceCfg W a b} (hc : c.SplitsAt m₀ w)
    (hm₀ : m₀ < b) :
    (ofFun a m₀ c.l c.r c.Wint c.Wleaf).Agrees c.l c.r c.Wint c.Wleaf a m₀ :=
  agrees_ofFun fun m hm => by
    have := c.l_r_mem (m := m) ⟨hm.1, hm.2.trans hm₀⟩
    have := hc.left m hm.1 hm.2
    simp only [Set.mem_Icc] at *
    omega

private theorem agrees_ofFun_right {m₀ : ℕ} {w : W} {c : SliceCfg W a b} (hc : c.SplitsAt m₀ w)
    (hm₀ : a ≤ m₀) :
    (ofFun (m₀ + 1) b c.l c.r c.Wint c.Wleaf).Agrees c.l c.r c.Wint c.Wleaf (m₀ + 1) b :=
  agrees_ofFun fun m hm => by
    have := hm.1
    have := c.l_r_mem (m := m) ⟨by omega, hm.2⟩
    have := hc.right m hm.1 hm.2
    simp only [Set.mem_Icc] at *
    omega

omit [Nonempty W] in
private theorem eqOn_Ico_of_split {α : Type*} {f g : ℕ → α} {m₀ : ℕ} (hf : f m₀ = g m₀)
    (hL : Set.EqOn f g (Set.Ico a m₀)) (hR : Set.EqOn f g (Set.Ico (m₀ + 1) b)) :
    Set.EqOn f g (Set.Ico a b) := fun m hm => by
  rcases lt_trichotomy m m₀ with h | rfl | h
  exacts [hL ⟨hm.1, h⟩, hf, hR ⟨h, hm.2⟩]

/-- Two configurations with the same root split `m₀` agreeing on both sides of `m₀` are equal. -/
private theorem eq_of_splitsAt {m₀ : ℕ} {w : W} {c c' : SliceCfg W a b} (hab : a ≤ b)
    (hc : c.SplitsAt m₀ w) (hc' : c'.SplitsAt m₀ w) (hL : c.Agrees c'.l c'.r c'.Wint c'.Wleaf a m₀)
    (hR : c.Agrees c'.l c'.r c'.Wint c'.Wleaf (m₀ + 1) b) : c = c' := by
  refine eq_of_agrees hab ⟨eqOn_Ico_of_split (hc.root.1.trans hc'.root.1.symm) hL.l hR.l,
    eqOn_Ico_of_split (hc.root.2.1.trans hc'.root.2.1.symm) hL.r hR.r, eqOn_Ico_of_split
    (hc.root.2.2.trans hc'.root.2.2.symm) hL.wint hR.wint, fun i hi => ?_⟩
  rcases le_or_gt i m₀ with h | h
  exacts [hL.wleaf ⟨hi.1, h⟩, hR.wleaf ⟨h, hi.2⟩]

/-- The function equal to `f` below `m₀`, to `x` at `m₀` and to `g` above `m₀`. -/
private def pieceAt {α : Type*} (m₀ : ℕ) (f : ℕ → α) (x : α) (g : ℕ → α) (m : ℕ) : α :=
  if m < m₀ then f m else if m = m₀ then x else g m

omit [Nonempty W] in
private theorem pieceAt_of_lt {α : Type*} {m₀ m : ℕ} {f g : ℕ → α} {x : α} (h : m < m₀) :
    pieceAt m₀ f x g m = f m := ite_eq_left h

omit [Nonempty W] in
private theorem pieceAt_self {α : Type*} {m₀ : ℕ} {f g : ℕ → α} {x : α} :
    pieceAt m₀ f x g m₀ = x := by simp [pieceAt]

omit [Nonempty W] in
private theorem pieceAt_of_le {α : Type*} {m₀ m : ℕ} {f g : ℕ → α} (h : m ≤ m₀) :
    pieceAt m₀ f (f m₀) g m = f m := by
  rcases h.lt_or_eq with h | rfl
  exacts [pieceAt_of_lt h, pieceAt_self]

omit [Nonempty W] in
private theorem pieceAt_of_gt {α : Type*} {m₀ m : ℕ} {f g : ℕ → α} {x : α} (h : m₀ < m) :
    pieceAt m₀ f x g m = g m := by
  simp [pieceAt, h.not_gt, h.ne']

/-- Glue configurations on `[a, m₀]` and `[m₀ + 1, b]` under a root split `m₀` labelled `w`. -/
private noncomputable def glue (m₀ : ℕ) (w : W) (cL : SliceCfg W a m₀)
    (cR : SliceCfg W (m₀ + 1) b) : SliceCfg W a b :=
  ofFun a b (pieceAt m₀ cL.l a cR.l) (pieceAt m₀ cL.r b cR.r) (pieceAt m₀ cL.Wint w cR.Wint)
    (pieceAt m₀ cL.Wleaf (cL.Wleaf m₀) cR.Wleaf)

/-- A glued configuration is split at `m₀` and agrees with its two halves on their intervals. -/
private theorem glue_spec {m₀ : ℕ} (w : W) (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b)
    (hm₀ : m₀ ∈ Set.Ico a b) :
    (glue m₀ w cL cR).SplitsAt m₀ w ∧
      (glue m₀ w cL cR).Agrees cL.l cL.r cL.Wint cL.Wleaf a m₀ ∧
      (glue m₀ w cL cR).Agrees cR.l cR.r cR.Wint cR.Wleaf (m₀ + 1) b := by
  obtain ⟨h1, h2⟩ := hm₀
  have hA : (glue m₀ w cL cR).Agrees _ _ _ _ a b := agrees_ofFun fun m hm => by
    rcases lt_trichotomy m m₀ with h | rfl | h
    · have := cL.l_r_mem ⟨hm.1, h⟩
      simp only [pieceAt_of_lt h, Set.mem_Icc] at this ⊢
      omega
    · simp only [pieceAt_self, Set.mem_Icc]
      omega
    · have := cR.l_r_mem ⟨h, hm.2⟩
      simp only [pieceAt_of_gt h, Set.mem_Icc] at this ⊢
      omega
  refine ⟨⟨⟨(hA.l ⟨h1, h2⟩).trans pieceAt_self, (hA.r ⟨h1, h2⟩).trans pieceAt_self,
      (hA.wint ⟨h1, h2⟩).trans pieceAt_self⟩, fun m h₁ h₂ => ?_, fun m h₁ h₂ => ?_⟩,
    ⟨fun m hm => (hA.l ⟨hm.1, hm.2.trans h2⟩).trans (pieceAt_of_lt hm.2),
      fun m hm => (hA.r ⟨hm.1, hm.2.trans h2⟩).trans (pieceAt_of_lt hm.2),
      fun m hm => (hA.wint ⟨hm.1, hm.2.trans h2⟩).trans (pieceAt_of_lt hm.2),
      fun i hi => (hA.wleaf ⟨hi.1, hi.2.trans h2.le⟩).trans (pieceAt_of_le hi.2)⟩,
    ⟨fun m hm => (hA.l ⟨(h1.trans_lt hm.1).le, hm.2⟩).trans (pieceAt_of_gt hm.1),
      fun m hm => (hA.r ⟨(h1.trans_lt hm.1).le, hm.2⟩).trans (pieceAt_of_gt hm.1),
      fun m hm => (hA.wint ⟨(h1.trans_lt hm.1).le, hm.2⟩).trans (pieceAt_of_gt hm.1),
      fun i hi => (hA.wleaf ⟨(h1.trans_lt hi.1).le, hi.2⟩).trans (pieceAt_of_gt hi.1)⟩⟩
  · rw [hA.l ⟨h₁, h₂.trans h2⟩, hA.r ⟨h₁, h₂.trans h2⟩, pieceAt_of_lt h₂, pieceAt_of_lt h₂]
    exact ⟨(cL.l_r_mem ⟨h₁, h₂⟩).1.2, (cL.l_r_mem ⟨h₁, h₂⟩).2.2⟩
  · rw [hA.l ⟨(h1.trans_lt h₁).le, h₂⟩, hA.r ⟨(h1.trans_lt h₁).le, h₂⟩, pieceAt_of_gt h₁,
      pieceAt_of_gt h₁]
    exact ⟨(cR.l_r_mem ⟨h₁, h₂⟩).1.1, (cR.l_r_mem ⟨h₁, h₂⟩).2.1⟩

variable [Fintype W] [DecidableEq W] {P : Type*} [CommRing P] [Algebra K P]
  (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)

/-- Summing `intervalTreeWeight` over configurations on `[a, b]` with root `w` at `m₀` equals the
bilinear sum over pairs of child configurations on `[a, m₀]` and `[m₀ + 1, b]`: nonzero
contributions come from configurations satisfying `SplitsAt m₀ w`, which `glue` puts in bijection
with child pairs. -/
private theorem sum_rootAt_eq {m₀ : ℕ} (w : W) (hm₀ : m₀ ∈ Ico a b) :
    (∑ c : SliceCfg W a b, if c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w then
      intervalTreeWeight H β c.l c.r c.Wint c.Wleaf a b else 0) =
    ∑ p : SliceCfg W a m₀ × SliceCfg W (m₀ + 1) b, ∑ u : W, ∑ v : W,
      algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) * p.1.weight H β u * p.2.weight H β v := by
  classical
  obtain ⟨h1, h2⟩ := mem_Ico.1 hm₀
  -- Only configurations split at `m₀` contribute.
  rw [← Finset.sum_filter_of_ne (p := (·.SplitsAt m₀ w)) fun c _ hc => ?_]
  · refine (Finset.sum_nbij' (fun p => glue m₀ w p.1 p.2)
      (fun c => (ofFun a m₀ c.l c.r c.Wint c.Wleaf, ofFun (m₀ + 1) b c.l c.r c.Wint c.Wleaf))
      (fun p _ => mem_filter.2 ⟨mem_univ _, (glue_spec w p.1 p.2 ⟨h1, h2⟩).1⟩)
      (fun _ _ => mem_univ _) (fun p _ => ?_) (fun c hc => ?_) (fun p _ => ?_)).symm
    · obtain ⟨hg, hL, hR⟩ := glue_spec w p.1 p.2 ⟨h1, h2⟩
      exact Prod.ext (eq_of_agrees h1 ((agrees_ofFun_left hg h2).trans hL))
        (eq_of_agrees h2 ((agrees_ofFun_right hg h1).trans hR))
    · have hc := (mem_filter.1 hc).2
      obtain ⟨hg, hL, hR⟩ := glue_spec w (ofFun a m₀ c.l c.r c.Wint c.Wleaf)
        (ofFun (m₀ + 1) b c.l c.r c.Wint c.Wleaf) ⟨h1, h2⟩
      exact eq_of_splitsAt (h1.trans h2.le) hg hc (hL.trans (agrees_ofFun_left hc h2))
        (hR.trans (agrees_ofFun_right hc h1))
    · obtain ⟨hg, hL, hR⟩ := glue_spec w p.1 p.2 ⟨h1, h2⟩
      simp only [hg.root, and_self, ↓reduceIte,
        intervalTreeWeight_eq_sum_of_root H β hm₀ hg.root.1 hg.root.2.1 hg.root.2.2,
        weight_eq_of_agrees H β _ h1 hL.symm, weight_eq_of_agrees H β _ h2 hR.symm]
  · split_ifs at hc with hroot
    · obtain ⟨hL, hR⟩ := splits_of_intervalTreeWeight_ne_zero H β hc hm₀ hroot.1 hroot.2.1
      exact ⟨hroot, hL, hR⟩
    · exact absurd rfl hc

end SliceCfg

/-- Main interval-parse-tree sum identity: summing `c.weight H β w` over all `c : SliceCfg W a b`
equals `H w (b - a + 1)`. -/
theorem sum_sliceCfg_eq_homog {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {P : Type*} [CommRing P] [Algebra K P]
    (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)
    (hrec : ∀ (w : W) {d : ℕ}, 2 ≤ d →
      H w d = ∑ k ∈ Finset.Ico 1 d, ∑ u : W, ∑ v : W,
        algebraMap K P (β w d k u v) * H u k * H v (d - k))
    {a b : ℕ} (hab : a ≤ b) (w : W) :
    (∑ c : SliceCfg W a b, c.weight H β w) = H w (b - a + 1) := by
  classical
  induction hlen : b - a using Nat.strongRecOn generalizing a b w with | ind len ih => ?_
  subst hlen
  have hweight (c : SliceCfg W a b) (u : W) := SliceCfg.weight_eq_of_agrees H β u hab
    (c := c) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases hab.eq_or_lt with rfl | hab'
  · -- A single leaf: only the configuration whose leaf is labelled `w` contributes.
    let c₀ : SliceCfg W a a := .ofFun a a id id (fun _ => w) fun _ => w
    have hc₀ : c₀.Wleaf a = w := (SliceCfg.agrees_ofFun fun _ hm => absurd hm.2 hm.1.not_gt).wleaf
      ⟨le_rfl, le_rfl⟩
    have hT (c : SliceCfg W a a) : intervalTreeWeight H β c.l c.r c.Wint c.Wleaf a a =
        H (c.Wleaf a) 1 := by
      rw [intervalTreeWeight, ite_eq_left fun m h1 h2 => absurd h2 h1.not_gt]
      simp
    rw [Nat.sub_self, Finset.sum_eq_single c₀ (fun c _ hc => ?_) (by simp)]
    · simp [hweight, hT, intervalRootInd_self, hc₀]
    · have hne : c.Wleaf a ≠ w := fun h => hc <| SliceCfg.eq_of_agrees le_rfl
        ⟨fun _ hm => absurd hm.2 hm.1.not_gt, fun _ hm => absurd hm.2 hm.1.not_gt,
          fun _ hm => absurd hm.2 hm.1.not_gt, fun i hi => by
            rw [le_antisymm hi.2 hi.1, h, hc₀]⟩
      simp [hweight, intervalRootInd_self, hne]
  -- Expand the root indicator over the root split `m₀`, then split the configuration there.
  calc ∑ c : SliceCfg W a b, c.weight H β w
      = ∑ m₀ ∈ Ico a b, ∑ c : SliceCfg W a b,
          if c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w then
            intervalTreeWeight H β c.l c.r c.Wint c.Wleaf a b else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hweight, intervalRootInd_of_ne _ _ _ _ hab'.ne, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m₀ _ => by split_ifs <;> simp
    _ = ∑ m₀ ∈ Ico a b, ∑ u : W, ∑ v : W,
          algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) * H u (m₀ - a + 1) * H v (b - m₀) := by
        refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
        obtain ⟨h1, h2⟩ := mem_Ico.1 hm₀
        rw [SliceCfg.sum_rootAt_eq H β w hm₀, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
          ih (m₀ - a) (by omega) h1 u rfl, ih (b - (m₀ + 1)) (by omega) h2 v rfl,
          show b - (m₀ + 1) + 1 = b - m₀ by omega]
    _ = H w (b - a + 1) := by
        rw [hrec w (by omega)]
        refine Finset.sum_nbij' (· - a + 1) (· + a - 1) ?_ ?_ ?_ ?_ ?_ <;>
          intro m hm <;> simp only [mem_Ico] at hm ⊢ <;> try omega
        rw [show b - a + 1 - (m - a + 1) = b - m by omega]

end ParseTreeSlice

end Cslib.Circuits.Arithmetic
