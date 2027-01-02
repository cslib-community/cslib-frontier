/-
Copyright (c) 2026 Samuel Schlesinger, Evelyn Mitchell, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Evelyn Mitchell, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Order.Monotone.Basic

import Mathlib.Data.Nat.Find

/-!
# Stuttering equivalence on ω-sequences

Defines symmetric block-matching stuttering equivalence (`Cslib.ωSequence.StutterEquiv`) between
infinite sequences `Cslib.ωSequence σ` over an arbitrary state type `σ`, together with the block
index lemma `strictMono_block_of_zero` and structural closure properties (`refl`, `symm`,
`head_eq`, `exists_drop`, `map`).

Zero-`Complex` (`assert_not_exists Complex`) so both computable `LTL` stuttering invariance and
`TLA` stuttering invariance share a single definition.

## Main definitions

* `Cslib.ωSequence.StutterEquiv`: symmetric block-matching stuttering equivalence between infinite
  sequences over any state type `σ`.

## Main results

* `Cslib.ωSequence.strictMono_block_of_zero`: every index `k` lies in a block `[g m, g (m + 1))`
  for any strictly monotone `g : ℕ → ℕ` with `g 0 = 0`.
* `Cslib.ωSequence.StutterEquiv.refl`, `Cslib.ωSequence.StutterEquiv.symm`,
  `Cslib.ωSequence.StutterEquiv.head_eq`, `Cslib.ωSequence.StutterEquiv.exists_drop`,
  `Cslib.ωSequence.StutterEquiv.map`: basic structural properties of `StutterEquiv`.
-/

assert_not_exists Complex

public section

namespace Cslib.ωSequence

universe u v

/-- Symmetric block-matching stuttering equivalence between infinite sequences `w₁` and `w₂`. -/
@[expose] def StutterEquiv {σ : Type u} (w₁ w₂ : ωSequence σ) : Prop :=
  ∃ g₁ g₂ : ℕ → ℕ, StrictMono g₁ ∧ StrictMono g₂ ∧ g₁ 0 = 0 ∧ g₂ 0 = 0 ∧
    ∀ m k₁ k₂, g₁ m ≤ k₁ → k₁ < g₁ (m + 1) → g₂ m ≤ k₂ → k₂ < g₂ (m + 1) → w₁ k₁ = w₂ k₂

/-- Every index `k : ℕ` lies in some block `[g m, g (m + 1))` of a strictly monotone sequence
`g : ℕ → ℕ` starting at `g 0 = 0`. -/
theorem strictMono_block_of_zero {g : ℕ → ℕ} (hg : StrictMono g) (hg0 : g 0 = 0)
    (k : ℕ) : ∃ m : ℕ, g m ≤ k ∧ k < g (m + 1) := by
  classical
  have hge : ∀ m, m ≤ g m := fun m => Nat.rec (Nat.zero_le _)
    (fun m ih => by have := hg (Nat.lt_succ_self m); omega) m
  have hex : ∃ m, k < g (m + 1) := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hge (k + 1))⟩
  have hm : k < g (Nat.find hex + 1) := Nat.find_spec hex
  cases hm_eq : Nat.find hex with
  | zero =>
    rw [hm_eq] at hm
    exact ⟨0, by omega, hm⟩
  | succ m =>
    rw [hm_eq] at hm
    have hnot : ¬ k < g (m + 1) := Nat.find_min hex (by rw [hm_eq]; exact Nat.lt_succ_self m)
    exact ⟨m + 1, not_lt.mp hnot, hm⟩

/-- Reflexivity of `StutterEquiv`. -/
theorem StutterEquiv.refl {σ : Type u} (w : ωSequence σ) : StutterEquiv w w :=
  ⟨id, id, strictMono_id, strictMono_id, rfl, rfl, fun _ k₁ k₂ h1a h1b h2a h2b =>
    congrArg w (show k₁ = k₂ by simp only [id_eq] at h1a h1b h2a h2b; omega)⟩

/-- Symmetry of `StutterEquiv`. -/
theorem StutterEquiv.symm {σ : Type u} {w₁ w₂ : ωSequence σ} (h : StutterEquiv w₁ w₂) :
    StutterEquiv w₂ w₁ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  exact ⟨g₂, g₁, hg₂, hg₁, hg₂0, hg₁0, fun m k₂ k₁ h2a h2b h1a h1b =>
    (hmatch m k₁ k₂ h1a h1b h2a h2b).symm⟩

/-- Stuttering-equivalent sequences share the same initial element. -/
theorem StutterEquiv.head_eq {σ : Type u} {w₁ w₂ : ωSequence σ} (h : StutterEquiv w₁ w₂) :
    w₁ 0 = w₂ 0 := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  have h1 : 0 < g₁ 1 := by have := hg₁ Nat.zero_lt_one; omega
  have h2 : 0 < g₂ 1 := by have := hg₂ Nat.zero_lt_one; omega
  exact hmatch 0 0 0 (by omega) h1 (by omega) h2

private theorem shift_strictMono {g : ℕ → ℕ} (hg : StrictMono g) {m k : ℕ}
    (hk : k < g (m + 1)) :
    StrictMono fun r => if r = 0 then 0 else g (m + r) - k := by
  intro a b hab
  cases a with
  | zero =>
    have hb : b ≠ 0 := by omega
    simp only [ite_true, hb, ite_false]
    have : g (m + 1) ≤ g (m + b) := hg.monotone (by omega)
    omega
  | succ a =>
    have hb : b ≠ 0 := by omega
    simp only [Nat.succ_ne_zero, ite_false, hb]
    have hlt : g (m + (a + 1)) < g (m + b) := hg (by omega)
    have hle : k < g (m + (a + 1)) := lt_of_lt_of_le hk (hg.monotone (by omega))
    omega

/-- Any suffix of `w₁` matches some suffix of `w₂` under `StutterEquiv`. -/
theorem StutterEquiv.exists_drop {σ : Type u} {w₁ w₂ : ωSequence σ}
    (h : StutterEquiv w₁ w₂) (k₁ : ℕ) :
    ∃ k₂, StutterEquiv (w₁.drop k₁) (w₂.drop k₂) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  obtain ⟨m, hma, hmb⟩ := strictMono_block_of_zero hg₁ hg₁0 k₁
  refine ⟨g₂ m, fun r => if r = 0 then 0 else g₁ (m + r) - k₁,
    fun r => if r = 0 then 0 else g₂ (m + r) - g₂ m,
    shift_strictMono hg₁ hmb, shift_strictMono hg₂ (hg₂ (Nat.lt_succ_self m)), rfl, rfl, ?_⟩
  intro r j₁ j₂ h1a h1b h2a h2b
  simp only [ωSequence.get_drop]
  cases r with
  | zero =>
    simp only [Nat.zero_add, ite_true, one_ne_zero, ite_false] at h1a h1b h2a h2b
    have h2lt : g₂ m < g₂ (m + 1) := hg₂ (Nat.lt_succ_self m)
    exact hmatch m (k₁ + j₁) (g₂ m + j₂) (by omega) (by omega) (by omega) (by omega)
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false] at h1a h1b h2a h2b
    have hidx : m + (r + 1 + 1) = m + (r + 1) + 1 := by omega
    rw [hidx] at h1b h2b
    have hle1 : k₁ < g₁ (m + (r + 1)) := lt_of_lt_of_le hmb (hg₁.monotone (by omega))
    have hle1' : k₁ < g₁ (m + (r + 1) + 1) := lt_of_lt_of_le hmb (hg₁.monotone (by omega))
    have hle2 : g₂ m ≤ g₂ (m + (r + 1)) := hg₂.monotone (by omega)
    have hle2' : g₂ m ≤ g₂ (m + (r + 1) + 1) := hg₂.monotone (by omega)
    exact hmatch (m + (r + 1)) (k₁ + j₁) (g₂ m + j₂) (by omega) (by omega) (by omega) (by omega)

/-- Applying a function pointwise preserves stuttering equivalence. -/
theorem StutterEquiv.map {σ : Type u} {τ : Type v} (f : σ → τ) {w₁ w₂ : ωSequence σ}
    (h : StutterEquiv w₁ w₂) : StutterEquiv (w₁.map f) (w₂.map f) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  exact ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, fun m k₁ k₂ h1a h1b h2a h2b =>
    congrArg f (hmatch m k₁ k₂ h1a h1b h2a h2b)⟩

end Cslib.ωSequence
