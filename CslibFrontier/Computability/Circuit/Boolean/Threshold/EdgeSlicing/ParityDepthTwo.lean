/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.EdgeSlicing.Main
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Depth-two threshold circuits for parity need `≈ n² / log n` input wires

Prototype. A depth-two threshold circuit on `{±1}^n` with arbitrary real weights: bottom gates
`g(x) = [θ_g ≤ ∑_k w_{gk} x_k]`, and an output gate `[θ₀ ≤ ∑_k β_k x_k + ∑_g γ_g g(x)]` that may
also read the inputs directly (skip wires). If the output flips with every input bit (it computes
parity or its negation), then for every input `i` the `2 · deg(i)` hyperplanes obtained from the
gates reading `i` slice every edge of `{±1}^{n-1}` (Paturi–Saks, Lemma 1; Zhou–Li 2612.00239,
Lemma 5.1). With the edge-slicing bound of `Main.lean`:
`(N + 1) · N ≤ 2 · (20 ⌊log₃ N⌋ + 8) · W_in` for `n = N + 1` inputs.
-/

@[expose] public section

namespace Cslib.EdgeSlicing

open Finset Cslib.BitString

/-- Depth-two real-weight threshold circuit with skip wires, `n` inputs and `M` bottom gates. -/
structure D2 (n M : ℕ) where
  /-- Bottom weights. -/
  w : Fin M → Fin n → ℝ
  /-- Bottom thresholds. -/
  θ : Fin M → ℝ
  /-- Skip wires from the inputs to the output. -/
  β : Fin n → ℝ
  /-- Output weights on the bottom gates. -/
  γ : Fin M → ℝ
  /-- Output threshold. -/
  θ₀ : ℝ

namespace D2

variable {n M : ℕ} (C : D2 n M)

/-- Weighted sum of a bottom gate. -/
noncomputable def act (g : Fin M) (x : Fin n → Bool) : ℝ := ∑ k, C.w g k * signVal (x k)

/-- Value of a bottom gate. -/
noncomputable def gate (g : Fin M) (x : Fin n → Bool) : Bool := decide (C.θ g ≤ C.act g x)

/-- Weighted sum of the output gate. -/
noncomputable def outSum (x : Fin n → Bool) : ℝ :=
  ∑ k, C.β k * signVal (x k) + ∑ g, C.γ g * (if C.gate g x then 1 else 0)

/-- Output. -/
noncomputable def out (x : Fin n → Bool) : Bool := decide (C.θ₀ ≤ C.outSum x)

/-- Gates reading input `i` (nonzero weight). -/
noncomputable def readers (i : Fin n) : Finset (Fin M) := univ.filter fun g => C.w g i ≠ 0

/-- Number of input wires. -/
noncomputable def inputWires : ℕ := ∑ i, #(C.readers i)

end D2

/-- A strict threshold: shifting `θ` down keeps every comparison and makes them strict. -/
theorem exists_strict_threshold {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) (θ : ℝ) :
    ∃ θ' : ℝ, ∀ x, (θ ≤ f x → θ' < f x) ∧ (f x < θ → f x < θ') := by
  classical
  have := Fintype.ofFinite α
  set h : α → ℝ := fun x => if f x < θ then θ - f x else 1
  have hpos : ∀ x, 0 < h x := by
    intro x; simp only [h]; split_ifs with hx
    · linarith
    · exact one_pos
  set δ := univ.inf' univ_nonempty h
  have hδ : 0 < δ := (lt_inf'_iff univ_nonempty).mpr fun x _ => hpos x
  refine ⟨θ - δ / 2, fun x => ⟨fun hx => by linarith, fun hx => ?_⟩⟩
  have h1 : δ ≤ h x := inf'_le _ (mem_univ x)
  have h2 : h x = θ - f x := by simp [h, hx]
  linarith

theorem insertNth_flip {N : ℕ} (i : Fin (N + 1)) (v : Bool) (y : Fin N → Bool) (j : Fin N) :
    Fin.insertNth i v (flip j y) = flip (i.succAbove j) (Fin.insertNth i v y) := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨l, rfl⟩
  · rw [hk, Fin.insertNth_apply_same, flip_apply_ne (Fin.succAbove_ne i j).symm,
      Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    by_cases hl : l = j
    · subst hl; simp [Fin.insertNth_apply_succAbove]
    · rw [flip_apply_ne hl, flip_apply_ne (fun h => hl (Fin.succAbove_right_injective h)),
        Fin.insertNth_apply_succAbove]

theorem insertNth_not {N : ℕ} (i : Fin (N + 1)) (v : Bool) (y : Fin N → Bool) :
    Fin.insertNth i (!v) y = flip i (Fin.insertNth i v y) := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨l, rfl⟩
  · rw [hk]; simp [Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, flip_apply_ne (Fin.succAbove_ne i l),
      Fin.insertNth_apply_succAbove]

namespace D2

variable {N M : ℕ} (C : D2 (N + 1) M)

theorem act_insertNth (g : Fin M) (i : Fin (N + 1)) (v : Bool) (y : Fin N → Bool) :
    C.act g (Fin.insertNth i v y)
      = C.w g i * signVal v + ∑ l, C.w g (i.succAbove l) * signVal (y l) := by
  unfold act
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  congr 1
  exact sum_congr rfl fun l _ => by rw [Fin.insertNth_apply_succAbove]

theorem gate_indep {g : Fin M} {i : Fin (N + 1)} (hg : C.w g i = 0) (y : Fin N → Bool) :
    C.gate g (Fin.insertNth i true y) = C.gate g (Fin.insertNth i false y) := by
  unfold gate; rw [act_insertNth, act_insertNth, hg]; simp

/-- **Paturi–Saks, Lemma 1**: if the output flips with every input bit, the hyperplanes of the
gates reading input `i` (two parallel ones per gate) slice every edge of `{±1}^N`. Hence
`N ≤ (20 ⌊log₃ N⌋ + 8) · 2 deg(i)`. -/
theorem le_readers (hC : ∀ x k, C.out (flip k x) = !C.out x) (i : Fin (N + 1)) :
    N ≤ (20 * Nat.log 3 N + 8) * (2 * #(C.readers i)) := by
  classical
  -- strict thresholds
  have hθ : ∀ g, ∃ θ' : ℝ, ∀ x, (C.θ g ≤ C.act g x → θ' < C.act g x) ∧
      (C.act g x < C.θ g → C.act g x < θ') := fun g => exists_strict_threshold _ _
  choose θ' hθ' using hθ
  -- rows: readers × sign
  set G := {g // g ∈ C.readers i}
  set e := Fintype.equivFin (G × Bool)
  set m := Fintype.card (G × Bool)
  have hm : m = 2 * #(C.readers i) := by
    simp only [m, Fintype.card_prod, Fintype.card_bool, G, Fintype.card_coe]; ring
  let b' : Fin m → ℝ := fun r => C.w (e.symm r).1.val i * signVal (e.symm r).2 - θ' (e.symm r).1.val
  let a' : Fin m → Fin N → ℝ := fun r l => C.w (e.symm r).1.val (i.succAbove l)
  have hL : ∀ r y, L b' a' r y = C.act (e.symm r).1.val (Fin.insertNth i (e.symm r).2 y)
      - θ' (e.symm r).1.val := by
    intro r y; unfold L aff; rw [act_insertNth]; simp only [b', a']; ring
  -- gate value ↔ sign of the hyperplane
  have hpos : ∀ g x, C.gate g x = true → 0 < C.act g x - θ' g := by
    intro g x h; have := (hθ' g x).1 (by simpa [gate] using h); linarith
  have hneg : ∀ g x, C.gate g x = false → C.act g x - θ' g < 0 := by
    intro g x h
    have : C.act g x < C.θ g := by simpa [gate] using h
    have := (hθ' g x).2 this; linarith
  have hS : Slices b' a' := by
    intro y j
    by_contra hno
    push Not at hno
    -- every reader keeps its value along the edge, for both values of bit i
    have hsame : ∀ g ∈ C.readers i, ∀ v,
        C.gate g (Fin.insertNth i v (flip j y)) = C.gate g (Fin.insertNth i v y) := by
      intro g hg v
      have h := hno (e ⟨⟨g, hg⟩, v⟩)
      rw [hL, hL] at h
      simp only [Equiv.symm_apply_apply] at h
      cases h1 : C.gate g (Fin.insertNth i v (flip j y)) <;>
        cases h2 : C.gate g (Fin.insertNth i v y) <;> try rfl
      · have := hneg _ _ h1; have := hpos _ _ h2; nlinarith
      · have := hpos _ _ h1; have := hneg _ _ h2; nlinarith
    set x : Fin (N + 1) → Bool := Fin.insertNth i true y
    set xm : Fin (N + 1) → Bool := Fin.insertNth i false y
    set x' : Fin (N + 1) → Bool := Fin.insertNth i true (flip j y)
    set xm' : Fin (N + 1) → Bool := Fin.insertNth i false (flip j y)
    have hxm : xm = flip i x := by simpa using insertNth_not i true y
    have hx' : x' = flip (i.succAbove j) x := insertNth_flip i true y j
    have hxm' : xm' = flip (i.succAbove j) xm := insertNth_flip i false y j
    -- the difference along the edge is the same for both values of bit i
    have hD : C.outSum x - C.outSum x' = C.outSum xm - C.outSum xm' := by
      unfold outSum
      have hβ : ∀ k, C.β k * signVal (x k) - C.β k * signVal (x' k)
          = C.β k * signVal (xm k) - C.β k * signVal (xm' k) := by
        intro k
        rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨l, rfl⟩
        · rw [hk]; simp [x, xm, x', xm', Fin.insertNth_apply_same]
        · simp only [x, xm, x', xm', Fin.insertNth_apply_succAbove]
      have hγ : ∀ g, C.γ g * (if C.gate g x then 1 else 0) - C.γ g * (if C.gate g x' then 1 else 0)
          = C.γ g * (if C.gate g xm then 1 else 0) - C.γ g * (if C.gate g xm' then 1 else 0) := by
        intro g
        by_cases hg : g ∈ C.readers i
        · rw [hsame g hg true, hsame g hg false]; ring
        · have hw : C.w g i = 0 := by simpa [readers] using hg
          rw [gate_indep C hw y, gate_indep C hw (flip j y)]
      have e1 : ∀ (f1 f2 g1 g2 : Fin (N + 1) → ℝ) (h1 h2 k1 k2 : Fin M → ℝ),
          (∀ k, f1 k - f2 k = g1 k - g2 k) → (∀ g, h1 g - h2 g = k1 g - k2 g) →
          (∑ k, f1 k + ∑ g, h1 g) - (∑ k, f2 k + ∑ g, h2 g)
            = (∑ k, g1 k + ∑ g, k1 g) - (∑ k, g2 k + ∑ g, k2 g) := by
        intro f1 f2 g1 g2 h1 h2 k1 k2 hf hh
        have a1 : ∑ k, f1 k - ∑ k, f2 k = ∑ k, g1 k - ∑ k, g2 k := by
          rw [← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => hf k
        have a2 : ∑ g, h1 g - ∑ g, h2 g = ∑ g, k1 g - ∑ g, k2 g := by
          rw [← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun g _ => hh g
        linarith
      exact e1 _ _ _ _ _ _ _ _ hβ hγ
    have o1 : C.out xm = !C.out x := by rw [hxm, hC]
    have o2 : C.out x' = !C.out x := by rw [hx', hC]
    have o3 : C.out xm' = C.out x := by rw [hxm', hC, o1, Bool.not_not]
    cases ho : C.out x
    · rw [ho] at o1 o2 o3
      simp only [out, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
        at ho o1 o2 o3
      linarith
    · rw [ho] at o1 o2 o3
      simp only [out, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
        at ho o1 o2 o3
      linarith
  have := slicing_bound hS
  rw [hm] at this
  exact this

/-- **Depth-two parity wire bound**: a depth-two real-weight threshold circuit with skip wires
whose output flips with every one of its `N + 1` input bits has
`(N + 1) · N ≤ 2 (20 ⌊log₃ N⌋ + 8) · W_in`, i.e. `W_in = Ω(n² / log n)`. -/
theorem inputWires_ge (hC : ∀ x k, C.out (flip k x) = !C.out x) :
    (N + 1) * N ≤ 2 * (20 * Nat.log 3 N + 8) * C.inputWires := by
  unfold inputWires
  rw [mul_sum]
  calc (N + 1) * N = ∑ _i : Fin (N + 1), N := by simp
    _ ≤ ∑ i, 2 * (20 * Nat.log 3 N + 8) * #(C.readers i) :=
        sum_le_sum fun i _ => (C.le_readers hC i).trans (le_of_eq (by ring))

end D2

end Cslib.EdgeSlicing
