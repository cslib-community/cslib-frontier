/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the reveal inequality

A revealed pair of independently tagged bits shares only a single random tag
with the probe. This allows a reverse fourth-moment bound with an error depending
only on the fluctuations of the function of the revealed pair.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

/-- A bit revealed together with its position in a group of four bits. -/
abbrev Tag := Fin 4 × Bool

/-- A tagged bit from each of two groups. -/
abbrev Reveal := Bool → Tag

/-- One of the two groups, and its tagged bit. -/
abbrev Probe := Bool × Tag

private theorem reveal_pair (h : Tag → Tag → ℝ) :
    (𝔼 u : Reveal, h (u false) (u true)) = 𝔼 x, 𝔼 y, h x y := by
  rw [← Fintype.expect_prod_type (fun p : Tag × Tag => h p.1 p.2)]
  exact Fintype.expect_equiv (Equiv.boolArrowEquivProd Tag) _ _ (fun _ => rfl)

private theorem probe_mean (g : Probe → ℝ) :
    (𝔼 u : Reveal, 𝔼 b : Bool, g (b, u b)) = 𝔼 v, g v := by
  simp only [Fintype.expect_prod_type g, Fintype.expect_bool, ← expect_div, expect_add_distrib]
  rw [reveal_pair (fun x _ => g (false, x)), reveal_pair (fun _ y => g (true, y))]
  simp only [Fintype.expect_const]

private theorem probe_contraction (y : Probe → ℝ) (hy : (𝔼 v, y v) = 0) :
    2 * (𝔼 u : Reveal, (𝔼 b : Bool, y (b, u b)) ^ 2) ≤ 𝔼 v, (y v) ^ 2 := by
  have he : (𝔼 x, y (false, x)) + (𝔼 x, y (true, x)) = 0 := by
    rw [Fintype.expect_prod_type, Fintype.expect_bool] at hy
    linarith
  have hc : (𝔼 u : Reveal, y (false, u false) * y (true, u true)) ≤ 0 := by
    rw [reveal_pair (fun x z => y (false, x) * y (true, z))]
    simp only [← mul_expect, ← expect_mul]
    rw [show (𝔼 x, y (true, x)) = -(𝔼 x, y (false, x)) by linarith]
    nlinarith only [sq_nonneg (𝔼 x, y (false, x))]
  rw [← probe_mean (fun v => y v ^ 2)]
  calc
    _ = (𝔼 u : Reveal, 𝔼 b : Bool, y (b, u b) ^ 2) +
        (𝔼 u : Reveal, y (false, u false) * y (true, u true)) := by
      rw [mul_expect, ← expect_add_distrib]
      refine expect_congr rfl fun u _ => ?_
      rw [Fintype.expect_bool, Fintype.expect_bool]
      ring
    _ ≤ _ := add_le_of_nonpos_right hc

private theorem probe_quadratic (x : Reveal → ℝ) (y : Probe → ℝ)
    (hy : (𝔼 v, y v) = 0) :
    0 ≤ 𝔼 u : Reveal, 𝔼 b : Bool, ((15 / 2 : ℝ) * (x u + y (b, u b)) ^ 2 -
        (21 / 10 : ℝ) * ((x u) ^ 2 + y (b, u b) ^ 2)) := by
  let m (u : Reveal) := 𝔼 b : Bool, y (b, u b)
  have hq (u : Reveal) :
      (𝔼 b : Bool, ((15 / 2 : ℝ) * (x u + y (b, u b)) ^ 2 -
        (21 / 10 : ℝ) * ((x u) ^ 2 + y (b, u b) ^ 2))) =
        27 / 5 * (x u) ^ 2 + 15 * x u * m u + 27 / 5 * (𝔼 b, y (b, u b) ^ 2) := by
    simp only [m, Fintype.expect_bool]
    ring
  simp only [hq, expect_add_distrib, ← mul_expect, probe_mean (fun v => y v ^ 2)]
  have hs : 0 ≤ 𝔼 u, (5 * x u + 7 * m u) ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hid : (𝔼 u, (5 * x u + 7 * m u) ^ 2) =
      25 * (𝔼 u, x u ^ 2) + 14 / 3 * (𝔼 u, 15 * x u * m u) + 49 * (𝔼 u, m u ^ 2) := by
    simp only [mul_expect, ← expect_add_distrib]
    exact expect_congr rfl fun _ _ => by ring
  rw [hid] at hs
  have hm : 2 * (𝔼 u, m u ^ 2) ≤ 𝔼 v, (y v) ^ 2 := probe_contraction y hy
  linarith only [hs, hm, show 0 ≤ 𝔼 u, x u ^ 2 from expect_nonneg fun _ _ => sq_nonneg _,
    show 0 ≤ 𝔼 v, y v ^ 2 from expect_nonneg fun _ _ => sq_nonneg _]

private theorem fourth_lower (p t : ℝ) (hp : 0 ≤ p) (ht : -p / 8 ≤ t) :
    p ^ 4 + 4 * p ^ 3 * t + 11 / 2 * p ^ 2 * t ^ 2 ≤ (p + t) ^ 4 := by
  have h := mul_nonneg (show 0 ≤ p / 2 + 4 * t by linarith)
    (mul_nonneg hp (sq_nonneg t))
  linarith only [h, show 0 ≤ t ^ 4 by positivity]

private theorem small_fluctuations {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a / 256) (hy : |y| ≤ b / 256) :
    (a * b) ^ 4 + 4 * (a * b) ^ 3 * (b * x + a * y) +
      (a * b) ^ 2 * (15 / 2 * (b * x + a * y) ^ 2 -
        21 / 10 * ((b * x) ^ 2 + (a * y) ^ 2)) ≤
      (a + x) ^ 4 * (b + y) ^ 4 := by
  have hx₀ : -a / 256 ≤ x := by linarith [(abs_le.mp hx).1]
  have hy₀ : -b / 256 ≤ y := by linarith [(abs_le.mp hy).1]
  have ht : -(a * b) / 8 ≤ b * x + a * y + x * y := by
    have h := mul_nonneg (show 0 ≤ x + a / 256 by linarith)
      (show 0 ≤ y + b / 256 by linarith)
    linarith only [h, mul_le_mul_of_nonneg_left hx₀ hb,
      mul_le_mul_of_nonneg_left hy₀ ha, mul_nonneg ha hb]
  have hq : (b * x + a * y) ^ 2 - 1 / 100 * ((b * x) ^ 2 + (a * y) ^ 2) ≤
      (b * x + a * y + x * y) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hx₀ (show 0 ≤ a * y ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hy₀ (show 0 ≤ b * x ^ 2 by positivity),
      sq_nonneg (b * x), sq_nonneg (a * y), sq_nonneg (x * y)]
  rw [← mul_pow, show (a + x) * (b + y) = a * b + (b * x + a * y + x * y) by ring]
  apply le_trans _ (fourth_lower _ _ (mul_nonneg ha hb) ht)
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (a * b)),
    sq_nonneg (a * b * (b * x)), sq_nonneg (a * b * (a * y))]

private theorem local_step (f : Reveal → ℝ) (g : Probe → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : (𝔼 u, f u) = a) (hgb : (𝔼 v, g v) = b)
    (hf : ∀ u, |f u - a| ≤ a / 256) (hg : ∀ v, |g v - b| ≤ b / 256) :
    a ^ 4 * b ^ 4 ≤ 𝔼 u : Reveal, 𝔼 i : Bool, f u ^ 4 * g (i, u i) ^ 4 := by
  let x (u : Reveal) := b * (f u - a)
  let y (v : Probe) := a * (g v - b)
  have hxm : (𝔼 u, x u) = 0 := by
    simp only [x, ← mul_expect, expect_sub_distrib, Fintype.expect_const, hfa, sub_self, mul_zero]
  have hym : (𝔼 v, y v) = 0 := by
    simp only [y, ← mul_expect, expect_sub_distrib, Fintype.expect_const, hgb, sub_self, mul_zero]
  let q (u : Reveal) (i : Bool) :=
    15 / 2 * (x u + y (i, u i)) ^ 2 - 21 / 10 * ((x u) ^ 2 + y (i, u i) ^ 2)
  have hz : (𝔼 u, 𝔼 i, (x u + y (i, u i))) = 0 := by
    simp only [expect_add_distrib, Fintype.expect_const, probe_mean y, hxm, hym, add_zero]
  calc
    _ ≤ (a * b) ^ 4 + 4 * (a * b) ^ 3 * (𝔼 u, 𝔼 i, (x u + y (i, u i))) +
        (a * b) ^ 2 * (𝔼 u, 𝔼 i, q u i) := by
      rw [hz, mul_zero, add_zero, mul_pow]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (probe_quadratic x y hym))
    _ = 𝔼 u, 𝔼 i, ((a * b) ^ 4 + 4 * (a * b) ^ 3 * (x u + y (i, u i)) +
        (a * b) ^ 2 * q u i) := by
      simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ _ := by
      refine expect_le_expect fun u _ => expect_le_expect fun i _ => ?_
      have h := small_fluctuations ha hb (hf u) (hg (i, u i))
      rw [add_sub_cancel, add_sub_cancel] at h
      exact h

private theorem atom_le_expect {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ Fintype.card ι * (𝔼 j, f j) := by
  let : Nonempty ι := ⟨i⟩
  rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (fun j _ => hf j) (mem_univ _)

private theorem probe_fourth {g : Probe → ℝ} {b : ℝ} (hb : 0 ≤ b) (hgb : (𝔼 v, g v) = b)
    {v : Probe} (hv : b / 256 < |g v - b|) :
    ((1 + 1 / 1048576) * b ^ 2) ^ 2 ≤ 𝔼 t, g t ^ 4 := by
  have h := atom_le_expect (fun t => (g t - b) ^ 2) (fun _ => sq_nonneg _) v
  have he : (𝔼 t, (g t - b) ^ 2) = (𝔼 t, g t ^ 2) - b ^ 2 := by
    simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
      Fintype.expect_const, hgb]
    ring
  have hv' : (b / 256) ^ 2 ≤ (g v - b) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity)]
    exact hv.le
  rw [he, show Fintype.card Probe = 16 by decide, Nat.cast_ofNat] at h
  calc
    _ ≤ (𝔼 t, g t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h, hv']) _
    _ ≤ _ := by
      refine le_trans (sq_expect_le_expect_sq univ (fun t => g t ^ 2)) ?_
      exact expect_le_expect fun _ _ => le_of_eq (pow_mul _ 2 2).symm

private theorem probe_large {f : Reveal → ℝ} {g : Probe → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hgb : (𝔼 v, g v) = b)
    (hf : ∀ u, |f u - a| ≤ a / 2 ^ 32)
    {v : Probe} (hv : b / 256 < |g v - b|) :
    a ^ 4 * b ^ 4 ≤ 𝔼 u : Reveal, 𝔼 i : Bool, f u ^ 4 * g (i, u i) ^ 4 := by
  let r : ℝ := 1 - 1 / 2 ^ 32
  have hr : 0 ≤ r := by norm_num [r]
  calc
    _ ≤ (r * a) ^ 4 * ((1 + 1 / 1048576) * b ^ 2) ^ 2 := by
      rw [show (r * a) ^ 4 * ((1 + 1 / 1048576) * b ^ 2) ^ 2 =
        (r ^ 4 * (1 + 1 / 1048576) ^ 2) * (a ^ 4 * b ^ 4) by ring]
      exact le_mul_of_one_le_left (by positivity) (by norm_num [r])
    _ ≤ (r * a) ^ 4 * (𝔼 t, g t ^ 4) :=
      mul_le_mul_of_nonneg_left (probe_fourth hb hgb hv) (by positivity)
    _ ≤ _ := by
      rw [← probe_mean (fun t => g t ^ 4)]
      simp only [mul_expect]
      refine expect_le_expect fun u _ => expect_le_expect fun i _ => ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      dsimp [r]
      linarith only [(abs_le.mp (hf u)).1]

/-- One step of the one-sided hitting estimate. A shared random tag gives a
fourth-moment lower bound with a loss only on the side seeing both tags. -/
theorem tag_step (f : Reveal → ℝ) (g : Probe → ℝ)
    (hf : ∀ u, f u ∈ Set.Icc 0 1) (hg : ∀ v, g v ∈ Set.Icc 0 1) :
    (𝔼 u, f u) ^ 4 * (𝔼 v, g v) ^ 4 ≤
      (𝔼 u : Reveal, 𝔼 i : Bool, f u ^ 4 * g (i, u i) ^ 4) +
        (2 : ℝ) ^ 256 * (𝔼 u, (f u - 𝔼 w, f w) ^ 4) := by
  let a := 𝔼 u, f u
  let b := 𝔼 v, g v
  have ha : 0 ≤ a := expect_nonneg fun u _ => (hf u).1
  have hb : 0 ≤ b := expect_nonneg fun v _ => (hg v).1
  by_cases h : ∀ u, |f u - a| ≤ a / 2 ^ 32
  · apply le_add_of_le_of_nonneg _
      (mul_nonneg (by positivity) (expect_nonneg fun _ _ => by positivity))
    by_cases hg' : ∀ v, |g v - b| ≤ b / 256
    · exact local_step f g ha hb rfl rfl (fun u => by linarith only [ha, h u]) hg'
    · push Not at hg'
      obtain ⟨v, hv⟩ := hg'
      exact probe_large ha hb rfl h hv
  · push Not at h
    obtain ⟨u, hu⟩ := h
    apply le_add_of_nonneg_of_le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => by positivity)
    have h₁ : b ≤ 1 := expect_le univ_nonempty fun v _ => (hg v).2
    have h₂ := atom_le_expect (fun t => (f t - a) ^ 4) (fun _ => by positivity) u
    rw [show Fintype.card Reveal = 64 by decide, Nat.cast_ofNat] at h₂
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ a / 2 ^ 32) hu.le 4
    rw [Even.pow_abs (show Even 4 from ⟨2, rfl⟩)] at h₃
    calc
      _ ≤ a ^ 4 * 1 ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h₁ _) (by positivity)
      _ ≤ _ := by
        change _ ≤ _ * (𝔼 t, (f t - a) ^ 4)
        linarith only [h₂, h₃, show 0 ≤ (f u - a) ^ 4 by positivity]

end Cslib.Communication.Lifting
