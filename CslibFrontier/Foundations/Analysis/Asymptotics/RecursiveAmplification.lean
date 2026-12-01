/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Amplification of Sub-Multiplicative Inequalities

This module proves a general bootstrapping inequality that converts an additive-loss composition
lower bound `M(α_k(G)) ≥ √k M(G) / a - b k` together with a base lower bound
`M(α_k(G)) ≥ √k / c - d` into a multiplicative lower bound up to polylogarithmic factors in `n`.

## Main results

* `Cslib.recurse_nat`: sequence form on a monotone
  function `f : ℕ → ℝ` satisfying `f(k * m) ≥ √k f(m) / a - b k` and `f(k * m) ≥ √k / c - d`.
* `Cslib.recurse_lemma`: abstract domain form on a
  multiplicative family of operators `α : ℕ → A → A` and real-valued measure `M : A → ℝ`.
-/

public section

namespace Cslib

private def recurseExp (t : ℕ) : ℕ := 2 ^ t + 2 * t + 2

private lemma recurseExp_one : recurseExp 1 = 6 := by
  simp [recurseExp]

private lemma recurseExp_succ (t : ℕ) : recurseExp (t + 1) = 2 * recurseExp t - 2 * t := by
  simp only [recurseExp, pow_succ]
  omega

private lemma two_mul_le_recurseExp (t : ℕ) : 2 * t ≤ recurseExp t := by
  simp only [recurseExp]
  have : 0 ≤ 2 ^ t := Nat.zero_le _
  omega

private def recurseSeq (a t : ℕ) : ℕ := (2 * a) ^ recurseExp t

private lemma recurseSeq_one (a : ℕ) : recurseSeq a 1 = (2 * a) ^ 6 := by
  simp [recurseSeq, recurseExp_one]

private lemma recurseSeq_pos {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : 1 ≤ recurseSeq a t :=
  Nat.one_le_pow _ _ (by omega)

private lemma recurseSeq_step (a t : ℕ) :
    recurseSeq a (t + 1) = (2 * a) ^ (recurseExp t - 2 * t) * recurseSeq a t := by
  simp only [recurseSeq, ← pow_add]
  congr 1
  have h := two_mul_le_recurseExp t
  rw [recurseExp_succ]
  omega

/-- The factor `k_t = (2a)^(e_t - 2t)` with `c_{t+1} = k_t c_t` satisfies `k_t (2a)^{2t} = c_t`. -/
private lemma recurseSeq_factor (a t : ℕ) :
    (2 * a) ^ (recurseExp t - 2 * t) * (2 * a) ^ (2 * t) = recurseSeq a t := by
  rw [← pow_add, Nat.sub_add_cancel (two_mul_le_recurseExp t), recurseSeq]

private lemma recurseSeq_lt_succ {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    recurseSeq a t < recurseSeq a (t + 1) := by
  simp only [recurseSeq]
  refine Nat.pow_lt_pow_right (by omega) ?_
  simp only [recurseExp, pow_succ]
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

private lemma recurseSeq_strictMono {a : ℕ} (ha : 1 ≤ a) :
    StrictMono (recurseSeq a) :=
  strictMono_nat_of_lt_succ (recurseSeq_lt_succ ha)

private lemma two_pow_two_pow_le_recurseSeq {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    2 ^ (2 ^ t) ≤ recurseSeq a t := by
  calc
    2 ^ (2 ^ t) ≤ 2 ^ recurseExp t :=
      Nat.pow_le_pow_right (by norm_num) (by simp only [recurseExp]; omega)
    _ ≤ (2 * a) ^ recurseExp t := Nat.pow_le_pow_left (by omega) _

/-- One amplification step: if `g ≤ f m` and `2 a b √k ≤ g`, the additive loss `b k` in
`√k f(m) / a - b k ≤ f (k m)` costs at most half of the gain, so `√k g / (2a) ≤ f (k m)`. -/
private lemma recurse_half_step {f : ℕ → ℝ} {a b g : ℝ} {k m : ℕ} (ha : 0 < a)
    (hcomp : Real.sqrt k * f m / a - b * k ≤ f (k * m)) (hg : g ≤ f m)
    (hloss : 2 * a * b * Real.sqrt k ≤ g) :
    Real.sqrt k * g / (2 * a) ≤ f (k * m) := by
  have hk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have h1 : Real.sqrt k * g / a ≤ Real.sqrt k * f m / a := by gcongr
  have h2 : b * k ≤ Real.sqrt k * g / (2 * a) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      b * k * (2 * a) = Real.sqrt k * (2 * a * b * Real.sqrt k) := by
        linear_combination (-(2 * a * b)) * hk
      _ ≤ Real.sqrt k * g := by gcongr
  have h3 : Real.sqrt k * g / a = 2 * (Real.sqrt k * g / (2 * a)) := by field_simp
  linarith

/-- If `2 ^ 2 ^ t ≤ n`, then `x ^ t ≤ (log₂ n) ^ (2 log₂ x)` for every `x ≥ 1`. -/
private lemma pow_le_logb_rpow {x : ℝ} (hx : 1 ≤ x) {t n : ℕ} (h : 2 ^ 2 ^ t ≤ n) :
    x ^ t ≤ Real.logb 2 n ^ (2 * Real.logb 2 x) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.two_pow_pos _).trans_le h
  have h2t : (2 : ℝ) ^ t ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn,
      show ((2 : ℝ) ^ t) = (((2 ^ t : ℕ) : ℝ)) by push_cast; rfl, Real.rpow_natCast]
    exact_mod_cast h
  have hL : 1 ≤ Real.logb 2 n := (one_le_pow₀ (by norm_num)).trans h2t
  have htL : (t : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
    exact h2t
  calc
    x ^ t = x ^ (t : ℝ) := (Real.rpow_natCast _ t).symm
    _ ≤ x ^ (2 * Real.logb 2 (Real.logb 2 n)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith [Real.logb_nonneg one_lt_two hL])
    _ = Real.logb 2 n ^ (2 * Real.logb 2 x) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
      congr 1
      simp only [Real.logb]
      ring

/-- Sequence form of recursive amplification: given a monotone function `f : ℕ → ℝ` (representing
`k ↦ M(α_k(F))`) satisfying `f(k * m) ≥ √k / c - d` and `f(k * m) ≥ √k f(m) / a - b k` for all
`1 ≤ k ≤ n` and `1 ≤ m ≤ n`, we obtain the polylogarithmically-amplified lower bound for `f n`. -/
theorem recurse_nat {f : ℕ → ℝ} {n a b c : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → f i ≤ f j)
    (hbase : ∀ k m : ℕ, 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n →
      Real.sqrt k / (c : ℝ) - d ≤ f (k * m))
    (hcomp : ∀ k m : ℕ, 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n →
      Real.sqrt k * f m / (a : ℝ) - (b : ℝ) * k ≤ f (k * m)) :
    Real.sqrt n * f 1 /
        (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
          5 * (a : ℝ) * (Real.logb 2 n) ^ (2 * Real.logb 2 (2 * (a : ℝ)))) - d ≤ f n := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have ha_pos : (0 : ℝ) < a := by linarith
  have hpow_nonneg : 0 ≤ (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ))) :=
    Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)) _
  set D : ℝ := 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
    5 * (a : ℝ) * (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ)))
  have hD_ge_16 : 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 ≤ D :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) hpow_nonneg)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge_16
  -- Case 1: `f 1 < b * (2 * a)^4`; the base bound already suffices.
  by_cases hsmall : f 1 < (b : ℝ) * (2 * (a : ℝ)) ^ 4
  · have hfn : Real.sqrt n / (c : ℝ) - d ≤ f n := by
      simpa using hbase n 1 hn le_rfl le_rfl hn
    have : Real.sqrt n * f 1 / D ≤ Real.sqrt n / (c : ℝ) :=
      calc
        Real.sqrt n * f 1 / D ≤ Real.sqrt n * ((b : ℝ) * (2 * (a : ℝ)) ^ 4) / D := by gcongr
        _ ≤ Real.sqrt n * ((b : ℝ) * (2 * (a : ℝ)) ^ 4) /
              (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4) := by gcongr
        _ = Real.sqrt n / (c : ℝ) := by field_simp; ring
    linarith
  -- Case 2: `f 1 ≥ b * (2 * a)^4`.
  push Not at hsmall
  have hf1 : 0 ≤ f 1 := le_trans (by positivity) hsmall
  have h2ab : 2 * (a : ℝ) * (b : ℝ) ≤ f 1 := by
    have : 2 * (a : ℝ) ≤ (2 * (a : ℝ)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  -- It suffices to bound `f n` below by `√n f 1 / E` for some `0 < E ≤ D`.
  have hfin : ∀ E : ℝ, 0 < E → E ≤ D → Real.sqrt n * f 1 / E ≤ f n →
      Real.sqrt n * f 1 / D - d ≤ f n := fun E hE hED h => by
    have : Real.sqrt n * f 1 / D ≤ Real.sqrt n * f 1 / E := by gcongr
    linarith
  -- Small arguments `N ≤ c_1 = (2a)^6`: one step from `m = 1` gives `√N f 1 / (2a) ≤ f N`.
  have hsmallN : ∀ N : ℕ, 1 ≤ N → N ≤ n → N ≤ recurseSeq a 1 →
      Real.sqrt N * f 1 / (2 * a) ≤ f N := by
    intro N hN hNn hN1
    rw [recurseSeq_one] at hN1
    have hsq : Real.sqrt N ≤ (2 * (a : ℝ)) ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul]
      exact_mod_cast hN1
    simpa only [mul_one] using recurse_half_step ha_pos (hcomp N 1 hN hNn le_rfl hn) le_rfl
      (calc
        2 * (a : ℝ) * b * Real.sqrt N ≤ 2 * a * b * (2 * a) ^ 3 := by gcongr
        _ = b * (2 * a) ^ 4 := by ring
        _ ≤ f 1 := hsmall)
  -- Amplification step: from `√m f 1 / (2a)^t ≤ f m` and `k (2a)^{2t} ≤ m`, get the bound with
  -- `t + 1` at `k m`.
  have hstep : ∀ t k m : ℕ, 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n → k * (2 * a) ^ (2 * t) ≤ m →
      Real.sqrt m * f 1 / (2 * a) ^ t ≤ f m →
      Real.sqrt ((k * m : ℕ) : ℝ) * f 1 / (2 * a) ^ (t + 1) ≤ f (k * m) := by
    intro t k m hk hkn hm hmn hkm hfm
    have hsk : Real.sqrt k * (2 * a) ^ t ≤ Real.sqrt m := by
      rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        ← pow_mul, mul_comm t]
      exact_mod_cast hkm
    have := recurse_half_step ha_pos (hcomp k m hk hkn hm hmn) hfm (by
      rw [le_div_iff₀ (by positivity)]
      calc
        2 * (a : ℝ) * b * Real.sqrt k * (2 * a) ^ t = (2 * a * b) * (Real.sqrt k * (2 * a) ^ t) :=
          by ring
        _ ≤ f 1 * Real.sqrt m := by gcongr
        _ = Real.sqrt m * f 1 := by ring)
    calc
      Real.sqrt ((k * m : ℕ) : ℝ) * f 1 / (2 * a) ^ (t + 1) =
          Real.sqrt k * (Real.sqrt m * f 1 / (2 * a) ^ t) / (2 * a) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]
        field_simp
      _ ≤ f (k * m) := this
  -- Subcase 2a: `n < c_1`.
  by_cases hn_small : n < recurseSeq a 1
  · refine hfin (2 * a) (by positivity) ?_ (hsmallN n hn le_rfl hn_small.le)
    calc
      2 * (a : ℝ) ≤ 16 * 1 * 1 * a := by linarith
      _ ≤ 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 := by
        gcongr
        exact le_self_pow₀ ha1 (by norm_num)
      _ ≤ D := hD_ge_16
  -- Subcase 2b: `c_1 ≤ n`. By induction, `√c_t f 1 / (2a)^t ≤ f c_t` whenever `1 ≤ t`, `c_t ≤ n`.
  push Not at hn_small
  have hind : ∀ t : ℕ, 1 ≤ t → recurseSeq a t ≤ n →
      Real.sqrt (recurseSeq a t) * f 1 / (2 * (a : ℝ)) ^ t ≤ f (recurseSeq a t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hle
      simpa only [pow_one] using hsmallN _ (recurseSeq_pos ha 1) hle le_rfl
    | succ t _ ih =>
      intro hle
      have hm := recurseSeq_pos ha t
      have hmn : recurseSeq a t ≤ n := (recurseSeq_lt_succ ha t).le.trans hle
      rw [recurseSeq_step] at hle ⊢
      exact hstep t _ _ (Nat.one_le_pow _ _ (by omega))
        ((Nat.le_mul_of_pos_right _ hm).trans hle) hm hmn (recurseSeq_factor a t).le (ih hmn)
  -- Choose `t ≥ 1` with `c_t ≤ n < c_{t+1}`.
  obtain ⟨t, ht1, hm, hnm⟩ :
      ∃ t, 1 ≤ t ∧ recurseSeq a t ≤ n ∧ n < recurseSeq a (t + 1) := by
    have hex : ∃ s, n < recurseSeq a s :=
      ⟨n + 1, (Nat.lt_succ_self n).trans_le ((recurseSeq_strictMono ha).id_le _)⟩
    have h2 : 2 ≤ Nat.find hex := by
      by_contra h
      have := (recurseSeq_strictMono ha).monotone (show Nat.find hex ≤ 1 by omega)
      have := Nat.find_spec hex
      omega
    refine ⟨Nat.find hex - 1, by omega, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex
  -- One more step with `k = ⌊n / c_t⌋`: then `n ≤ 4 k c_t` and `k < k_t`, so `k (2a)^{2t} ≤ c_t`.
  have hm1 := recurseSeq_pos ha t
  set k := n / recurseSeq a t
  have hk1 : 1 ≤ k := Nat.div_pos hm hm1
  have hkm : k * recurseSeq a t ≤ n := Nat.div_mul_le_self _ _
  have hn4 : n ≤ 4 * (k * recurseSeq a t) := by
    have h1 : n < recurseSeq a t * k + recurseSeq a t := Nat.lt_mul_div_succ n hm1
    have h2 := Nat.le_mul_of_pos_left (recurseSeq a t) hk1
    linarith
  rw [recurseSeq_step] at hnm
  have hkK := Nat.lt_of_mul_lt_mul_right (hkm.trans_lt hnm)
  have hfkm := hstep t k _ hk1 (Nat.div_le_self _ _) hm1 hm
    ((Nat.mul_le_mul_right _ hkK.le).trans (recurseSeq_factor a t).le) (hind t ht1 hm)
  have hsqrt : Real.sqrt n / 2 ≤ Real.sqrt ((k * recurseSeq a t : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : (n : ℝ) ≤ 4 * ((k * recurseSeq a t : ℕ) : ℝ) := by exact_mod_cast hn4
    linarith
  -- Finally `(2a)^t ≤ (log₂ n)^{2 log₂ (2a)}` since `2^{2^t} ≤ c_t ≤ n`.
  have hpow_le := pow_le_logb_rpow (x := 2 * (a : ℝ)) (by linarith)
    ((two_pow_two_pow_le_recurseSeq ha t).trans hm)
  refine hfin (5 * a * (2 * a) ^ t) (by positivity) ?_ ?_
  · calc
      5 * (a : ℝ) * (2 * a) ^ t ≤ 5 * a * Real.logb 2 n ^ (2 * Real.logb 2 (2 * (a : ℝ))) := by
        gcongr
      _ ≤ D := le_add_of_nonneg_left (by positivity)
  calc
    Real.sqrt n * f 1 / (5 * a * (2 * a) ^ t) ≤ Real.sqrt n * f 1 / (4 * a * (2 * a) ^ t) := by
      gcongr
      norm_num
    _ = Real.sqrt n / 2 * f 1 / (2 * a) ^ (t + 1) := by rw [pow_succ]; field_simp; ring
    _ ≤ Real.sqrt ((k * recurseSeq a t : ℕ) : ℝ) * f 1 / (2 * a) ^ (t + 1) := by gcongr
    _ ≤ f (k * recurseSeq a t) := hfkm
    _ ≤ f n := hmono (Nat.mul_pos hk1 hm1) hkm

/-- Abstract domain form on a multiplicative operator family
`α : ℕ → A → A` (`α n (α m G) = α (n * m) G`, `α 1 F = F`) with a monotone measure `M : A → ℝ`. -/
theorem recurse_lemma {A : Type*} (α : ℕ → A → A) (M : A → ℝ) (F : A)
    {n a b c : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hα_one : α 1 F = F)
    (hα_mul : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ G : A, α i (α j G) = α (i * j) G)
    (hM_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → ∀ G : A, M (α i G) ≤ M (α j G))
    (hbase : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ G : A, (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ G = α m F) →
        Real.sqrt k / (c : ℝ) - d ≤ M (α k G))
    (hcomp : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ G : A, (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ G = α m F) →
        Real.sqrt k * M G / (a : ℝ) - (b : ℝ) * k ≤ M (α k G)) :
    Real.sqrt n * M F /
        (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
          5 * (a : ℝ) * (Real.logb 2 n) ^ (2 * Real.logb 2 (2 * (a : ℝ)))) - d ≤
      M (α n F) := by
  have h := recurse_nat (f := fun k => M (α k F)) hn ha hb hc hd
    (fun i j hi hij => hM_mono hi hij F)
    (fun k m hk hkn hm hmn => by
      rw [← hα_mul k m hk hm F]
      exact hbase k hk hkn (α m F) ⟨m, hm, hmn, rfl⟩)
    (fun k m hk hkn hm hmn => by
      rw [← hα_mul k m hk hm F]
      exact hcomp k hk hkn (α m F) ⟨m, hm, hmn, rfl⟩)
  rwa [hα_one] at h

end Cslib
