/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.PuncturedBallFourier
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Linear codes beyond the Gilbert–Varshamov bound

Saglam's theorem [Saglam2027, abstract, Section 3.3, and Remark 3.2]: for fixed `0 < ε < 1 / 2`
and `log n ≪ d ≤ (1 / 2 - ε) n`, there are binary linear codes of length `n`, minimum distance `d`
and size at least `c_ε n 2 ^ n / ∑_{1 ≤ i < d} C(n, i)`, which is `Ω(n)` times the
Gilbert–Varshamov bound `2 ^ n / (V + 1)`. More sharply, for every `0 < ζ < 1`, there are codes
with `((1 - ζ) / 4) ln (2 ^ n / V) · 2 ^ n ≤ |C| V`, matching Saglam's leading constant
`lim inf 4 V |C| / (2 ^ n ln (2 ^ n / V)) ≥ 1` as `ζ → 0`.

All results here are **unconditional**, combining the odd-circuit Fourier reduction of
`CslibFrontier.Foundations.Data.Code.OddCircuitFourier` with the unconditional Lemma 3.1 proved in
`CslibFrontier.Foundations.Data.Code.PuncturedBallFourier` (via the Kirshner–Samorodnitsky moment
and tail bounds in `CslibFrontier.Foundations.BooleanAnalysis.KirshnerSamorodnitsky`):

* `Cslib.Code.exists_parityCheckCode_sharp_of_fourierBounds` and
  `Cslib.Code.exists_parityCheckCode_sharp`: for every `0 < ε < 1 / 2` and `0 < ζ < 1`, explicit
  `K` and `N` such that for all `n ≥ N` and `K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary linear
  code `C = parityCheckCode H` has minimum distance at least `d` and
  `((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ |C| V`, where `V = ∑_{1 ≤ i < d} C(n, i)`.
* `Cslib.Code.exists_parityCheckCode`: the abstract existence theorem, with `c > 0`, `K`, and `N`
  giving `c n 2 ^ n ≤ |C| ∑_{1 ≤ i < d} C(n, i)` uniformly on `K log₂ n ≤ d ≤ (1 / 2 - ε) n`.
* `Cslib.Code.exists_linearIndep_kernel_sharp`: [Saglam2027, Remark 3.2] — for `0 < ε < 1 / 2`,
  `0 < ζ < 1`, and failure tolerance `η > 0`, the same redundancy `m` makes `B_d ∩ ker M` linearly
  independent over `𝔽₂` for all but at most an `η`-fraction of `m × n` binary matrices `M`.

## Main results

* `Cslib.Code.exists_parityCheckCode_sharp_of_fourierBounds`: sharp-constant Section 3.3 theorem
  from Lemma 3.1.
* `Cslib.Code.exists_parityCheckCode_sharp`: unconditional sharp-constant theorem
  [Saglam2027, Section 3.3].
* `Cslib.Code.exists_parityCheckCode`: unconditional abstract existence theorem
  [Saglam2027, abstract].
* `Cslib.Code.exists_linearIndep_kernel_sharp`: unconditional `1 - o(1)` linear independence of
  the kernel intersection `B_d ∩ ker M` [Saglam2027, Remark 3.2].

## References

* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, abstract, Section 3.3, and Remark 3.2.
-/

public section

namespace Cslib.Code

open Finset Matrix Real

/-- `u log (e / u) ≤ 2 √u` for `u > 0`. -/
private theorem mul_log_exp_one_div_le {u : ℝ} (hu : 0 < u) : u * log (exp 1 / u) ≤ 2 * √u := by
  have hs : 0 < √u := sqrt_pos.2 hu
  have hl := one_sub_inv_le_log_of_pos hs
  have hlog : log u = 2 * log √u := by rw [log_sqrt hu.le]; ring
  rw [log_div (exp_pos 1).ne' hu.ne', log_exp, hlog]
  have : u * (√u)⁻¹ = √u := by rw [← div_eq_mul_inv, div_sqrt]
  nlinarith [mul_le_mul_of_nonneg_left hl hu.le]

/-- `sinh 1 - 1 < 1 / 2`. -/
private theorem sinh_one_sub_one_lt : sinh 1 - 1 < 1 / 2 := by
  have h1 : sinh 1 < exp 1 / 2 := by
    rw [sinh_eq]; have := exp_pos (-1); linarith
  have := exp_one_lt_d9
  norm_num at this
  linarith

/-- The moment term: `(V / τ) s τ ^ 3 M ≤ s C / n` when `τ ≤ n` and `M ≤ C / (V n ^ 3)`. -/
private theorem moment_term_le {V τ M C n s : ℝ} (hV : 0 < V) (hτ : 0 < τ) (hτn : τ ≤ n)
    (hM0 : 0 ≤ M) (hM : M ≤ C / (V * n ^ 3)) (hs : 0 ≤ s) :
    V / τ * (s * τ ^ 3 * M) ≤ s * (C / n) := by
  have hn : 0 < n := hτ.trans_le hτn
  have e : V / τ * (s * τ ^ 3 * M) = s * (V * τ ^ 2 * M) := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hs
  calc V * τ ^ 2 * M ≤ V * n ^ 2 * M := by gcongr
    _ ≤ V * n ^ 2 * (C / (V * n ^ 3)) := by gcongr
    _ = C / n := by field_simp

/-- The tail exponent: with `R = n log 2 - log V ≥ δ n`, `0 < ζ < 1`, `τ < (1 - ζ) R`, and
`w ≥ K log₂ n` for `K ≥ 16 / (ζ δ) ^ 2`,
`V e ^ τ 2 ^ (-n + 2 n (log₂ n / w) log₂ (e w / log₂ n)) ≤ 1`. -/
private theorem tail_term_le {n w V τ δ ζ K : ℝ} (hV : 0 < V) (hn : 0 < n) (hδ : 0 < δ)
    (hζ0 : 0 < ζ) (hR : δ * n ≤ n * log 2 - log V) (hτ : τ < (1 - ζ) * (n * log 2 - log V))
    (hlg : 0 < logb 2 n) (hw : K * logb 2 n ≤ w) (hK : 16 / (ζ * δ) ^ 2 ≤ K) :
    V * exp τ * (2 : ℝ) ^ (-n + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) ≤ 1 := by
  have hζδ : 0 < ζ * δ := mul_pos hζ0 hδ
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  set u := logb 2 n / w with hu
  have hu0 : 0 < u := by positivity
  have huK : u ≤ (ζ * δ) ^ 2 / 16 := by
    have h1 : u ≤ 1 / K := by
      rw [hu, div_le_div_iff₀ hw0 hK0]; linarith
    have h2 : 1 / K ≤ 1 / (16 / (ζ * δ) ^ 2) := one_div_le_one_div_of_le (by positivity) hK
    rw [one_div_div] at h2
    linarith
  have hsq : √u ≤ ζ * δ / 4 := by real_log [huK]
  have hlu := mul_log_exp_one_div_le hu0
  have hn1 : 1 < n := (log_pos_iff hn.le).1 <| by
    rwa [logb, div_pos_iff_of_pos_right (log_pos one_lt_two)] at hlg
  rw [two_rpow_tail_eq hn1 hw0, ← hu]
  have h2nu : 2 * n * (u * log (exp 1 / u)) ≤ ζ * (n * log 2 - log V) := by
    have h1 : 2 * n * (u * log (exp 1 / u)) ≤ 4 * n * √u := by nlinarith
    have h2 : 4 * n * √u ≤ ζ * δ * n := by nlinarith
    have h3 : ζ * (δ * n) ≤ ζ * (n * log 2 - log V) := mul_le_mul_of_nonneg_left hR hζ0.le
    linarith
  have hlog_neg : log V + τ + n * (2 * u * log (exp 1 / u) - log 2) ≤ 0 := by linarith
  have hrew : V * exp τ * exp (n * (2 * u * log (exp 1 / u) - log 2)) =
      exp (log V + τ + n * (2 * u * log (exp 1 / u) - log 2)) := by
    rw [exp_add, exp_add, exp_log hV]
  rw [hrew]
  exact exp_le_one_iff.2 hlog_neg

/-- Some power of two puts `τ = V / 2 ^ m` in `[(1 - ζ) R / 2, (1 - ζ) R)` when
`0 < (1 - ζ) R ≤ V`. -/
private theorem exists_div_pow_mem {V R ζ : ℝ} (hζ1 : ζ < 1) (hR : 0 < R)
    (hRV : (1 - ζ) * R ≤ V) :
    ∃ m : ℕ, (1 - ζ) * R / 2 ≤ V / 2 ^ m ∧ V / 2 ^ m < (1 - ζ) * R ∧
      2 ^ (m + 1) ≤ 4 * V / ((1 - ζ) * R) := by
  have h1ζR : 0 < (1 - ζ) * R := mul_pos (sub_pos.2 hζ1) hR
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := 2 * V / ((1 - ζ) * R)) (y := (2 : ℝ))
    (by rw [le_div_iff₀ h1ζR]; linarith) one_lt_two
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h2m]; rw [le_div_iff₀ h1ζR] at hm1; linarith
  · rw [div_lt_iff₀ h2m]; rw [div_lt_iff₀ h1ζR, pow_succ] at hm2; linarith
  · rw [pow_succ, show 4 * V / ((1 - ζ) * R) = 2 * V / ((1 - ζ) * R) * 2 by ring]; gcongr

/-- The hypothesis of `exists_le_minDist_parityCheckCode_of_moment_tail` from the moment bound
`𝔼|μ̂|³ ≤ C / (V n ^ 3)` and a tail bound `Pr[μ̂ > 1 / τ] ≤ 2 ^ t` with `V e ^ τ 2 ^ t ≤ 1`,
when `2 < τ < n` and `C < n`. -/
private theorem moment_tail_lt_one {n : ℕ} (B : Finset (Fin n → ZMod 2)) {C τ t : ℝ}
    (hV : (0 : ℝ) < #B) (hτ : 2 < τ) (hτn : τ < n) (hCn : C < n)
    (hM : (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ C / (#B * n ^ 3))
    (hT : (#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n ≤ 2 ^ t)
    (hX : #B * exp τ * (2 : ℝ) ^ t ≤ 1) :
    (#B : ℝ) / τ * ((sinh 1 - 1) * τ ^ 3 * ((∑ y, |charSum B y / #B| ^ 3) / 2 ^ n) +
      exp τ / 2 * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) < 1 := by
  have hτpos : 0 < τ := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hs0 : 0 ≤ sinh 1 - 1 := by
    have := (self_le_sinh_iff (x := 1)).2 zero_le_one
    linarith
  have hs1 : sinh 1 - 1 < 1 / 2 := sinh_one_sub_one_lt
  have hA := moment_term_le hV hτpos hτn.le (by positivity) hM hs0
  have hB : (#B : ℝ) / τ * (exp τ / 2 * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) ≤
      1 / (2 * τ) := by
    calc (#B : ℝ) / τ * (exp τ / 2 * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n))
        ≤ #B / τ * (exp τ / 2 * (2 : ℝ) ^ t) := by gcongr
      _ = (#B * exp τ * (2 : ℝ) ^ t) / (2 * τ) := by ring
      _ ≤ 1 / (2 * τ) := by gcongr
  have hCn' : C / n < 1 := (div_lt_one hnpos).2 hCn
  have h2τ : 1 / (2 * τ) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [mul_add]
  nlinarith [mul_le_mul_of_nonneg_left hCn'.le hs0]

/-- The sharp code-size bound: `2 ^ (n - (m + 1)) ≥ ((1 - ζ) / 4) R 2 ^ n / V` when
`2 ^ (m + 1) ≤ 4 V / ((1 - ζ) R)` and `4 < (1 - ζ) R`. -/
private theorem le_card_mul_sharp {n m N : ℕ} {V R ζ : ℝ} (hζ1 : ζ < 1) (hV2n : V ≤ 2 ^ n)
    (hR4 : 4 < (1 - ζ) * R) (hτ1 : (1 - ζ) * R / 2 ≤ V / 2 ^ m)
    (hm : (2 : ℝ) ^ (m + 1) ≤ 4 * V / ((1 - ζ) * R)) (hN : 2 ^ (n - (m + 1)) ≤ N) :
    (1 - ζ) / 4 * R * 2 ^ n ≤ N * V := by
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  have h1ζR : 0 < (1 - ζ) * R := by linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hmn : (2 : ℝ) ^ (m + 1) < 2 ^ n := by
    refine hm.trans_lt ?_
    rw [div_lt_iff₀ h1ζR]
    calc 4 * V ≤ 4 * 2 ^ n := by linarith
      _ < 2 ^ n * ((1 - ζ) * R) := by nlinarith
  have hmn' : m + 1 ≤ n := ((pow_lt_pow_iff_right₀ one_lt_two).1 hmn).le
  have hcard : (2 : ℝ) ^ n / 2 ^ (m + 1) ≤ N := by
    rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) two_ne_zero hmn']; exact_mod_cast hN
  have hV : 0 ≤ V :=
    ((div_pos_iff_of_pos_right (by positivity)).1 (lt_of_lt_of_le (by positivity) hτ1)).le
  calc (1 - ζ) / 4 * R * 2 ^ n ≤ 2 ^ n * (V / 2 ^ m) / 2 := by
        have : (1 - ζ) * R / 4 ≤ V / 2 ^ m / 2 := by linarith
        nlinarith
    _ = 2 ^ n / 2 ^ (m + 1) * V := by rw [pow_succ]; field_simp
    _ ≤ N * V := by gcongr

/-- Shared asymptotic parameter selection for [Saglam2027, Section 3.3 and Remark 3.2]: from
Lemma 3.1 bounds `PuncturedBallFourierBounds n w C`, choose `m : ℕ` so that `τ = |B| / 2 ^ m`
achieves the sharp code-size bound `2 ^ (n - (m + 1)) |B| ≥ ((1 - ζ) / 4) (n log 2 - log |B|) 2 ^ n`
together with the third-moment and upper-tail bounds on `B = {x ≠ 0 | |x| < d}`. -/
private theorem exists_sharp_m_of_fourierBounds {ε ζ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {C K₀ : ℝ} {N₀ : ℕ}
    (h31 : ∀ n ≥ N₀, ∀ w : ℕ, K₀ * logb 2 n ≤ w → (w : ℝ) ≤ (1 / 2 - ε) * n →
      PuncturedBallFourierBounds n w C) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ t : ℝ,
        let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
        let R : ℝ := n * log 2 - log #B
        let τ : ℝ := #B / 2 ^ m
        (#B : ℝ) = ∑ i ∈ Ico 1 d, (n.choose i : ℝ) ∧
        0 < (#B : ℝ) ∧
        (1 - ζ) * (log 2 - binEntropy (1 / 2 - ε)) * n / 2 ≤ τ ∧
        2 < τ ∧ τ < n ∧
        (1 - ζ) / 4 * R * 2 ^ n ≤ 2 ^ (n - (m + 1)) * (#B : ℝ) ∧
        (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ C / (#B * n ^ 3) ∧
        (#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n ≤ 2 ^ t ∧
        #B * exp τ * (2 : ℝ) ^ t ≤ 1 := by
  set α : ℝ := 1 / 2 - ε with hα
  have hα0 : 0 ≤ α := by linarith
  have hα2 : α ≤ 1 / 2 := by linarith
  set δ : ℝ := log 2 - binEntropy α with hδdef
  have hδ : 0 < δ :=
    sub_pos.2 (binEntropy_lt_log_two.2 (by rw [hα]; intro h; norm_num at h; linarith))
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  set K₁ : ℝ := max K₀ (max (16 / (ζ * δ) ^ 2) 1) with hK₁def
  have hK₀ : K₀ ≤ K₁ := le_max_left _ _
  have h16 : 16 / (ζ * δ) ^ 2 ≤ K₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁ : 1 ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * K₁, max N₀ (max 2 (⌈4 / ((1 - ζ) * δ)⌉₊ + 1)), fun n hn d hKd hdn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_of_max_le_left hn
  have hn' := le_of_max_le_right hn
  have hn2 : 2 ≤ n := le_of_max_le_left hn'
  have hn4 : 4 / ((1 - ζ) * δ) < n := Nat.lt_of_ceil_lt (le_of_max_le_right hn')
  have h4lt : 4 < (1 - ζ) * (δ * n) := by
    have := (div_lt_iff₀ (mul_pos h1ζ hδ)).1 hn4
    linarith
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hlg : 1 ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two hnpos, rpow_one]
    exact hn2'
  have hd2 : (2 : ℝ) ≤ d := by nlinarith
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by rintro rfl; norm_num at hd2 : d ≠ 0)
  push_cast at hKd hdn hd2
  have hw1 : (1 : ℝ) ≤ w := by linarith
  have hw : K₁ * logb 2 n ≤ w := by nlinarith
  have hwα : (w : ℝ) ≤ α * n := by nlinarith
  set B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1} with hB
  have hVsum : (#B : ℝ) = ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) := by
    rw [hB, card_filter_ne_zero_hammingNorm_lt]
    push_cast
    rfl
  have hnV : (n : ℝ) ≤ #B := by
    rw [hVsum]
    have h1 : (1 : ℕ) ∈ Ico 1 (w + 1) :=
      mem_Ico.2 ⟨le_rfl, Nat.lt_succ_of_le (Nat.one_le_cast.1 hw1)⟩
    have := single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity) h1
    simpa using this
  have hVpos : (0 : ℝ) < #B := hnpos.trans_le hnV
  have hVexp : (#B : ℝ) ≤ exp (n * binEntropy α) := by
    rw [hVsum]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (sum_choose_le_exp_mul_binEntropy hα0 hα2 hwα)
    intro i hi
    simp only [mem_Ico, mem_range] at hi ⊢
    omega
  have hV2n : (#B : ℝ) ≤ 2 ^ n := by real_log [hVexp, binEntropy_le_log_two (p := α)]
  set R : ℝ := n * log 2 - log #B with hRdef
  have hR : δ * n ≤ R := by dsimp only [R]; real_log [hVexp, hδdef]
  have hRn : R < n := by dsimp only [R]; real_log [log_two_lt_d9, hnV]
  have hRpos : 0 < R := (mul_pos hδ hnpos).trans_le hR
  have h1ζR4 : 4 < (1 - ζ) * R := lt_of_lt_of_le h4lt (mul_le_mul_of_nonneg_left hR h1ζ.le)
  have hRV : (1 - ζ) * R ≤ #B :=
    (mul_le_of_le_one_left hRpos.le (by linarith only [hζ0])).trans (hRn.le.trans hnV)
  obtain ⟨m, hτ1, hτ2, hm⟩ := exists_div_pow_mem hζ1 hRpos hRV
  set τ : ℝ := #B / 2 ^ m
  have hτ2lt : 2 < τ := by linarith only [h1ζR4, hτ1]
  have hτpos : 0 < τ := zero_lt_two.trans hτ2lt
  have hτn : τ < n :=
    hτ2.trans ((mul_le_of_le_one_left hRpos.le (by linarith only [hζ0])).trans_lt hRn)
  have hlgpos : 0 < logb 2 n := zero_lt_one.trans_le hlg
  have hX := tail_term_le (w := w) (K := K₁) hVpos hnpos hδ hζ0 hR hτ2 hlgpos hw h16
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hPQ : (#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n ≤
      (#{y | 1 / (n : ℝ) < |charSum B y / #B|} : ℝ) / 2 ^ n := by
    refine div_le_div_of_nonneg_right ?_ h2n.le
    refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
    rw [mem_filter] at hy ⊢
    have : 1 / (n : ℝ) < 1 / τ := one_div_lt_one_div_of_lt hτpos hτn
    exact ⟨hy.1, this.trans (hy.2.trans_le (le_abs_self _))⟩
  have hτlo : (1 - ζ) * δ * n / 2 ≤ τ := by
    have := mul_le_mul_of_nonneg_left hR h1ζ.le
    linarith only [hτ1, this]
  have hcode : (1 - ζ) / 4 * R * 2 ^ n ≤ 2 ^ (n - (m + 1)) * (#B : ℝ) := by
    exact_mod_cast le_card_mul_sharp (N := 2 ^ (n - (m + 1))) hζ1 hV2n h1ζR4 hτ1 hm le_rfl
  obtain ⟨hM, hT⟩ := h31 n hnN₀ w
    ((mul_le_mul_of_nonneg_right hK₀ hlgpos.le).trans hw) hwα
  exact ⟨m, -(n : ℝ) + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n),
    hVsum, hVpos, hτlo, hτ2lt, hτn, hcode, hM, hPQ.trans hT, hX⟩

/-- **Saglam's sharp-constant theorem from Lemma 3.1** [Saglam2027, Section 3.3]: for every
`0 < ε < 1 / 2` and `0 < ζ < 1`, if `PuncturedBallFourierBounds n w C` holds for all `n ≥ N₀` and
`K₀ log₂ n ≤ w ≤ (1 / 2 - ε) n`, then there are `K` and `N` such that for all `n ≥ N` and
`K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary parity-check matrix `H` defines a linear code of
minimum distance at least `d` with
`((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ |C| V`, where `V = ∑_{1 ≤ i < d} C(n, i)`. -/
theorem exists_parityCheckCode_sharp_of_fourierBounds {ε ζ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h31 : ∃ C K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, K * logb 2 n ≤ w →
      (w : ℝ) ≤ (1 / 2 - ε) * n → PuncturedBallFourierBounds n w C) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          (1 - ζ) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
            Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  obtain ⟨C, K₀, N₀, h31⟩ := h31
  obtain ⟨K, N, hsetup⟩ := exists_sharp_m_of_fourierBounds hε hε2 hζ0 hζ1 h31
  refine ⟨K, max N (⌈C⌉₊ + 1), fun n hn d hKd hdn => ?_⟩
  have hnC : C < n := Nat.lt_of_ceil_lt (le_of_max_le_right hn)
  obtain ⟨m, t, hVsum, hVpos, -, hτ2, hτn, hcode, hM, hT, hX⟩ :=
    hsetup n (le_of_max_le_left hn) d hKd hdn
  obtain ⟨H, hHd, hHcard⟩ := exists_le_minDist_parityCheckCode_of_moment_tail (ι := Fin n) d m
    (by
      intro B' τ' μ
      simp only [Fintype.card_fin]
      exact moment_tail_lt_one B' hVpos hτ2 hτn hnC hM hT hX)
  refine ⟨m + 1, H, by exact_mod_cast hHd, ?_⟩
  rw [← hVsum]
  have hHcard' : (2 : ℝ) ^ (n - (m + 1)) ≤ Nat.card (parityCheckCode H) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using hHcard :
      2 ^ (n - (m + 1)) ≤ Nat.card (parityCheckCode H))
  exact hcode.trans (mul_le_mul_of_nonneg_right hHcard' hVpos.le)

/-- **Saglam's sharp-constant theorem** [Saglam2027, Section 3.3] (unconditional): for every
`0 < ε < 1 / 2` and `0 < ζ < 1`, there are `K` and `N` such that for all `n ≥ N` and
`K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary parity-check matrix `H` defines a linear code of
length `n` and minimum distance at least `d` with
`((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ |C| V`, where `V = ∑_{1 ≤ i < d} C(n, i)`.
As `ζ → 0`, this yields Saglam's leading constant `lim inf 4 V |C| / (2 ^ n log (2 ^ n / V)) ≥ 1`.
-/
theorem exists_parityCheckCode_sharp {ε ζ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          (1 - ζ) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
            Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  obtain ⟨K, N, h⟩ := exists_puncturedBallFourierBounds hε
  exact exists_parityCheckCode_sharp_of_fourierBounds hε hε2 hζ0 hζ1 ⟨2, K, N, h⟩

/-- **Saglam's theorem: binary linear codes exceeding the Gilbert–Varshamov bound**
[Saglam2027, abstract] (unconditional): for every `0 < ε < 1 / 2`, there are `c > 0`, `K`, and `N`
such that for all `n ≥ N` and `K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary parity-check matrix `H`
defines a linear code of length `n` and minimum distance at least `d` with
`c n 2 ^ n ≤ |C| ∑_{1 ≤ i < d} C(n, i)`. -/
theorem exists_parityCheckCode {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ c > 0, ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          c * n * 2 ^ n ≤ Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  set α : ℝ := 1 / 2 - ε with hα
  have hα0 : 0 ≤ α := by linarith
  have hα2 : α ≤ 1 / 2 := by linarith
  set δ : ℝ := log 2 - binEntropy α with hδdef
  have hδ : 0 < δ :=
    sub_pos.2 (binEntropy_lt_log_two.2 (by rw [hα]; intro h; norm_num at h; linarith))
  obtain ⟨K, N, hsharp⟩ := exists_parityCheckCode_sharp hε hε2 (ζ := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨δ / 8, by positivity, max K 2, max N 2, fun n hn d hKd hdn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlg : 1 ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two hnpos, rpow_one]
    exact_mod_cast hn2
  have hK : K * logb 2 n ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_left K 2) (by linarith)).trans hKd
  obtain ⟨m, H, hHd, hcard⟩ := hsharp n (le_of_max_le_left hn) d hK hdn
  refine ⟨m, H, hHd, ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by
    have : 2 * logb 2 n ≤ d :=
      (mul_le_mul_of_nonneg_right (le_max_right K 2) (by linarith)).trans hKd
    linarith
  have hdne : d ≠ 0 := by
    rintro rfl
    norm_num at hd2
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hdne
  have hw1 : 1 ≤ w := by
    push_cast at hd2
    exact_mod_cast (by linarith : (1 : ℝ) ≤ w)
  have hVpos : (0 : ℝ) < ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) := by
    have h1 : (1 : ℕ) ∈ Ico 1 (w + 1) := mem_Ico.2 ⟨le_rfl, by omega⟩
    have hle := single_le_sum (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity) h1
    have hch : (0 : ℝ) < n.choose 1 := by simp [hnpos]
    linarith
  have hwα : (w : ℝ) ≤ α * n := by
    push_cast at hdn
    linarith
  have hVexp : ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) ≤ exp (n * binEntropy α) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (sum_choose_le_exp_mul_binEntropy hα0 hα2 hwα)
    intro i hi
    simp only [mem_Ico, mem_range] at hi ⊢
    omega
  have hR : δ * n ≤ n * log 2 - log (∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ)) := by
    real_log [hVexp, hδdef]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc δ / 8 * n * 2 ^ n
      = (1 - 1 / 2) / 4 * (δ * n) * 2 ^ n := by ring
    _ ≤ (1 - 1 / 2) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ))) * 2 ^ n := by
        gcongr
    _ ≤ Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) := hcard

open Classical in
/-- **Linear independence of `B_d ∩ ker M` with probability `1 - o(1)`**
[Saglam2027, Remark 3.2] (unconditional): for every `0 < ε < 1 / 2`, `0 < ζ < 1`, and failure
tolerance `η > 0`, there are `K` and `N` such that for all `n ≥ N` and
`K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some redundancy `m : ℕ` achieves both the sharp code-size bound
`((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ 2 ^ (n - (m + 1)) V` and linear independence of
`B_d ∩ ker M` over `𝔽₂` for all but at most an `η`-fraction of matrices
`M : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
theorem exists_linearIndep_kernel_sharp {ε ζ η : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hη : 0 < η) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ,
        (1 - ζ) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
          2 ^ (n - (m + 1)) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) ∧
        let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
        (#{M : Matrix (Fin m) (Fin n) (ZMod 2) |
            ¬ LinearIndepOn (ZMod 2) id
              (({x ∈ B | M *ᵥ x = 0} : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))} : ℝ) /
          2 ^ (m * n) ≤ η := by
  obtain ⟨K₀, N₀, h31⟩ := exists_puncturedBallFourierBounds hε
  obtain ⟨K, N, hsetup⟩ := exists_sharp_m_of_fourierBounds hε hε2 hζ0 hζ1 h31
  set δ : ℝ := log 2 - binEntropy (1 / 2 - ε)
  have hδ : 0 < δ :=
    sub_pos.2 (binEntropy_lt_log_two.2 (by intro h; norm_num at h; linarith))
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  have he52 : 0 ≤ exp 1 - 5 / 2 := by
    have := exp_one_gt_d9
    norm_num at this
    linarith
  set Bconst : ℝ := (exp 1 - 5 / 2) * 2 + 2 / ((1 - ζ) * δ)
  refine ⟨K, max N (⌈Bconst / η⌉₊ + 1), fun n hn d hKd hdn => ?_⟩
  have hnη : Bconst / η < n := Nat.lt_of_ceil_lt (le_of_max_le_right hn)
  obtain ⟨m, t, hVsum, hVpos, hτlo, hτ2, hτn, hcode, hM, hT, hX⟩ :=
    hsetup n (le_of_max_le_left hn) d hKd hdn
  set B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
  set τ : ℝ := #B / 2 ^ m
  have hτpos : 0 < τ := zero_lt_two.trans hτ2
  have hnpos : (0 : ℝ) < n := hτpos.trans hτn
  have hBne : B.Nonempty := card_pos.1 (by exact_mod_cast hVpos)
  refine ⟨m, by rwa [← hVsum], ?_⟩
  have hbound := card_filter_not_linearIndepOn_div_le_moment_add_tail (ι := Fin n) d m hBne
  simp only [Fintype.card_fin] at hbound
  refine hbound.trans ?_
  have hA := moment_term_le hVpos hτpos hτn.le (by positivity) hM he52
  have hBterm : (#B : ℝ) / τ * (exp τ * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) ≤
      1 / τ := by
    calc (#B : ℝ) / τ * (exp τ * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n))
        ≤ #B / τ * (exp τ * (2 : ℝ) ^ t) := by gcongr
      _ = (#B * exp τ * (2 : ℝ) ^ t) / τ := by ring
      _ ≤ 1 / τ := by gcongr
  have hinvτ : 1 / τ ≤ 2 / ((1 - ζ) * δ) / n := by
    rw [div_div, one_div_le hτpos (by positivity), one_div_div]
    exact hτlo
  have hsum_le : (#B : ℝ) / τ *
      ((exp 1 - 5 / 2) * τ ^ 3 * ((∑ y, |charSum B y / #B| ^ 3) / 2 ^ n) +
      exp τ * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) ≤ Bconst / n := by
    rw [mul_add]
    have hBeq : (exp 1 - 5 / 2) * (2 / n) + 2 / ((1 - ζ) * δ) / n = Bconst / n := by
      dsimp only [Bconst]
      ring
    linarith only [hA, hBterm, hinvτ, hBeq]
  have hBη : Bconst / n ≤ η := by
    rw [div_le_iff₀ hnpos]
    exact ((div_lt_iff₀ hη).1 hnη).le.trans_eq (mul_comm _ _)
  exact hsum_le.trans hBη

/-! ### Checked nonvacuous clients -/

/-- Nonvacuous client of the unconditional abstract existence theorem at `ε = 1 / 4`. -/
private example :
    ∃ c > 0, ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 4 : ℝ) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          c * n * 2 ^ n ≤ Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
    exists_parityCheckCode (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)

open Classical in
/-- Nonvacuous client of Remark 3.2 at `ε = 1 / 4`, `ζ = 1 / 10`, and `η = 1 / 100`. -/
private example :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 4 : ℝ) * n →
      ∃ m : ℕ,
        (9 / 40 : ℝ) * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
          2 ^ (n - (m + 1)) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) ∧
        let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
        (#{M : Matrix (Fin m) (Fin n) (ZMod 2) |
            ¬ LinearIndepOn (ZMod 2) id
              (({x ∈ B | M *ᵥ x = 0} : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))} : ℝ) /
          2 ^ (m * n) ≤ 1 / 100 := by
  simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
    show (1 - (1 / 10 : ℝ)) / 4 = 9 / 40 by norm_num] using
    exists_linearIndep_kernel_sharp (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 100)

end Cslib.Code
