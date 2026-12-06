/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.ExactlyN
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Upper bounds and randomized separation for three-player Exactly-N

`CslibFrontier.Computability.Communication.NOF.ExactlyN` proves that the deterministic
three-player number-on-forehead (NOF) communication complexity of `NOF.exactlyN N` tends to
infinity via the corners theorem (`NOF.ExactlyN.tendsto_ecomplexityFun`), while giving only the
trivial `N + 1` upper bound (`NOF.ExactlyN.ecomplexityFun_le`). This module supplies the matching
upper bounds and randomized separation:

1. **Corner-free coloring converse** [ChandraFurstLipton1983]: any `C`-coloring of the triangle
   `{(a, b) : a + b ≤ N}` whose color classes are corner-free yields a deterministic three-player
   NOF protocol computing `NOF.exactlyN N` in at most `⌈log₂ C⌉ + 3` bits
   (`NOF.ExactlyN.coloringProtocol`, `NOF.ExactlyN.ecomplexityFun_le_of_isCornerFree`).
   Player `0` checks `x₁ + x₂ ≤ N` and broadcasts the `⌈log₂ C⌉`-bit color of `(N - x₁ - x₂, x₁)`
   via `ViewProtocol.sendBits`; player `1` checks that `(x₀, N - x₀ - x₂)` carries that color;
   player `2` checks that `(x₀, x₁)` carries that color. If all checks pass with `x₀ + x₁ + x₂ ≠ N`,
   these three triangle points form a monochromatic corner.
2. **Behrend `O(√log N)` deterministic upper bound** [Behrend1946] [ChandraFurstLipton1983]:
   writing `s = x + 2 * y` in base `2 * d - 1` and recording which digits are at least `d`
   together with the squared Euclidean norm of the shifted digit vector places every color class
   inside a translate of Mathlib's `Behrend.sphere` (`Behrend.threeAPFree_image_sphere`). Since a
   corner maps under `(x, y) ↦ x + 2 * y` to a 3-term arithmetic progression, this yields a
   corner-free coloring of `{0, …, m - 1}²` with at most `2 ^ (4 * ⌊√(log₂ m)⌋ + 8)` colors
   (`NOF.ExactlyN.exists_behrend_cornerFree_coloring`), and hence
   `NOF.Protocol.ecomplexityFun (NOF.exactlyN N) ≤ 4 * ⌊√(log₂ (N + 1))⌋ + 11`
   (`NOF.ExactlyN.ecomplexityFun_le_behrend`).
3. **Constant-cost public-coin randomized NOF protocol and separation** [KushilevitzNisan1997]:
   player `0` sees `t = N - x₁ - x₂` and broadcasts `1` validity bit together with `k` inner
   products `A i ⬝ᵥ indexBits t` against `k` uniformly random masks `A : Fin k → BitString w`
   (`w = ⌈log₂ (N + 1)⌉`); player `1` checks agreement with `A i ⬝ᵥ indexBits (x 0)` in `1` bit
   (`NOF.ExactlyN.publicCoinProtocol`). The protocol has depth at most `k + 2`
   (`NOF.ExactlyN.depth_publicCoinProtocol_le`) and computes `NOF.exactlyN N` with error at most
   `(1 / 2) ^ k` (`NOF.ExactlyN.solves_publicCoinProtocol`, proved by showing that yes-inputs and
   inputs with `x₁ + x₂ > N` never err while remaining no-inputs reduce to
   `Cslib.BitString.card_kernel`), giving
   `NOF.PublicCoin.ecomplexityFun ((1 / 2) ^ k) (NOF.exactlyN N) ≤ k + 2`
   (`NOF.ExactlyN.publicCoin_ecomplexityFun_le`). At `k = 2`,
   `NOF.PublicCoin.ecomplexityFun (1 / 3) (NOF.exactlyN N) ≤ 4` for every `N`
   (`NOF.ExactlyN.publicCoin_ecomplexityFun_one_third_le`), giving an unbounded separation against
   `NOF.ExactlyN.tendsto_ecomplexityFun`.

## Main definitions

* `Cslib.Communication.NOF.ExactlyN.coloringProtocol`: deterministic NOF protocol for `exactlyN N`
  built from a corner-free coloring of the triangle `a + b ≤ N`.
* `Cslib.Communication.NOF.ExactlyN.publicCoinProtocol`: public-coin inner-product equality
  protocol for `exactlyN N` with `k` random masks.

## Main results

* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_le_of_isCornerFree`: corner-free `C`-colorings
  of the triangle give deterministic NOF protocols of depth at most `Nat.clog 2 C + 3`.
* `Cslib.Communication.NOF.ExactlyN.exists_behrend_cornerFree_coloring`: Behrend corner-free
  coloring of `{0, …, m - 1}²` with at most `2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8)` colors.
* `Cslib.Communication.NOF.ExactlyN.ecomplexityFun_le_behrend`:
  `NOF.Protocol.ecomplexityFun (exactlyN N) ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11`.
* `Cslib.Communication.NOF.ExactlyN.publicCoin_ecomplexityFun_le`,
  `Cslib.Communication.NOF.ExactlyN.publicCoin_ecomplexityFun_one_third_le`:
  `NOF.PublicCoin.ecomplexityFun ((1 / 2) ^ k) (exactlyN N) ≤ k + 2` and
  `NOF.PublicCoin.ecomplexityFun (1 / 3) (exactlyN N) ≤ 4`.

## References

* [F. A. Behrend, *On Sets of Integers Which Contain No Three Terms in Arithmetical
  Progression*][Behrend1946]
* [A. K. Chandra, M. L. Furst, and R. J. Lipton, *Multi-Party Protocols*][ChandraFurstLipton1983]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. Rao and A. Yehudayoff, *Communication Complexity and Applications*][RaoYehudayoff2020]
-/

public section

open Finset Cslib.BitString

namespace Cslib.Communication.NOF.ExactlyN

/-! ### Corner-free coloring to deterministic NOF protocol (Chandra–Furst–Lipton converse) -/

section ColoringProtocol

/-- Deterministic three-player NOF protocol for `exactlyN N` built from a `C`-coloring `col` of
`ℕ × ℕ`: player `0` checks `x₁ + x₂ ≤ N` and broadcasts the `⌈log₂ C⌉`-bit code of
`col (N - x₁ - x₂, x₁)`, player `1` checks `x₀ + x₂ ≤ N` and `col (x₀, N - x₀ - x₂)`, and
player `2` checks `x₀ + x₁ ≤ N` and `col (x₀, x₁)`. -/
def coloringProtocol (N : ℕ) {C : ℕ} (col : ℕ × ℕ → Fin C) :
    NOF.Protocol (fun _ : Fin 3 => Fin (N + 1)) Bool :=
  .speak 0 (fun v => decide ((v ⟨1, by decide⟩ : ℕ) + v ⟨2, by decide⟩ ≤ N)) (.output false)
    (ViewProtocol.sendBits 0 (Nat.clog 2 C)
      (fun v => indexBits (col (N - (v ⟨1, by decide⟩ : ℕ) - v ⟨2, by decide⟩,
        v ⟨1, by decide⟩)))
      fun m =>
        .speak 1
          (fun v => decide ((v ⟨0, by decide⟩ : ℕ) + v ⟨2, by decide⟩ ≤ N) &&
            decide (indexBits (col (v ⟨0, by decide⟩,
              N - (v ⟨0, by decide⟩ : ℕ) - v ⟨2, by decide⟩)) = m))
          (.output false)
          (.speak 2
            (fun v => decide ((v ⟨0, by decide⟩ : ℕ) + v ⟨1, by decide⟩ ≤ N) &&
              decide (indexBits (col (v ⟨0, by decide⟩, v ⟨1, by decide⟩)) = m))
            (.output false) (.output true)))

/-- `coloringProtocol N col` writes at most `Nat.clog 2 C + 3` bits. -/
theorem depth_coloringProtocol_le (N : ℕ) {C : ℕ} (col : ℕ × ℕ → Fin C) :
    (coloringProtocol N col).depth ≤ Nat.clog 2 C + 3 := by
  simp only [coloringProtocol, ViewProtocol.depth_speak, ViewProtocol.depth_output]
  have h := ViewProtocol.depth_sendBits_le (i := (0 : Fin 3)) (n := Nat.clog 2 C) (d := 2)
    (msg := fun v : NOF.View (fun _ : Fin 3 => Fin (N + 1)) 0 =>
      indexBits (col (N - (v ⟨1, by decide⟩ : ℕ) - v ⟨2, by decide⟩, v ⟨1, by decide⟩)))
    (cont := fun m =>
      .speak 1
        (fun v => decide ((v ⟨0, by decide⟩ : ℕ) + v ⟨2, by decide⟩ ≤ N) &&
          decide (indexBits (col (v ⟨0, by decide⟩,
            N - (v ⟨0, by decide⟩ : ℕ) - v ⟨2, by decide⟩)) = m))
        (.output false)
        (.speak 2
          (fun v => decide ((v ⟨0, by decide⟩ : ℕ) + v ⟨1, by decide⟩ ≤ N) &&
            decide (indexBits (col (v ⟨0, by decide⟩, v ⟨1, by decide⟩)) = m))
          (.output false) (.output true)))
    (fun _ => by simp)
  omega

private theorem run_coloringProtocol_eq_true_iff (N : ℕ) {C : ℕ} (col : ℕ × ℕ → Fin C)
    (x : Fin 3 → Fin (N + 1)) :
    (coloringProtocol N col).run x = true ↔
      (x 1 : ℕ) + x 2 ≤ N ∧
      ((x 0 : ℕ) + x 2 ≤ N ∧ col (x 0, N - (x 0 : ℕ) - x 2) = col (N - (x 1 : ℕ) - x 2, x 1)) ∧
      ((x 0 : ℕ) + x 1 ≤ N ∧ col (x 0, x 1) = col (N - (x 1 : ℕ) - x 2, x 1)) := by
  simp only [coloringProtocol, NOF.Protocol.run, ViewProtocol.run_speak, ViewProtocol.run_sendBits,
    ViewProtocol.run_output, NOF.view_apply, indexBits_injective.eq_iff]
  by_cases h12 : (x 1 : ℕ) + x 2 ≤ N <;>
    by_cases h02 : (x 0 : ℕ) + x 2 ≤ N <;>
    by_cases h01 : (x 0 : ℕ) + x 1 ≤ N <;>
    by_cases he1 : col (x 0, N - (x 0 : ℕ) - x 2) = col (N - (x 1 : ℕ) - x 2, x 1) <;>
    by_cases he2 : col (x 0, x 1) = col (N - (x 1 : ℕ) - x 2, x 1) <;>
    simp [h12, h02, h01, he1, he2]

/-- **Converse of the corners reduction** [ChandraFurstLipton1983]: if every color class of `col`
on the triangle `a + b ≤ N` is corner-free, then `coloringProtocol N col` computes `exactlyN N`. -/
theorem run_coloringProtocol {N C : ℕ} {col : ℕ × ℕ → Fin C}
    (hcol : ∀ k : Fin C, IsCornerFree {ab : ℕ × ℕ | ab.1 + ab.2 ≤ N ∧ col ab = k}) :
    (coloringProtocol N col).run = exactlyN N := by
  funext x
  apply Bool.eq_iff_iff.2
  rw [run_coloringProtocol_eq_true_iff, exactlyN_eq_true_iff]
  constructor
  · rintro ⟨h12, ⟨h02, he1⟩, h01, he2⟩
    have hc := hcol (col (N - (x 1 : ℕ) - x 2, x 1)) (x₁ := x 0) (y₁ := x 1)
      (x₂ := N - (x 1 : ℕ) - x 2) (y₂ := N - (x 0 : ℕ) - x 2)
      ⟨⟨h01, he2⟩, ⟨by omega, he1⟩, ⟨by omega, rfl⟩, by omega⟩
    omega
  · intro hsum
    have e0 : N - (x 1 : ℕ) - x 2 = x 0 := by omega
    have e1 : N - (x 0 : ℕ) - x 2 = x 1 := by omega
    rw [e0, e1]
    exact ⟨by omega, ⟨by omega, rfl⟩, by omega, rfl⟩

/-- **Coloring-to-protocol bound** [ChandraFurstLipton1983]: a corner-free `C`-coloring of the
triangle `a + b ≤ N` gives a deterministic three-player NOF protocol for `exactlyN N` of depth at
most `Nat.clog 2 C + 3`. -/
theorem ecomplexityFun_le_of_isCornerFree {N C : ℕ} (col : ℕ × ℕ → Fin C)
    (hcol : ∀ k : Fin C, IsCornerFree {ab : ℕ × ℕ | ab.1 + ab.2 ≤ N ∧ col ab = k}) :
    NOF.Protocol.ecomplexityFun (exactlyN N) ≤ Nat.clog 2 C + 3 := by
  exact_mod_cast (ViewProtocol.ecomplexityFun_le_depth (run_coloringProtocol hcol)).trans
    (by exact_mod_cast depth_coloringProtocol_le N col)

end ColoringProtocol

/-! ### Behrend corner-free coloring and `O(√log N)` deterministic NOF upper bound -/

section BehrendColoring

private def digitVec (b n s : ℕ) : Fin n → ℕ :=
  fun i => s / b ^ (i : ℕ) % b

private theorem map_digitVec (b : ℕ) :
    ∀ (n s : ℕ), s < b ^ n → Behrend.map b (digitVec b n s) = s
  | 0, s, hs => by
      rw [Behrend.map_zero]
      simp only [pow_zero] at hs
      omega
  | n + 1, s, hs => by
      have hb : 0 < b := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp at hs
        · exact hb
      have htail : digitVec b (n + 1) s ∘ Fin.succ = digitVec b n (s / b) := by
        funext i
        simp only [Function.comp_apply, digitVec, Fin.val_succ, Nat.div_div_eq_div_mul,
          pow_succ, Nat.mul_comm]
      have hlt : s / b < b ^ n := by
        rw [Nat.div_lt_iff_lt_mul hb]
        rwa [← pow_succ]
      rw [Behrend.map_succ', htail, map_digitVec b n (s / b) hlt]
      simp only [digitVec, Fin.val_zero, pow_zero, Nat.div_one]
      exact Nat.mod_add_div' s b

private def highBits (n d s : ℕ) : BitString n :=
  fun i => decide (d ≤ s / (2 * d - 1) ^ (i : ℕ) % (2 * d - 1))

private def shiftVec (n d : ℕ) (h : BitString n) : Fin n → ℕ :=
  fun i => if h i then d - 1 else 0

private def lowVec (n d s : ℕ) : Fin n → ℕ :=
  fun i => digitVec (2 * d - 1) n s i - shiftVec n d (highBits n d s) i

private theorem lowVec_mem_box {n d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    lowVec n d s ∈ Behrend.box n d := by
  refine Behrend.mem_box.2 fun i => ?_
  have h := Nat.mod_lt (s / (2 * d - 1) ^ (i : ℕ)) (show 0 < 2 * d - 1 by omega)
  by_cases hi : d ≤ s / (2 * d - 1) ^ (i : ℕ) % (2 * d - 1) <;>
    simp [lowVec, digitVec, shiftVec, highBits, hi] <;> omega

private theorem digitVec_eq_lowVec_add (n d s : ℕ) :
    digitVec (2 * d - 1) n s = lowVec n d s + shiftVec n d (highBits n d s) := by
  funext i
  by_cases hi : d ≤ s / (2 * d - 1) ^ (i : ℕ) % (2 * d - 1) <;>
    simp [lowVec, digitVec, shiftVec, highBits, hi]
  omega

private def lowNormSq (n d s : ℕ) : ℕ :=
  ∑ i, lowVec n d s i ^ 2

private def normCount (n d : ℕ) : ℕ :=
  n * (d - 1) ^ 2 + 1

private theorem lowNormSq_lt {n d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    lowNormSq n d s < normCount n d :=
  Nat.lt_succ_of_le (Behrend.sum_sq_le_of_mem_box (lowVec_mem_box hd s))

private def behrendColor (n : ℕ) {d : ℕ} (hd : 1 ≤ d) (s : ℕ) : Fin (normCount n d * 2 ^ n) :=
  ⟨normCount n d * (equivFin n (highBits n d s) : ℕ) + lowNormSq n d s, by
    have h1 : (equivFin n (highBits n d s) : ℕ) + 1 ≤ 2 ^ n := (equivFin n _).isLt
    have h2 : lowNormSq n d s < normCount n d := lowNormSq_lt hd s
    have hmul := Nat.mul_le_mul_left (normCount n d) h1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega⟩

private theorem behrendColor_eq {n d : ℕ} (hd : 1 ≤ d) {s t : ℕ}
    (h : behrendColor n hd s = behrendColor n hd t) :
    highBits n d s = highBits n d t ∧ lowNormSq n d s = lowNormSq n d t := by
  have hval := congrArg Fin.val h
  simp only [behrendColor] at hval
  have hs := lowNormSq_lt (n := n) hd s
  have ht := lowNormSq_lt (n := n) hd t
  have hpos : 0 < normCount n d := Nat.succ_pos _
  have hdiv : (equivFin n (highBits n d s) : ℕ) = (equivFin n (highBits n d t) : ℕ) := by
    have h1 := congrArg (· / normCount n d) hval
    rwa [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hs, Nat.div_eq_of_lt ht, add_zero, add_zero] at h1
  have hmod : lowNormSq n d s = lowNormSq n d t := by
    have h2 := congrArg (· % normCount n d) hval
    rwa [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  exact ⟨(equivFin n).injective (Fin.ext hdiv), hmod⟩

private theorem behrendColor_threeAPFree {n d : ℕ} (hd : 1 ≤ d) {a b c : ℕ}
    (ha : a < (2 * d - 1) ^ n) (hb : b < (2 * d - 1) ^ n) (hc : c < (2 * d - 1) ^ n)
    (hab : behrendColor n hd a = behrendColor n hd b)
    (hcb : behrendColor n hd c = behrendColor n hd b)
    (h : a + c = b + b) : a = b := by
  obtain ⟨hha, hna⟩ := behrendColor_eq hd hab
  obtain ⟨hhc, hnc⟩ := behrendColor_eq hd hcb
  have hsplit (s : ℕ) (hs : s < (2 * d - 1) ^ n) :
      s = Behrend.map (2 * d - 1) (lowVec n d s) +
        Behrend.map (2 * d - 1) (shiftVec n d (highBits n d s)) := by
    rw [← map_add, ← digitVec_eq_lowVec_add, map_digitVec _ _ _ hs]
  have ea := hsplit a ha
  have eb := hsplit b hb
  have ec := hsplit c hc
  rw [hha] at ea
  rw [hhc] at ec
  have hmem (s : ℕ) (hs : lowNormSq n d s = lowNormSq n d b) :
      Behrend.map (2 * d - 1) (lowVec n d s) ∈
        ((Behrend.sphere n d (lowNormSq n d b)).image (Behrend.map (2 * d - 1)) : Set ℕ) := by
    rw [coe_image]
    exact ⟨lowVec n d s, mem_coe.2 (mem_filter.2 ⟨lowVec_mem_box hd s, hs⟩), rfl⟩
  have key := Behrend.threeAPFree_image_sphere (hmem a hna) (hmem b rfl) (hmem c hnc) (by omega)
  omega

/-- **Behrend corner-free coloring** [Behrend1946]: the `m × m` grid admits a corner-free coloring
with at most `2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8)` colors. -/
theorem exists_behrend_cornerFree_coloring (m : ℕ) :
    ∃ (C : ℕ) (col : ℕ × ℕ → Fin C),
      C ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8) ∧
      ∀ k : Fin C, IsCornerFree {ab : ℕ × ℕ | ab.1 < m ∧ ab.2 < m ∧ col ab = k} := by
  let n := Nat.sqrt (Nat.log 2 m) + 2
  let d := 2 ^ n
  have hd : 1 ≤ d := Nat.one_le_two_pow
  refine ⟨normCount n d * 2 ^ n, fun p => behrendColor n hd (p.1 + 2 * p.2), ?_, ?_⟩
  · have hn : n < 2 ^ n := Nat.lt_two_pow_self
    have hd2 : (d - 1) ^ 2 ≤ 2 ^ (2 * n) :=
      (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans_eq (by rw [← pow_mul, Nat.mul_comm])
    have hnorm : normCount n d ≤ 2 ^ (3 * n) := by
      have hlt : n * (d - 1) ^ 2 < 2 ^ n * 2 ^ (2 * n) :=
        (Nat.mul_le_mul_left n hd2).trans_lt (Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos _))
      rw [← pow_add, show n + 2 * n = 3 * n by omega] at hlt
      exact hlt
    calc normCount n d * 2 ^ n
        ≤ 2 ^ (3 * n) * 2 ^ n := Nat.mul_le_mul_right _ hnorm
      _ = 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8) := by
          rw [← pow_add]; congr 1; dsimp [n]; omega
  · have hcov : 3 * m ≤ (2 * d - 1) ^ n := by
      set L := Nat.log 2 m
      have hL : L < (Nat.sqrt L + 1) * (Nat.sqrt L + 1) := Nat.lt_succ_sqrt L
      have hm : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two m
      have hsq : L + 3 ≤ n * n := by
        have hstep : (Nat.sqrt L + 1) * (Nat.sqrt L + 1) + 3 ≤ n * n := by
          dsimp [n]
          calc (Nat.sqrt L + 1) * (Nat.sqrt L + 1) + 3
              ≤ (Nat.sqrt L + 1) * (Nat.sqrt L + 1) + (2 * Nat.sqrt L + 3) := by omega
            _ = (Nat.sqrt L + 2) * (Nat.sqrt L + 2) := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega
      calc 3 * m ≤ 2 ^ (L + 3) := by rw [pow_add]; omega
        _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by decide) hsq
        _ = d ^ n := by rw [← pow_mul]
        _ ≤ (2 * d - 1) ^ n := Nat.pow_le_pow_left (by omega) n
    intro k x₁ y₁ x₂ y₂ ⟨⟨h1x, h1y, e1⟩, ⟨h2x, h2y, e2⟩, ⟨h3x, h3y, e3⟩, hs⟩
    have key := behrendColor_threeAPFree (n := n) (d := d) hd
      (a := x₁ + 2 * y₁) (b := x₂ + 2 * y₁) (c := x₁ + 2 * y₂)
      (by omega) (by omega) (by omega) (e1.trans e3.symm) (e2.trans e3.symm) (by omega)
    omega

/-- **Behrend `O(√log N)` deterministic NOF upper bound** [Behrend1946] [ChandraFurstLipton1983]:
three players can compute `NOF.exactlyN N` deterministically using at most
`4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11` bits. -/
theorem ecomplexityFun_le_behrend (N : ℕ) :
    NOF.Protocol.ecomplexityFun (exactlyN N) ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11 := by
  obtain ⟨C, col, hC, hcol⟩ := exists_behrend_cornerFree_coloring (N + 1)
  have htri : ∀ k : Fin C, IsCornerFree {ab : ℕ × ℕ | ab.1 + ab.2 ≤ N ∧ col ab = k} :=
    fun k x₁ y₁ x₂ y₂ ⟨⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩, hs⟩ =>
      hcol k ⟨⟨by omega, by omega, e1⟩, ⟨by omega, by omega, e2⟩, ⟨by omega, by omega, e3⟩, hs⟩
  have hlog : Nat.clog 2 C ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 8 :=
    Nat.clog_le_of_le_pow hC
  exact (ecomplexityFun_le_of_isCornerFree col htri).trans
    (by exact_mod_cast Nat.add_le_add_right hlog 3)

end BehrendColoring

/-! ### Constant-cost public-coin randomized NOF protocol -/

section PublicCoinProtocol

private def seedProtocol (N k : ℕ) (A : Fin k → BitString (Nat.clog 2 (N + 1))) :
    NOF.Protocol (fun _ : Fin 3 => Fin (N + 1)) Bool :=
  .speak 0 (fun v => decide ((v ⟨1, by decide⟩ : ℕ) + v ⟨2, by decide⟩ ≤ N)) (.output false)
    (ViewProtocol.sendBits 0 k
      (fun v i => A i ⬝ᵥ
        indexBits (⟨min (N - (v ⟨1, by decide⟩ : ℕ) - v ⟨2, by decide⟩) N, by omega⟩ :
          Fin (N + 1)))
      fun m =>
        .speak 1
          (fun v => decide (∀ i, m i = (A i ⬝ᵥ indexBits (v ⟨0, by decide⟩))))
          (.output false) (.output true))

private theorem depth_seedProtocol_le (N k : ℕ)
    (A : Fin k → BitString (Nat.clog 2 (N + 1))) :
    (seedProtocol N k A).depth ≤ k + 2 := by
  simp only [seedProtocol, ViewProtocol.depth_speak, ViewProtocol.depth_output]
  have h := ViewProtocol.depth_sendBits_le (i := (0 : Fin 3)) (n := k) (d := 1)
    (msg := fun v : NOF.View (fun _ : Fin 3 => Fin (N + 1)) 0 =>
      fun i => A i ⬝ᵥ
        indexBits (⟨min (N - (v ⟨1, by decide⟩ : ℕ) - v ⟨2, by decide⟩) N, by omega⟩ :
          Fin (N + 1)))
    (cont := fun m =>
      .speak 1 (fun v => decide (∀ i, m i = (A i ⬝ᵥ indexBits (v ⟨0, by decide⟩))))
        (.output false) (.output true))
    (fun _ => by simp)
  omega

private theorem run_seedProtocol (N k : ℕ) (A : Fin k → BitString (Nat.clog 2 (N + 1)))
    (x : Fin 3 → Fin (N + 1)) :
    (seedProtocol N k A).run x =
      (decide ((x 1 : ℕ) + x 2 ≤ N) &&
        decide (∀ i, A i ⬝ᵥ
          indexBits (⟨min (N - (x 1 : ℕ) - x 2) N, by omega⟩ : Fin (N + 1)) =
            A i ⬝ᵥ indexBits (x 0))) := by
  simp only [seedProtocol, NOF.Protocol.run, ViewProtocol.run_speak, ViewProtocol.run_sendBits,
    ViewProtocol.run_output, NOF.view_apply]
  by_cases h12 : (x 1 : ℕ) + x 2 ≤ N <;>
    by_cases hagree : ∀ i, A i ⬝ᵥ
        indexBits (⟨min (N - (x 1 : ℕ) - x 2) N, by omega⟩ : Fin (N + 1)) =
          A i ⬝ᵥ indexBits (x 0) <;>
    simp [h12, hagree]

/-- Public-coin inner-product equality protocol for three-player `exactlyN N` using `k` uniformly
random masks of width `Nat.clog 2 (N + 1)`. -/
noncomputable def publicCoinProtocol (N k : ℕ) :
    NOF.PublicCoin (fun _ : Fin 3 => Fin (N + 1)) Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin k → BitString (Nat.clog 2 (N + 1)))).map
    (seedProtocol N k)

/-- Every seed protocol in the support of `publicCoinProtocol N k` has depth at most `k + 2`. -/
theorem depth_publicCoinProtocol_le (N k : ℕ) :
    (publicCoinProtocol N k).depth ≤ k + 2 := by
  rw [ViewProtocol.PublicCoin.depth_le_iff]
  intro p hp
  rw [publicCoinProtocol, PMF.mem_support_map_iff] at hp
  obtain ⟨A, -, rfl⟩ := hp
  exact_mod_cast depth_seedProtocol_le N k A

/-- `publicCoinProtocol N k` computes `exactlyN N` with error at most `(1 / 2) ^ k`. -/
theorem solves_publicCoinProtocol (N k : ℕ) :
    (publicCoinProtocol N k).Solves ((1 / 2) ^ k) (fun x z => exactlyN N x = z) Set.univ := by
  classical
  rw [NOF.PublicCoin.Solves, ViewProtocol.PublicCoin.solves_iff]
  intro x _
  rw [ViewProtocol.PublicCoin.errorProb_eq, Cslib.Probability.PMF.errorProb, publicCoinProtocol,
    PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have of_exact (h : ∀ A, exactlyN N x = (seedProtocol N k A).run x) :
      ((univ.filter fun A : Fin k → BitString (Nat.clog 2 (N + 1)) =>
          ¬ exactlyN N x = ViewProtocol.run view (seedProtocol N k A) x).card : ℝ) /
        (((2 ^ Nat.clog 2 (N + 1)) ^ k : ℕ) : ℝ) ≤ (1 / 2) ^ k := by
    rw [Finset.filter_eq_empty_iff.2 fun A _ hne => hne (h A), Finset.card_empty, Nat.cast_zero,
      zero_div]
    positivity
  by_cases hsum : (x 0 : ℕ) + x 1 + x 2 = N
  · refine of_exact fun A => ?_
    rw [run_seedProtocol, exactlyN_eq_true_iff.2 hsum,
      decide_eq_true (show (x 1 : ℕ) + x 2 ≤ N by omega), Bool.true_and, decide_eq_true]
    intro i
    have hidx : (⟨min (N - (x 1 : ℕ) - x 2) N, by omega⟩ : Fin (N + 1)) = x 0 :=
      Fin.ext (by simp; omega)
    rw [hidx]
  · have hex : exactlyN N x = false := Bool.eq_false_iff.2 (mt exactlyN_eq_true_iff.1 hsum)
    by_cases h12 : (x 1 : ℕ) + x 2 ≤ N
    · set t : Fin (N + 1) := ⟨min (N - (x 1 : ℕ) - x 2) N, by omega⟩
      have htne : t ≠ x 0 := fun h => hsum (by have := congrArg Fin.val h; simp [t] at this; omega)
      have hw : indexBits t + indexBits (x 0) ≠ 0 := fun h =>
        htne (indexBits_injective (by
          calc indexBits t = indexBits t + (indexBits t + indexBits (x 0)) := by simp [h]
            _ = indexBits (x 0) := BitString.add_cancel_left _ _))
      have hdpos : 1 ≤ Nat.clog 2 (N + 1) := by
        have hN : 1 ≤ N := by
          by_contra h0
          have hN0 : N = 0 := by omega
          subst hN0
          exact hsum (by simp)
        exact (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by simp; omega)
      have hfilt : (univ.filter fun A : Fin k → BitString (Nat.clog 2 (N + 1)) =>
            ¬ exactlyN N x = ViewProtocol.run view (seedProtocol N k A) x) =
          univ.filter fun A : Fin k → BitString (Nat.clog 2 (N + 1)) =>
            ∀ i, A i ⬝ᵥ (indexBits t + indexBits (x 0)) = false := by
        ext A
        simp only [mem_filter, mem_univ, true_and]
        change (¬ exactlyN N x = (seedProtocol N k A).run x) ↔ _
        rw [run_seedProtocol, hex, decide_eq_true h12, Bool.true_and]
        simp only [eq_comm (a := false), Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_not]
        refine forall_congr' fun i => ?_
        rw [dotProduct_add]
        cases A i ⬝ᵥ indexBits t <;> cases A i ⬝ᵥ indexBits (x 0) <;> decide
      rw [hfilt, BitString.card_kernel hw]
      push_cast
      have hpow : (2 : ℝ) ^ (Nat.clog 2 (N + 1)) = (2 : ℝ) ^ (Nat.clog 2 (N + 1) - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hdpos]
      rw [hpow, mul_pow, div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow,
        ← one_div]
    · refine of_exact fun A => ?_
      rw [run_seedProtocol, hex, decide_eq_false h12, Bool.false_and]

/-- **Public-coin NOF upper bound for Exactly-N** [KushilevitzNisan1997]: for every `N` and `k`,
three players can compute `NOF.exactlyN N` with error at most `(1 / 2) ^ k` in `k + 2` bits. -/
theorem publicCoin_ecomplexityFun_le (N k : ℕ) :
    NOF.PublicCoin.ecomplexityFun ((1 / 2) ^ k) (exactlyN N) ≤ k + 2 :=
  (ViewProtocol.PublicCoin.ecomplexity_le_depth (solves_publicCoinProtocol N k)).trans
    (depth_publicCoinProtocol_le N k)

/-- **Constant-cost public-coin NOF upper bound (`ε = 1 / 3`):** three players compute
`NOF.exactlyN N` with error at most `1 / 3` in at most `4` bits for every `N`, separating
public-coin NOF communication from deterministic NOF communication (`tendsto_ecomplexityFun`). -/
theorem publicCoin_ecomplexityFun_one_third_le (N : ℕ) :
    NOF.PublicCoin.ecomplexityFun (1 / 3) (exactlyN N) ≤ 4 :=
  (ViewProtocol.PublicCoin.ecomplexity_anti (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 3)).trans
    (publicCoin_ecomplexityFun_le N 2)

end PublicCoinProtocol

end Cslib.Communication.NOF.ExactlyN
