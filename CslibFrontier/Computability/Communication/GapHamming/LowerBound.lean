/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Communication.GapHamming.GapOrth
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive Gap-Hamming Distance Lower Bounds (`Ω(N)` and Parametric `Ω(N² / g²)`)

This module defines the partial **Gap-Hamming Distance** relation `GapHammingRel` and proves the
unrestricted interactive public-coin lower bounds:

* `R_{1/3}(GHD_N) = Ω(N)` (`PublicCoin.le_mul_ecomplexity_gapHamming_add`), by reducing
  `GAPORT_{N / 2500}` to two amplified calls of `GHD_{N, √N}` via the unified `repeatPad` map
  (repeating each coordinate `2048` times, appending `s = 384 ⌊√n⌋` shift bits, and alternating
  tail padding);
* `R_{1/3}(GHD_{N, g}) = Ω(N² / g²)` for `√N ≤ g` (`PublicCoin.gapHamming_parametric_lower_bound`)
  and `Ω(N / t²)` at normalized gap `g = t √N`
  (`PublicCoin.gapHamming_normalized_gap_lower_bound`), by reducing `GHD_{⌊N / k⌋, √⌊N / k⌋}` to
  `GHD_{N, g}` via the `s = 0` specialization of `repeatPad` with `k = ⌈4 g² / N⌉`.

This module intentionally does not import `CslibFrontier.Computability.Streaming.*` so pure
communication-complexity clients (such as `GapHammingCompletions`) depend only on the
communication layer.

## Main definitions

* `Cslib.Communication.GapHammingRel`: the partial Gap-Hamming Distance relation at gap `g`.

## Main results

* `Cslib.Communication.gapHammingRel_mono`: enlarging the gap relaxes `GapHammingRel`.
* `Cslib.Communication.PublicCoin.le_mul_ecomplexity_gapHamming_add`: `R_{1/3}(GHD_N) = Ω(N)`.
* `Cslib.Communication.PublicCoin.gapHamming_parametric_lower_bound`,
  `Cslib.Communication.PublicCoin.gapHamming_normalized_gap_lower_bound`: tight `Ω(N² / g²)`
  (`√N ≤ g`) and `Ω(N / t²)` parametric Gap-Hamming Distance lower bounds.

## References

* [A. Chakrabarti and O. Regev, *An Optimal Lower Bound on the Communication Complexity of
  Gap-Hamming-Distance*][ChakrabartiRegev2012]
* [T. Vidick, *A Concentration Inequality for the Overlap of a Vector on a Large Set, with
  Application to the Communication Complexity of the Gap-Hamming-Distance Problem*][Vidick2012]
* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset MeasureTheory Probability Real
open scoped BigOperators ENNReal

/-- The **Gap-Hamming Distance relation** on `n`-bit strings with additive gap `g`: requires
output `true` when `hammingDist x y ≤ n / 2 - g`, and `false` when `n / 2 + g ≤ hammingDist x y`,
leaving inputs strictly inside the gap unconstrained. -/
@[expose] def GapHammingRel (n : ℕ) (g : ℝ) (x y : BitString n) (b : Bool) : Prop :=
  ((hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → b = true) ∧
  ((n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → b = false)

/-- Enlarging the gap relaxes `GapHammingRel`. -/
theorem gapHammingRel_mono {n : ℕ} {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) {x y : BitString n} {b : Bool}
    (h : GapHammingRel n g₁ x y b) : GapHammingRel n g₂ x y b :=
  ⟨fun hle => h.1 (by linarith), fun hge => h.2 (by linarith)⟩

/-- Alternating `±1` sum over `range t` always lies in `{0, 1}`. -/
private theorem sum_alt_sign_range (t : ℕ) :
    0 ≤ (∑ j ∈ range t, if j % 2 = 0 then (1 : ℤ) else -1) ∧
    (∑ j ∈ range t, if j % 2 = 0 then (1 : ℤ) else -1) ≤ 1 := by
  have heven : ∀ q : ℕ, ∑ j ∈ range (2 * q), (if j % 2 = 0 then (1 : ℤ) else -1) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
        have h1 : (2 * q) % 2 = 0 := by omega
        simp [h1]
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [heven q]
    omega
  · rw [sum_range_succ, heven q]
    have h1 : (2 * q) % 2 = 0 := by omega
    simp [h1]

/-- Sum of a `k`-fold block-repeated function on `[0, k * m) ⊆ Fin N`. -/
private theorem sum_repeat_block_eq {m N k : ℕ} (hk : 0 < k) (hfit : k * m ≤ N)
    (f : Fin N → ℤ) (g : Fin m → ℤ)
    (hagree : ∀ (i : Fin N) (hi : i.val < k * m), f i = g ⟨i.val / k, Nat.div_lt_of_lt_mul hi⟩) :
    ∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i = (k : ℤ) * ∑ j : Fin m, g j := by
  let e : Fin m × Fin k → Fin N := fun p => ⟨k * p.1.val + p.2.val, by
    have h1 : k * p.1.val + p.2.val < k * (p.1.val + 1) := by
      rw [mul_add, mul_one]
      omega
    exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_left k p.1.isLt).trans hfit)⟩
  have hbij : ∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i =
      ∑ p : Fin m × Fin k, f (e p) := by
    refine (sum_bij (fun p _ => e p) ?_ ?_ ?_ fun _ _ => rfl).symm
    · intro p _
      simp only [mem_filter, mem_univ, true_and, e]
      have h1 : k * p.1.val + p.2.val < k * (p.1.val + 1) := by
        rw [mul_add, mul_one]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k p.1.isLt)
    · intro p₁ _ p₂ _ h
      simp only [e, Fin.mk.injEq] at h
      have hdiv1 : (k * p₁.1.val + p₁.2.val) / k = p₁.1.val := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
      have hdiv2 : (k * p₂.1.val + p₂.2.val) / k = p₂.1.val := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
      have heq1 : p₁.1 = p₂.1 := Fin.ext (by rw [← hdiv1, h, hdiv2])
      exact Prod.ext heq1 (Fin.ext (by
        rw [heq1] at h
        omega))
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨(⟨i.val / k, Nat.div_lt_of_lt_mul hi⟩, ⟨i.val % k, Nat.mod_lt _ hk⟩),
        mem_univ _, Fin.ext ?_⟩
      dsimp only [e]
      have := Nat.div_add_mod i.val k
      nlinarith
  rw [hbij, Fintype.sum_prod_type]
  have hpt (j : Fin m) (r : Fin k) : f (e (j, r)) = g j := by
    have hlt : (e (j, r)).val < k * m := by
      dsimp only [e]
      have h1 : k * j.val + r.val < k * (j.val + 1) := by
        rw [mul_add, mul_one]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k j.isLt)
    rw [hagree (e (j, r)) hlt]
    congr 1
    exact Fin.ext (by
      dsimp only [e]
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero])
  simp_rw [hpt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]

/-- Sum of an alternating `±1` tail on `[off, N) ⊆ Fin N` lies in `{0, 1}`. -/
private theorem sum_alt_tail_bounds {N off : ℕ} (hoff : off ≤ N) (f : Fin N → ℤ)
    (hagree : ∀ i : Fin N, off ≤ i.val → f i = if (i.val - off) % 2 = 0 then (1 : ℤ) else -1) :
    0 ≤ ∑ i ∈ univ.filter (fun i : Fin N => off ≤ i.val), f i ∧
    ∑ i ∈ univ.filter (fun i : Fin N => off ≤ i.val), f i ≤ 1 := by
  have hbij : ∑ i ∈ univ.filter (fun i : Fin N => off ≤ i.val), f i =
      ∑ j ∈ range (N - off), if j % 2 = 0 then (1 : ℤ) else -1 := by
    refine (sum_bij (fun j hj => (⟨off + j, by
      have := mem_range.mp hj
      omega⟩ : Fin N))
      ?_ ?_ ?_ ?_).symm
    · intro j _
      simp only [mem_filter, mem_univ, true_and]
      omega
    · intro j₁ _ j₂ _ h
      simp only [Fin.mk.injEq] at h
      omega
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨i.val - off, mem_range.mpr (by omega), Fin.ext (by
        dsimp only
        omega)⟩
    · intro j _
      rw [hagree _ (by
        dsimp only
        omega)]
      simp only [Nat.add_sub_cancel_left]
  rw [hbij]
  exact sum_alt_sign_range (N - off)

/-- Unified repetition-and-padding map embedding `m`-bit strings into `N`-bit strings
(`k * m + s ≤ N`): repeats each bit `k` times, appends `s` copies of `shiftBit`, and pads the
remaining tail with alternating `(true, true)` / `(true, false)` (using `altTail`). Setting `s = 0`
recovers pure `k`-fold block repetition; setting `k = 2048` gives the `GapOrthRel → GapHammingRel`
padding. -/
private def repeatPad {m N : ℕ} (k s : ℕ) (shiftBit altTail : Bool)
    (x : BitString m) : BitString N := fun i =>
  if h1 : i.val < k * m then
    x ⟨i.val / k, Nat.div_lt_of_lt_mul (by omega)⟩
  else if i.val < k * m + s then
    shiftBit
  else if altTail then
    decide ((i.val - (k * m + s)) % 2 = 0)
  else
    true

/-- Exact `signInner` of `repeatPad` strings: `k * signInner x y - s + tail` with `tail ∈ {0, 1}`.
-/
private theorem signInner_repeatPad {m N k s : ℕ} (hk : 0 < k) (hfit : k * m + s ≤ N)
    (x y : BitString m) :
    let d := signInner (repeatPad (N := N) k s true false x) (repeatPad (N := N) k s false true y)
    (k : ℤ) * signInner x y - (s : ℤ) ≤ d ∧ d ≤ (k : ℤ) * signInner x y - (s : ℤ) + 1 := by
  let f : Fin N → ℤ := fun i =>
    (if repeatPad (N := N) k s true false x i then (1 : ℤ) else -1) *
    (if repeatPad (N := N) k s false true y i then (1 : ℤ) else -1)
  have hsplit : ∑ i : Fin N, f i =
      (∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i) +
      (∑ i ∈ univ.filter (fun i : Fin N => k * m ≤ i.val ∧ i.val < k * m + s), f i) +
      (∑ i ∈ univ.filter (fun i : Fin N => k * m + s ≤ i.val), f i) := by
    let S1 := univ.filter fun i : Fin N => i.val < k * m
    let S2 := univ.filter fun i : Fin N => k * m ≤ i.val ∧ i.val < k * m + s
    let S3 := univ.filter fun i : Fin N => k * m + s ≤ i.val
    have hd12 : Disjoint S1 S2 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd123 : Disjoint (S1 ∪ S2) S3 := disjoint_union_left.mpr
      ⟨disjoint_filter.mpr fun _ _ h1 h2 => by omega,
       disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    have hunion : S1 ∪ S2 ∪ S3 = univ := by
      ext i
      simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← sum_union hd12, ← sum_union hd123, hunion]
  have hpart1 : ∑ i ∈ univ.filter (fun i : Fin N => i.val < k * m), f i =
      (k : ℤ) * signInner x y := by
    have h := sum_repeat_block_eq hk (by omega : k * m ≤ N) f
      (fun j => (if x j then (1 : ℤ) else -1) * (if y j then 1 else -1))
      (fun i hi => by simp only [f, repeatPad, hi, ↓reduceDIte])
    simpa only [signInner] using h
  have hpart2 :
      ∑ i ∈ univ.filter (fun i : Fin N => k * m ≤ i.val ∧ i.val < k * m + s), f i =
      -(s : ℤ) := by
    have hconst : ∀ i ∈ univ.filter (fun i : Fin N => k * m ≤ i.val ∧ i.val < k * m + s),
        f i = -1 := fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi
      have h1 : ¬i.val < k * m := by omega
      simp only [f, repeatPad, h1, hi.2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      norm_num
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hbij : #(univ : Finset (Fin s)) =
        #(univ.filter fun i : Fin N => k * m ≤ i.val ∧ i.val < k * m + s) := by
      refine card_bij (fun (j : Fin s) _ => (⟨k * m + j.val, by omega⟩ : Fin N)) ?_ ?_ ?_
      · intro j _
        simp only [mem_filter, mem_univ, true_and]
        omega
      · intro j₁ _ j₂ _ h
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨⟨i.val - k * m, by omega⟩, mem_univ _, Fin.ext (by
          dsimp only
          omega)⟩
    rw [← hbij, card_univ, Fintype.card_fin]
    ring
  have hpart3 := sum_alt_tail_bounds hfit f fun i hi => by
    have h1 : ¬i.val < k * m := by omega
    have h2 : ¬i.val < k * m + s := by omega
    simp only [f, repeatPad, h1, h2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    by_cases he : (i.val - (k * m + s)) % 2 = 0 <;> simp [he]
  change (k : ℤ) * signInner x y - (s : ℤ) ≤ ∑ i : Fin N, f i ∧
    ∑ i : Fin N, f i ≤ (k : ℤ) * signInner x y - (s : ℤ) + 1
  rw [hsplit, hpart1, hpart2]
  omega

/-- Translate `±2 √N` inner-product bounds into `GapHammingRel N √N` Hamming-distance bounds. -/
private theorem signInner_to_hammingDist {N : ℕ} (u v : BitString N) :
    (2 * Real.sqrt N ≤ (signInner u v : ℝ) →
      (hammingDist u v : ℝ) ≤ (N : ℝ) / 2 - Real.sqrt N) ∧
    ((signInner u v : ℝ) ≤ -(2 * Real.sqrt N) →
      (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist u v : ℝ)) :=
  let hid : signInner u v = (N : ℤ) - 2 * (hammingDist u v : ℤ) := by
    simpa only [Fintype.card_fin] using signInner_eq_card_sub_two_mul_hammingDist u v
  ⟨fun h => by cast_linarith [hid, h], fun h => by cast_linarith [hid, h]⟩

/-- Error bound for the `GapOrthRel → GapHammingRel` two-call reduction on YES inputs
(`|⟨x, y⟩| ≤ √n / 8`). -/
private theorem gapOrth_to_gapHamming_small_err {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_lo : 384 * (Real.sqrt n - 1) ≤ s)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {x y : BitString n} (hsmall : |(signInner x y : ℝ)| ≤ Real.sqrt n / 8) :
    let pA : BitString n → BitString N := repeatPad 2048 s true false
    let pB : BitString n → BitString N := repeatPad 2048 s false true
    let comb : Protocol (BitString N) (BitString N) Bool →
        Protocol (BitString n) (BitString n) Bool := fun p =>
      (p.comap pA pB).bind fun b₁ =>
        (p.comap (fun u => pA (fun i => !u i)) pB).map fun b₂ => !(b₁ || b₂)
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  intro pA pB comb
  unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  have h1_bad : (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist (pA x) (pB y) : ℝ) :=
    (signInner_to_hammingDist _ _).2 (by
      have hpad := (signInner_repeatPad (k := 2048) (by omega) hfit x y).2
      cast_linarith [hpad, (abs_le.mp hsmall).2])
  have h2_bad : (N : ℝ) / 2 + Real.sqrt N ≤ (hammingDist (pA (fun i => !x i)) (pB y) : ℝ) :=
    (signInner_to_hammingDist _ _).2 (by
      have hpad := (signInner_repeatPad (k := 2048) (by omega) hfit (fun i => !x i) y).2
      cast_linarith [hpad, signInner_not_left x y, (abs_le.mp hsmall).1])
  have hsub : comb ⁻¹'
      {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N (Real.sqrt N) (pA x) (pB y) (p.run (pA x) (pB y))} ∪
      {p | ¬GapHammingRel N (Real.sqrt N) (pA (fun i => !x i)) (pB y)
        (p.run (pA (fun i => !x i)) (pB y))} := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hboth
    push Not at hboth
    have hrun : (comb p).run x y = true := by simp [comb, hboth.1.2 h1_bad, hboth.2.2 h2_bad]
    exact hp (hrun ▸ ⟨fun _ => rfl, fun hgt => by linarith [Real.sqrt_nonneg n]⟩)
  have he1 := hμ1 (pA x) trivial (pB y) trivial
  have he2 := hμ1 (pA (fun i => !x i)) trivial (pB y) trivial
  unfold PublicCoin.errorProb PMF.errorProb at he1 he2
  exact (PMF.toOuterMeasure_toReal_le_add μ1 hsub).trans ((add_le_add he1 he2).trans (by norm_num))

/-- Shared one-branch step for `gapOrth_to_gapHamming_big_err` whenever a padded call `u` has
`√n / 4 < ⟨u, y⟩` and accepting `p.run (pA u) (pB y) = true` forces `comb p` to output `false`. -/
private theorem gapOrth_to_gapHamming_big_branch {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {comb : Protocol (BitString N) (BitString N) Bool → Protocol (BitString n) (BitString n) Bool}
    {x y u : BitString n} (hu : Real.sqrt n / 4 < (signInner u y : ℝ))
    (hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|)
    (hfire : ∀ p, p.run (repeatPad 2048 s true false u) (repeatPad 2048 s false true y) = true →
      (comb p).run x y = false) :
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  let pA : BitString n → BitString N := repeatPad 2048 s true false
  let pB : BitString n → BitString N := repeatPad 2048 s false true
  unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  have hgood : (hammingDist (pA u) (pB y) : ℝ) ≤ (N : ℝ) / 2 - Real.sqrt N :=
    (signInner_to_hammingDist _ _).1 (by
      have hpad := (signInner_repeatPad (k := 2048) (by omega) hfit u y).1
      cast_linarith [hpad, hu])
  have hsub : comb ⁻¹'
      {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N (Real.sqrt N) (pA u) (pB y) (p.run (pA u) (pB y))} := by
    intro p hp hok
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    exact hp (hfire p (hok.1 hgood) ▸ ⟨fun hle => by linarith [Real.sqrt_nonneg n], fun _ => rfl⟩)
  have he := hμ1 (pA u) trivial (pB y) trivial
  unfold PublicCoin.errorProb PMF.errorProb at he
  exact (PMF.toOuterMeasure_toReal_mono μ1 hsub).trans (he.trans (by norm_num))

/-- Error bound for the `GapOrthRel → GapHammingRel` two-call reduction on NO inputs
(`√n / 4 < |⟨x, y⟩|`). -/
private theorem gapOrth_to_gapHamming_big_err {n N s : ℕ} (hfit : 2048 * n + s ≤ N)
    (hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385) (hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n)
    {μ1 : PublicCoin (BitString N) (BitString N) Bool}
    (hμ1 : PublicCoin.Solves μ1 (1 / 8) (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ)
    {x y : BitString n} (hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|) :
    let pA : BitString n → BitString N := repeatPad 2048 s true false
    let pB : BitString n → BitString N := repeatPad 2048 s false true
    let comb : Protocol (BitString N) (BitString N) Bool →
        Protocol (BitString n) (BitString n) Bool := fun p =>
      (p.comap pA pB).bind fun b₁ =>
        (p.comap (fun u => pA (fun i => !u i)) pB).map fun b₂ => !(b₁ || b₂)
    PublicCoin.errorProb (μ1.map comb)
      (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4)) x y ≤ 1 / 3 := by
  intro pA pB comb
  rcases le_or_gt 0 (signInner x y : ℝ) with hpos | hneg_s
  · exact gapOrth_to_gapHamming_big_branch hfit hmargin hs_hi hμ1 (u := x)
      (by rwa [abs_of_nonneg hpos] at hbig) hbig (fun p h => by simp [comb, pA, pB, h])
  · exact gapOrth_to_gapHamming_big_branch hfit hmargin hs_hi hμ1 (u := fun i => !x i)
      (by
        rw [abs_of_neg hneg_s] at hbig
        cast_linarith [signInner_not_left x y, hbig])
      hbig (fun p h => by simp [comb, pA, pB, h])

/-- Parameter bounds for the `GapOrthRel_{N/2500} → GapHammingRel_N` padding (`N ≥ 562500`). -/
private theorem gapOrth_pad_params {N : ℕ} (hN : 562500 ≤ N) :
    let n := N / 2500
    let s := 384 * Nat.sqrt n
    2048 * n + s ≤ N ∧ 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385 ∧
      384 * (Real.sqrt n - 1) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 384 * Real.sqrt n := by
  intro n s
  have hn225 : 225 ≤ n := by omega
  have hfit : 2048 * n + s ≤ N := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h15 : 15 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      omega
    have hsq_le : 15 * Nat.sqrt n ≤ n := by nlinarith
    omega
  have hmargin : 2 * Real.sqrt N ≤ 128 * Real.sqrt n - 385 := by
    have hsqN : Real.sqrt N ≤ 51 * Real.sqrt n := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      cast_linarith [show N ≤ 2601 * n by omega]
    have hsqn : (15 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
      cast_linarith [hn225]
    linarith
  have hs_lo : 384 * (Real.sqrt n - 1) ≤ (s : ℝ) := by
    have hlt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity), sq]
      exact_mod_cast Nat.lt_succ_sqrt n
    dsimp only [s]
    cast_linarith [hlt]
  have hs_hi : (s : ℝ) ≤ 384 * Real.sqrt n := by
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    dsimp only [s]
    cast_linarith [h1]
  exact ⟨hfit, hmargin, hs_lo, hs_hi⟩

/-- **Unrestricted interactive Gap-Hamming Distance lower bound (`R_{1/3}(GHD_N) = Ω(N)`)**
[ChakrabartiRegev2012][Vidick2012][Sherstov2012]: for every `N : ℕ`,
`(N : ℕ∞) ≤ 32400000000000 * R_{1/3}(GHD_{N, √N}) + 28750002500`. -/
theorem PublicCoin.le_mul_ecomplexity_gapHamming_add (N : ℕ) :
    (N : ℕ∞) ≤
      32400000000000 * PublicCoin.ecomplexity (1 / 3)
        (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ + 28750002500 := by
  by_cases hN : N < 562500
  · exact le_trans (by exact_mod_cast (by omega : N ≤ 28750002500)) le_add_self
  push Not at hN
  cases h : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel N (Real.sqrt N)) Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe c =>
      obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp h.le
      set n := N / 2500
      set s := 384 * Nat.sqrt n
      obtain ⟨hfit, hmargin, hs_lo, hs_hi⟩ := gapOrth_pad_params hN
      have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 18 ≤ 1 / 8 := by norm_num
      have hμ1_sol := (amplify_partial_rel (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hsol 18).mono
        h89 subset_rfl subset_rfl
      have hμ1_depth : (μ.amplify 18).depth ≤ ((36 * c : ℕ) : ℕ∞) := by
        refine (PublicCoin.depth_amplify_le hdepth 18).trans_eq ?_
        norm_cast
      let pA : BitString n → BitString N := repeatPad 2048 s true false
      let pB : BitString n → BitString N := repeatPad 2048 s false true
      let comb : Protocol (BitString N) (BitString N) Bool →
          Protocol (BitString n) (BitString n) Bool := fun p =>
        (p.comap pA pB).bind fun b₁ =>
          (p.comap (fun x => pA (fun i => !x i)) pB).map fun b₂ => !(b₁ || b₂)
      let μ_orth : PublicCoin (BitString n) (BitString n) Bool := (μ.amplify 18).map comb
      have hdepth_orth : PublicCoin.depth μ_orth ≤ ((72 * c : ℕ) : ℕ∞) := by
        refine PMF.maxCost_map_le_of_le Protocol.depth comb (μ.amplify 18) fun p hp => ?_
        have hpd : p.depth ≤ 36 * c :=
          Nat.cast_le.mp ((PublicCoin.depth_le_depth hp).trans hμ1_depth)
        have hcb : (comb p).depth ≤ p.depth + p.depth := by
          simpa [comb] using Protocol.depth_bind_le (p := p.comap pA pB)
            (q := fun b₁ => (p.comap (fun x => pA (fun i => !x i)) pB).map fun b₂ => !(b₁ || b₂))
            (d := p.depth) (fun _ => by simp)
        exact_mod_cast (by omega : (comb p).depth ≤ 72 * c)
      have hsol_orth :
          PublicCoin.Solves μ_orth (1 / 3) (GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4))
            Set.univ Set.univ := by
        intro x _ y _
        by_cases hsmall : |(signInner x y : ℝ)| ≤ Real.sqrt n / 8
        · exact gapOrth_to_gapHamming_small_err hfit hmargin hs_lo hμ1_sol hsmall
        · by_cases hbig : Real.sqrt n / 4 < |(signInner x y : ℝ)|
          · exact gapOrth_to_gapHamming_big_err hfit hmargin hs_hi hμ1_sol hbig
          · unfold PublicCoin.errorProb PMF.errorProb
            rw [PMF.toOuterMeasure_map_apply]
            have hempty : comb ⁻¹'
                {p | ¬GapOrthRel n (Real.sqrt n / 8) (Real.sqrt n / 4) x y (p.run x y)} = ∅ := by
              ext p
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_not]
              exact ⟨fun hle => absurd hle hsmall, fun hgt => absurd hgt hbig⟩
            rw [hempty, measure_empty, ENNReal.toReal_zero]
            norm_num
      have horth_le := (PublicCoin.ecomplexity_le_depth hsol_orth).trans hdepth_orth
      have hn_le : (n : ℕ∞) ≤ ((180000000 * (72 * c) + 11500000 : ℕ) : ℕ∞) := by
        refine (PublicCoin.le_mul_ecomplexity_gapOrth_add n).trans ?_
        exact_mod_cast add_le_add_left (mul_le_mul_right horth_le (180000000 : ℕ∞)) (11500000 : ℕ∞)
      have hn_nat : n ≤ 180000000 * (72 * c) + 11500000 := Nat.cast_le.mp hn_le
      exact_mod_cast (by omega : N ≤ 32400000000000 * c + 28750002500)

/-- Pulling back a `GapHammingRel N g` solver along `repeatPad k 0` solves `GapHammingRel m √m`
whenever `2 * g + 1 ≤ 2 * k * √m`. -/
private theorem gapHamming_blockRepeat_solves {N m k : ℕ} {g : ℝ}
    (hk : 0 < k) (hfit : k * m ≤ N) (h2km : 2 * g + 1 ≤ 2 * (k : ℝ) * Real.sqrt m)
    {μ : PublicCoin (BitString N) (BitString N) Bool}
    (hsol : PublicCoin.Solves μ (1 / 3) (GapHammingRel N g) Set.univ Set.univ) :
    PublicCoin.Solves (μ.map (Protocol.comap (repeatPad k 0 true false) (repeatPad k 0 false true)))
      (1 / 3) (GapHammingRel m (Real.sqrt m)) Set.univ Set.univ := by
  intro x _ y _
  unfold PublicCoin.errorProb PMF.errorProb
  rw [PMF.toOuterMeasure_map_apply]
  let x' := repeatPad (N := N) k 0 true false x
  let y' := repeatPad (N := N) k 0 false true y
  have hsub :
      (Protocol.comap (repeatPad (N := N) k 0 true false) (repeatPad (N := N) k 0 false true)) ⁻¹'
      {p | ¬GapHammingRel m (Real.sqrt m) x y (p.run x y)} ⊆
      {p | ¬GapHammingRel N g x' y' (p.run x' y')} := by
    intro p hp hok
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_comap] at hp
    apply hp
    have hid_m : signInner x y = (m : ℤ) - 2 * (hammingDist x y : ℤ) := by
      simpa only [Fintype.card_fin] using signInner_eq_card_sub_two_mul_hammingDist x y
    have hid_N : signInner x' y' = (N : ℤ) - 2 * (hammingDist x' y' : ℤ) := by
      simpa only [Fintype.card_fin] using signInner_eq_card_sub_two_mul_hammingDist x' y'
    have hrep := signInner_repeatPad (s := 0) hk (by omega : k * m + 0 ≤ N) x y
    simp only [Nat.cast_zero, sub_zero] at hrep
    refine ⟨fun hsmall => hok.1 ?_, fun hbig => hok.2 ?_⟩
    · have h1 : 2 * Real.sqrt m ≤ (signInner x y : ℝ) := by cast_linarith [hid_m, hsmall]
      have h2 : 2 * (k : ℝ) * Real.sqrt m ≤ (signInner x' y' : ℝ) := by
        cast_nlinarith [h1, hrep.1]
      cast_linarith [hid_N, h2, h2km]
    · have h1 : (signInner x y : ℝ) ≤ -(2 * Real.sqrt m) := by cast_linarith [hid_m, hbig]
      have h2 : (signInner x' y' : ℝ) ≤ -(2 * (k : ℝ) * Real.sqrt m) + 1 := by
        cast_nlinarith [h1, hrep.2]
      cast_linarith [hid_N, h2, h2km]
  exact (PMF.toOuterMeasure_toReal_mono _ hsub).trans (hsol x' trivial y' trivial)

/-- Block-repetition parameter bounds for `4 ≤ N` and `√N ≤ g` with `k = ⌈4 g² / N⌉₊`. -/
private theorem blockRepeat_params {N : ℕ} {g : ℝ} (hN4 : 4 ≤ N) (hg_sq : Real.sqrt N ≤ g) :
    let k := ⌈4 * g ^ 2 / N⌉₊
    0 < k ∧ (k : ℝ) ≤ 5 * g ^ 2 / N ∧
      (0 < N / k → 2 * g + 1 ≤ 2 * (k : ℝ) * Real.sqrt (N / k : ℕ)) := by
  intro k
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg2 : (2 : ℝ) ≤ g := le_trans (by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    cast_linarith [hN4]) hg_sq
  have hk_ge : 4 * g ^ 2 / N ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < 4 * g ^ 2 / N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hg2_ge_N : (N : ℝ) ≤ g ^ 2 := by
    rw [← Real.sq_sqrt hNR.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_sq 2
  have hk_le_5 : (k : ℝ) ≤ 5 * g ^ 2 / N := by
    have h1 : (1 : ℝ) ≤ g ^ 2 / N := (one_le_div hNR).mpr hg2_ge_N
    calc (k : ℝ) ≤ 4 * g ^ 2 / N + 1 := hk_lt.le
      _ ≤ 4 * g ^ 2 / N + g ^ 2 / N := by linarith
      _ = 5 * g ^ 2 / N := by ring
  refine ⟨hk_pos, hk_le_5, fun hm_pos => ?_⟩
  set m := N / k
  have hkm_ge : (N : ℝ) / 2 ≤ (k : ℝ) * m := by
    have h1 : N < k * (m + 1) := Nat.lt_mul_div_succ N hk_pos
    have h2 : k * (m + 1) ≤ 2 * (k * m) := by nlinarith
    cast_linarith [show N ≤ 2 * (k * m) by omega]
  have hsq : (8 : ℝ) * g ^ 2 ≤ (2 * (k : ℝ) * Real.sqrt m) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc 8 * g ^ 2 = 2 * (4 * g ^ 2 / N) * N := by
          field_simp
          ring
      _ ≤ 2 * (k : ℝ) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ge (by norm_num)) hNR.le
      _ = 4 * (k : ℝ) * ((N : ℝ) / 2) := by ring
      _ ≤ 4 * (k : ℝ) * ((k : ℝ) * m) := mul_le_mul_of_nonneg_left hkm_ge (by positivity)
      _ = 2 ^ 2 * (k : ℝ) ^ 2 * (m : ℝ) := by ring
  exact le_of_sq_le_sq ((by nlinarith : (2 * g + 1) ^ 2 ≤ 8 * g ^ 2).trans hsq) (by positivity)

/-- **Tight parametric Gap-Hamming Distance lower bound (`R_{1/3}(GHD_{N, g}) = Ω(N² / g²)`)**
[ChakrabartiRegev2012][Vidick2012][Sherstov2012]: for every `N, c : ℕ` and `√N ≤ g`, any `c`-bit
`1 / 3`-error interactive protocol for `GapHammingRel N g` satisfies
`N² / (5 g²) ≤ 32400000000000 * c + 28750002501`. -/
theorem PublicCoin.gapHamming_parametric_lower_bound {N c : ℕ} {g : ℝ}
    (hg_sq : Real.sqrt N ≤ g)
    (hc : PublicCoin.ecomplexity (1 / 3) (GapHammingRel N g) Set.univ Set.univ ≤ c) :
    (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ 32400000000000 * (c : ℝ) + 28750002501 := by
  by_cases hN4 : N < 4
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hg2_ge : (N : ℝ) ≤ g ^ 2 := by
        rw [← Real.sq_sqrt hNR.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_sq 2
      have hg2_pos : 0 < g ^ 2 := lt_of_lt_of_le hNR hg2_ge
      have hle : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (N : ℝ) / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      cast_linarith [hN4, hle]
  push Not at hN4
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hg_pos : 0 < g := lt_of_lt_of_le (Real.sqrt_pos.mpr hNR) hg_sq
  set k : ℕ := ⌈4 * g ^ 2 / N⌉₊
  obtain ⟨hk_pos, hk_le_5, hmargin_fn⟩ := blockRepeat_params hN4 hg_sq
  set m : ℕ := N / k
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hNk : N < k := by
      by_contra hge
      push Not at hge
      have := Nat.div_pos hge hk_pos
      omega
    have h1 : (N : ℝ) < 5 * g ^ 2 / N := (Nat.cast_lt.mpr hNk).trans_le hk_le_5
    rw [lt_div_iff₀ hNR] at h1
    have hlt1 : (N : ℝ) ^ 2 / (5 * g ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith [Nat.cast_nonneg (α := ℝ) c]
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  let μm : PublicCoin (BitString m) (BitString m) Bool :=
    μ.map (Protocol.comap (repeatPad k 0 true false) (repeatPad k 0 false true))
  have hsol_m : PublicCoin.Solves μm (1 / 3) (GapHammingRel m (Real.sqrt m)) Set.univ Set.univ :=
    gapHamming_blockRepeat_solves hk_pos (Nat.mul_div_le N k) (hmargin_fn hm_pos) hsol
  have hdepth_m : PublicCoin.depth μm ≤ (c : ℕ∞) :=
    PMF.maxCost_map_le_of_le Protocol.depth _ μ fun p hp => by
      simpa using (PublicCoin.depth_le_depth hp).trans hdepth
  have hm_le : (m : ℕ∞) ≤ ((32400000000000 * c + 28750002500 : ℕ) : ℕ∞) := by
    have hcomp := (PublicCoin.ecomplexity_le_depth hsol_m).trans hdepth_m
    refine (PublicCoin.le_mul_ecomplexity_gapHamming_add m).trans ?_
    exact_mod_cast add_le_add_left (mul_le_mul_right hcomp (32400000000000 : ℕ∞)) (28750002500 : ℕ∞)
  have hm_nat : m ≤ 32400000000000 * c + 28750002500 := Nat.cast_le.mp hm_le
  have hdiv_ge : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (m : ℝ) + 1 := by
    have h2 : (N : ℝ) / (k : ℝ) ≤ (m : ℝ) + 1 :=
      (div_le_iff₀ (by positivity)).mpr (by cast_linarith [Nat.lt_mul_div_succ N hk_pos])
    have h3 : (N : ℝ) ^ 2 / (5 * g ^ 2) ≤ (N : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hk_le_5 hNR.le
      rw [show (N : ℝ) * (5 * g ^ 2 / N) = 5 * g ^ 2 by field_simp] at hmul
      nlinarith
    exact h3.trans h2
  cast_linarith [hm_nat, hdiv_ge]

/-- **Normalized gap-`t √N` Gap-Hamming Distance lower bound**
(`R_{1/3}(GHD_{N, t √N}) = Ω(N / t²)`, [ChakrabartiRegev2012][Vidick2012][Sherstov2012]):
for any `1 ≤ t`, any `c`-bit `1 / 3`-error interactive protocol for `GapHammingRel N (t * √N)`
satisfies `N / (5 t²) ≤ 32400000000000 * c + 28750002501`. -/
theorem PublicCoin.gapHamming_normalized_gap_lower_bound {N c : ℕ} {t : ℝ}
    (ht : 1 ≤ t)
    (hc : PublicCoin.ecomplexity (1 / 3)
      (GapHammingRel N (t * Real.sqrt N)) Set.univ Set.univ ≤ c) :
    (N : ℝ) / (5 * t ^ 2) ≤ 32400000000000 * (c : ℝ) + 28750002501 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [Nat.cast_zero, zero_div]
    positivity
  have hsq : Real.sqrt N ≤ t * Real.sqrt N := le_mul_of_one_le_left (Real.sqrt_nonneg N) ht
  have h := PublicCoin.gapHamming_parametric_lower_bound hsq hc
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have heq : (N : ℝ) ^ 2 / (5 * (t * Real.sqrt N) ^ 2) = (N : ℝ) / (5 * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hNR.le]
    field_simp
  rwa [heq] at h

end Cslib.Communication
