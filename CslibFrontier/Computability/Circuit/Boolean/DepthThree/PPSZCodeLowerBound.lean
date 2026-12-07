/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.SigmaThree
public import Cslib.Computability.Languages.Slice
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Explicit `P`-Uniform `Σ₃^k` / `Π₃^k` Lower Bounds for Extended Binary BCH Codes

This module instantiates the PPSZ `d`-isolated satisfiability coding transfer
(`Cslib.Logic.PL.card_true_le_sigmaThreeSize_mul_two_rpow` in
`CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding`) and quantitative PPSZ
forcing bounds (`Cslib.Complexity.PPSZ.qbar_two`, `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps`,
`Cslib.Complexity.PPSZ.pi_sq_div_six_mul_le_mu_div` in
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Quantitative`) on an explicit binary
extended BCH / Vandermonde evaluation language defined at every input length `n`:

1. **Extended Binary BCH Evaluation Code (`bchEvalSlice`):**
   Over `BinaryField (Nat.clog 2 n)`, accepts `x : BitString n` (`n ≥ 2`) when overall parity
   `∑_i x_i = 0` (`ZMod 2`) and odd power sums `∑_{i : x i} α_i ^ (2 * r + 1) = 0` vanish for all
   `r < t`. Characteristic-2 Frobenius squaring and Vandermonde invertibility yield minimum Hamming
   distance `> 2 * t + 1` (`two_mul_add_one_lt_hammingDist_bchEvalSlice`), and linear fiber
   counting yields at least `2 ^ n / 2 ^ (Nat.clog 2 n * t + 1)` codewords
   (`two_pow_le_card_bchEvalSlice_mul`).
2. **Polarity Multiplexing and `P`-Uniformity (`muxBchEvalLang`, `ppszBchParam`):**
   Using bit `0` to select `bchEvalSlice` or its negation simultaneously bounds both `Σ₃^k` and
   `Π₃^k` below by `sigmaThreeSize k (bchEvalSlice (n - 1) (t (n - 1)))` for every `k ≥ 1`
   (`sigmaThreeSize_bchEvalSlice_le_min_mux`). Evaluating the syndrome checks via
   `BinaryField.fieldTable` and `BinaryField.powerWord` places `muxBchEvalLang t ∈ P encBits`
   whenever `t` is unary-to-unary polynomial-time computable (`muxBchEvalLang_mem_P`), including
   `ppszBchParam m = ⌊√(m / (⌈log₂ m⌉ + 1))⌋` (`computableInPolyTime_ppszBchParam`).
3. **Simultaneous Depth-Three Lower Bounds for a Single `P`-Uniform Language:**
   For `L = muxBchEvalLang ppszBchParam ∈ P encBits` (and existentially in
   `exists_mem_P_sigmaThree_piThree_ppsz`), both `Σ₃^k` and `Π₃^k` size satisfy:
   * `k = 2`: `2 ^ (n - 4 * √(n * (⌈log₂ n⌉ + 1)))` (`eventually_ppsz_two_near_full_exp`,
     formalizing the `2 ^ (n - O(√(n log n)))` BCH `Σ₃^2` lower bound of [PaturiSaksZane2000],
     proved here in `P` rather than uniform `NC¹`);
   * fixed `k ≥ 3`: `2 ^ ((PPSZ.mu k / (k - 1) - ε) * n)` (`eventually_ppsz_fixed_width`,
     instantiating [PaturiPudlakSaksZane2005, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)]
     on an explicit `P`-uniform BCH code);
   * growing `k n → ∞` with `k n * √(⌈log₂ n⌉ + 1) = o(√n)`:
     `2 ^ ((π ^ 2 / 6 - ε) * (n / (k n - 1)))` (`eventually_ppsz_growing_width_pi_sq_div_six`,
     combining [PaturiPudlakSaksZane2005, Section 5, Theorem 5 and proof of Theorem 6 (p. 363)]
     in the bounded-width regime where `ppszBchParam` keeps redundancy `o(n / k n)`).

## Main definitions

* `Cslib.Circuits.Boolean.DepthThree.bchEvalSlice`: extended BCH/Vandermonde slice predicate.
* `Cslib.Circuits.Boolean.DepthThree.muxBchEvalSlice`: 1-bit polarity-multiplexed BCH slice.
* `Cslib.Circuits.Boolean.DepthThree.muxBchEvalLang`: all-slice language of `muxBchEvalSlice`.
* `Cslib.Circuits.Boolean.DepthThree.ppszBchParam`: explicit parameter `⌊√(m / (⌈log₂ m⌉ + 1))⌋`.

## Main results

* `Cslib.Circuits.Boolean.DepthThree.bchEvalSlice_all_false`,
  `Cslib.Circuits.Boolean.DepthThree.bchEvalSlice_single_true`: concrete codeword and non-codeword
  interface lemmas for `bchEvalSlice`.
* `Cslib.Circuits.Boolean.DepthThree.two_mul_add_one_lt_hammingDist_bchEvalSlice`: minimum
  Hamming distance `≥ 2 * t + 2` via characteristic-2 Frobenius squaring and Vandermonde
  invertibility.
* `Cslib.Circuits.Boolean.DepthThree.two_pow_le_card_bchEvalSlice_mul`: codeword count lower bound.
* `Cslib.Circuits.Boolean.DepthThree.sigmaThreeSize_bchEvalSlice_le_min_mux`: polarity-multiplexed
  reduction bounding both `Σ₃^k` and `Π₃^k` below by `bchEvalSlice` for `k ≥ 1`.
* `Cslib.Circuits.Boolean.DepthThree.slice_muxBchEvalLang`: slice characterization of
  `muxBchEvalLang`.
* `Cslib.Circuits.Boolean.DepthThree.muxBchEvalLang_mem_P`,
  `Cslib.Circuits.Boolean.DepthThree.computableInPolyTime_ppszBchParam`: polynomial-time
  decidability on `encBits` and unary poly-time certificate for `ppszBchParam`.
* `Cslib.Circuits.Boolean.DepthThree.eventually_ppsz_two_near_full_exp`:
  `2 ^ (n - 4 * √(n * (⌈log₂ n⌉ + 1)))` bound on `muxBchEvalLang ppszBchParam` for `Σ₃^2`, `Π₃^2`.
* `Cslib.Circuits.Boolean.DepthThree.eventually_ppsz_fixed_width`:
  `2 ^ ((PPSZ.mu k / (k - 1) - ε) * n)` bound on `muxBchEvalLang ppszBchParam` for fixed `k ≥ 3`.
* `Cslib.Circuits.Boolean.DepthThree.eventually_ppsz_growing_width_pi_sq_div_six`:
  `2 ^ ((π ^ 2 / 6 - ε) * (n / (k n - 1)))` bound on `muxBchEvalLang ppszBchParam` for `k n → ∞`.
* `Cslib.Circuits.Boolean.DepthThree.exists_mem_P_sigmaThree_piThree_ppsz`: unified existence of
  a single `L ∈ P encBits` simultaneously attaining all three depth-3 lower-bound regimes.

## References

* [R. Paturi, P. Pudlák, M. E. Saks, F. Zane, *An Improved Exponential-Time Algorithm for k-SAT*]
  [PaturiPudlakSaksZane2005]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential Lower Bounds for Depth 3 Boolean Circuits*]
  [PaturiSaksZane2000]
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability Coding Lemma*][PaturiPudlakZane1999]
-/

public section

namespace Cslib.Circuits.Boolean.DepthThree

open Finset Filter Asymptotics Cslib.BitString Cslib.Logic.PL Cslib.Complexity

/-! ### Extended Binary BCH Evaluation Code -/

/-- Embedded evaluation point `α_i ∈ BinaryField d` for `i : Fin n` when `d ≠ 0` and `n ≤ 2 ^ d`. -/
private noncomputable def bchPoint {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d) (i : Fin n) :
    BinaryField d :=
  (BinaryField.equivFin hd0).symm ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

private theorem bchPoint_injective {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d) :
    Function.Injective (bchPoint hd0 hd) := fun _ _ hij =>
  Fin.ext <| congrArg (Fin.val (n := 2 ^ d)) ((BinaryField.equivFin hd0).symm.injective hij)

/-- Extended BCH / Vandermonde slice predicate on `BitString n` (`d = Nat.clog 2 n`):
accepts `x` when `n ≥ 2`, `∑ i, x_i = 0` in `ZMod 2`, and
`∑_{i : x i} (bchPoint _ _ i) ^ (2 * r + 1) = 0` in `BinaryField d` for all `r < t`. -/
noncomputable def bchEvalSlice (n t : ℕ) (x : BitString n) : Bool :=
  if hn : 2 ≤ n then
    let d := Nat.clog 2 n
    have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have hd : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
    (decide ((∑ i : Fin n, if x i then (1 : ZMod 2) else 0) = 0)) &&
      (List.range t).all fun r =>
        decide ((∑ i : Fin n, if x i then (bchPoint hd0 hd i) ^ (2 * r + 1) else 0) = 0)
  else false

/-- The all-`false` vector is a codeword of `bchEvalSlice n t` for every `n ≥ 2`. -/
theorem bchEvalSlice_all_false {n t : ℕ} (hn : 2 ≤ n) :
    bchEvalSlice n t (fun _ => false) = true := by
  simp only [bchEvalSlice, hn, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, sum_const_zero,
    decide_true, Bool.true_and, List.all_eq_true, List.mem_range]
  intro _ _
  simp

/-- Every weight-1 vector is rejected by `bchEvalSlice n t` (`n ≥ 2`) because it has odd parity. -/
theorem bchEvalSlice_single_true {n t : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    bchEvalSlice n t (Function.update (fun _ : Fin n => false) i true) = false := by
  simp only [bchEvalSlice, hn, ↓reduceDIte]
  have hpar : (∑ j : Fin n,
      if Function.update (fun _ : Fin n => false) i true j then (1 : ZMod 2) else 0) = 1 := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · intro h
      exact absurd (mem_univ _) h
  rw [hpar]
  have h10 : ((1 : ZMod 2) = 0) ↔ False := by decide
  simp [h10]

private theorem sum_ite_add_sum_ite_eq_sum_filter_ne {G : Type*} [AddCommGroup G]
    (h2 : ∀ g : G, g + g = 0) {n : ℕ} (x y : BitString n) (f : Fin n → G) :
    (∑ i : Fin n, if x i then f i else 0) + (∑ i : Fin n, if y i then f i else 0) =
      ∑ i ∈ univ.filter fun i : Fin n => x i ≠ y i, f i := by
  rw [← sum_add_distrib, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  cases hxi : x i <;> cases hyi : y i <;> simp [h2]

/-- Frobenius squaring over `BinaryField d` extends vanishing odd power sums and overall parity on
the difference support `S = {i | x i ≠ y i}` to all powers `0 ≤ m ≤ 2 * t`. -/
private theorem bchEvalSlice_diff_pow_sum_eq_zero {n t : ℕ} (hn : 2 ≤ n)
    {x y : BitString n} (hx : bchEvalSlice n t x = true) (hy : bchEvalSlice n t y = true) :
    let d := Nat.clog 2 n
    have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have hd : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
    ∀ m ≤ 2 * t,
      ∑ i ∈ univ.filter fun i : Fin n => x i ≠ y i, (bchPoint hd0 hd i) ^ m = 0 := by
  intro d hd0 hd
  simp only [bchEvalSlice, hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hx hy
  set S : Finset (Fin n) := univ.filter fun i : Fin n => x i ≠ y i
  have hcharZ2 : ∀ g : ZMod 2, g + g = 0 := fun g => by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hcharF : ∀ g : BinaryField d, g + g = 0 := fun g => by
    rw [← two_mul, show (2 : BinaryField d) = 0 by
      simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (BinaryField d) 2, zero_mul]
  have hparZ2 : ∑ i ∈ S, (1 : ZMod 2) = 0 := by
    rw [← sum_ite_add_sum_ite_eq_sum_filter_ne hcharZ2 x y (fun _ => (1 : ZMod 2)),
      hx.1, hy.1, add_zero]
  have hS0 : ∑ i ∈ S, (1 : BinaryField d) = 0 := by
    simpa only [map_sum, map_one, map_zero] using
      congrArg (algebraMap (ZMod 2) (BinaryField d)) hparZ2
  have hSodd : ∀ r < t, ∑ i ∈ S, (bchPoint hd0 hd i) ^ (2 * r + 1) = 0 := fun r hr => by
    rw [← sum_ite_add_sum_ite_eq_sum_filter_ne hcharF x y
      (fun i => (bchPoint hd0 hd i) ^ (2 * r + 1)), hx.2 r hr, hy.2 r hr, add_zero]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa only [pow_zero] using hS0
    · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · have hstep : ∑ i ∈ S, (bchPoint hd0 hd i) ^ m =
            (∑ i ∈ S, (bchPoint hd0 hd i) ^ (m / 2)) ^ 2 := by
          rw [sum_pow_char 2 S (fun i => (bchPoint hd0 hd i) ^ (m / 2))]
          refine sum_congr rfl fun i _ => ?_
          rw [← pow_mul, show m / 2 * 2 = m by omega]
        rw [hstep, ih (m / 2) (by omega) (by omega), zero_pow (by decide)]
      · rw [show m = 2 * (m / 2) + 1 by omega]
        exact hSodd (m / 2) (by omega)

/-- **Minimum Hamming distance `≥ 2 * t + 2`** for `bchEvalSlice n t` (`n ≥ 2`), via
characteristic-2 Frobenius squaring and Vandermonde invertibility over
`BinaryField (Nat.clog 2 n)`. -/
theorem two_mul_add_one_lt_hammingDist_bchEvalSlice {n t : ℕ} (hn : 2 ≤ n)
    {x y : BitString n} (hx : bchEvalSlice n t x = true) (hy : bchEvalSlice n t y = true)
    (hne : x ≠ y) :
    2 * t + 1 < hammingDist x y := by
  set d : ℕ := Nat.clog 2 n
  have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
  have hd : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
  set S : Finset (Fin n) := univ.filter fun i : Fin n => x i ≠ y i
  have hSall := bchEvalSlice_diff_pow_sum_eq_zero hn hx hy
  by_contra hle
  push Not at hle
  have hScard_le : #S ≤ 2 * t + 1 := by simpa only [hammingDist] using hle
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (funext fun i => by_contra fun hi => ?_)
    have hmem : i ∈ S := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [hemp] at hmem
    exact notMem_empty i hmem
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v : Fin #S → BinaryField d := fun p => bchPoint hd0 hd (e p).val
  have hv_inj : Function.Injective v := fun _ _ hp =>
    e.injective (Subtype.ext (bchPoint_injective hd0 hd hp))
  let V : Matrix (Fin #S) (Fin #S) (BinaryField d) := Matrix.vandermonde v
  have hdet : V.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hmul : V.transpose.mulVec (fun _ : Fin #S => (1 : BinaryField d)) = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
      mul_one, Pi.zero_apply]
    have hsum_eq : (∑ p : Fin #S, v p ^ j.val) = ∑ i ∈ S, (bchPoint hd0 hd i) ^ j.val := by
      rw [← sum_attach S (fun i => (bchPoint hd0 hd i) ^ j.val)]
      exact Fintype.sum_equiv e (fun p => v p ^ j.val)
        (fun s => (bchPoint hd0 hd s.val) ^ j.val) (fun _ => rfl)
    rw [hsum_eq]
    exact hSall j.val (by omega)
  have hvec : (fun _ : Fin #S => (1 : BinaryField d)) = 0 := by
    have hinv := congrArg (V.transpose⁻¹.mulVec) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V.transpose (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact one_ne_zero (congrFun hvec ⟨0, hSne.card_pos⟩)

/-- The `𝔽₂`-linear syndrome map defining `bchEvalSlice n t`. -/
private noncomputable def bchSyndromeHom {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d) (t : ℕ) :
    (Fin n → ZMod 2) →+ (ZMod 2 × (Fin t → BinaryField d)) where
  toFun v := (∑ i : Fin n, v i, fun r => ∑ i : Fin n, v i • (bchPoint hd0 hd i) ^ (2 * r.val + 1))
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp [add_smul, sum_add_distrib]

/-- For any additive homomorphism `L : α →+ β` between finite groups, every fiber has size at most
`#ker L`, so `|α| ≤ |β| * #ker L`. -/
private theorem card_le_card_mul_ker {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Fintype α] [Fintype β] [DecidableEq β] (L : α →+ β) :
    Fintype.card α ≤ Fintype.card β * #(univ.filter fun v : α => L v = 0) := by
  have hfiber : ∀ y : β, #(univ.filter fun v : α => L v = y) ≤
      #(univ.filter fun v : α => L v = 0) := fun y => by
    by_cases hne : (univ.filter fun v : α => L v = y).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hv₀eq : L v₀ = y := (mem_filter.mp hv₀).2
      refine card_le_card_of_injOn (fun v => v - v₀) (fun v hv => ?_)
        (fun _ _ _ _ huw => sub_left_injective huw)
      exact mem_filter.mpr ⟨mem_univ _, by rw [map_sub, (mem_filter.mp hv).2, hv₀eq, sub_self]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hpart := card_eq_sum_card_fiberwise (f := L) (s := (univ : Finset α))
    (t := (univ : Finset β)) (fun _ _ => mem_univ _)
  calc Fintype.card α
      = ∑ y : β, #(univ.filter fun v : α => L v = y) := by simpa only [card_univ] using hpart
    _ ≤ ∑ _y : β, #(univ.filter fun v : α => L v = 0) := sum_le_sum fun y _ => hfiber y
    _ = Fintype.card β * #(univ.filter fun v : α => L v = 0) := by
        rw [sum_const, card_univ, smul_eq_mul]

/-- **Codeword count lower bound**: `bchEvalSlice n t` (`n ≥ 2`) has at least
`2 ^ n / 2 ^ (Nat.clog 2 n * t + 1)` codewords. -/
theorem two_pow_le_card_bchEvalSlice_mul {n t : ℕ} (hn : 2 ≤ n) :
    2 ^ n ≤ #(univ.filter fun x : BitString n => bchEvalSlice n t x = true) *
      2 ^ (Nat.clog 2 n * t + 1) := by
  classical
  set d : ℕ := Nat.clog 2 n
  have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
  have hd : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
  let L := bchSyndromeHom hd0 hd t
  have htot := card_le_card_mul_ker L
  have hcard_dom : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard_cod : Fintype.card (ZMod 2 × (Fin t → BinaryField d)) = 2 ^ (d * t + 1) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, BinaryField.card hd0, Fintype.card_fin,
      ← pow_mul, ← pow_succ']
  let e : BitString n ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ => bitEquiv.symm.toEquiv
  have hker_eq : #(univ.filter fun v : Fin n → ZMod 2 => L v = 0) =
      #(univ.filter fun x : BitString n => bchEvalSlice n t x = true) := by
    refine (card_equiv e fun x => ?_).symm
    simp only [mem_filter, mem_univ, true_and, bchEvalSlice, hn, ↓reduceDIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, L, bchSyndromeHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]
    have hbit : ∀ i : Fin n, e x i = if x i then (1 : ZMod 2) else 0 := fun i => by
      change bitEquiv.symm (x i) = if x i then (1 : ZMod 2) else 0
      cases x i <;> rfl
    have hsmul : ∀ (i : Fin n) (a : BinaryField d),
        (if x i = true then (1 : ZMod 2) else 0) • a = if x i = true then a else 0 := fun i a => by
      cases x i <;> simp
    simp only [hbit, hsmul]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun r => h2 r.val r.isLt⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun r hr => h2 ⟨r, hr⟩⟩⟩
  rw [hcard_dom, hcard_cod, hker_eq, mul_comm] at htot
  exact htot

/-! ### Polarity Multiplexing and `Σ₃^k` / `Π₃^k` Reduction -/

/-- Polarity-multiplexed BCH slice: bit `0` selects `bchEvalSlice` (`false`) vs
`!bchEvalSlice` (`true`). -/
@[expose] noncomputable def muxBchEvalSlice (n : ℕ) (t : ℕ → ℕ) (x : BitString n) : Bool :=
  if hn : 3 ≤ n then
    let xTail : BitString (n - 1) := fun i => x ⟨i.val + 1, by omega⟩
    xor (x ⟨0, by omega⟩) (bchEvalSlice (n - 1) (t (n - 1)) xTail)
  else false

/-- Language packaging `muxBchEvalSlice` across all input lengths. -/
noncomputable def muxBchEvalLang (t : ℕ → ℕ) : Language Bool :=
  Language.ofSlices fun n => muxBchEvalSlice n t

/-- The `n`-bit slice of `muxBchEvalLang t` is `muxBchEvalSlice n t`. -/
@[simp] theorem slice_muxBchEvalLang (t : ℕ → ℕ) (n : ℕ) :
    (muxBchEvalLang t).slice n = muxBchEvalSlice n t :=
  Language.slice_ofSlices _ n

/-- Explicit designed-distance parameter `t(m) = ⌊√(m / (⌈log₂ m⌉ + 1))⌋` balancing BCH
redundancy `d * t` against PPSZ depth-truncation loss `m / t`. -/
@[expose] def ppszBchParam (m : ℕ) : ℕ :=
  Nat.sqrt (m / (Nat.clog 2 m + 1))

private def restrictZeroClause {m : ℕ} (b : Bool) (c : Clause (Fin (m + 1))) :
    Option (Clause (Fin m)) :=
  if c.any fun l => (l.fst == (0 : Fin (m + 1))) && (l.snd == b) then
    none
  else
    some (c.filterMap fun l => l.fst.cases none fun i => some (i, l.snd))

private def restrictZeroCNF {m : ℕ} (b : Bool) (F : CNF (Fin (m + 1))) : CNF (Fin m) :=
  F.filterMap (restrictZeroClause b)

private theorem restrictZeroCNF_width_le {m k : ℕ} (b : Bool) {F : CNF (Fin (m + 1))}
    (hlen : ∀ c ∈ F, c.length ≤ k) :
    ∀ c' ∈ restrictZeroCNF b F, c'.length ≤ k := by
  intro c' hc'
  obtain ⟨c, hc, hres⟩ := List.mem_filterMap.mp hc'
  simp only [restrictZeroClause] at hres
  split_ifs at hres with hsat
  rw [← Option.some.inj hres]
  exact (List.length_filterMap_le _ _).trans (hlen c hc)

private theorem eval_restrictZeroCNF {m : ℕ} (b : Bool) (F : CNF (Fin (m + 1))) (y : BitString m) :
    (restrictZeroCNF b F).eval y = F.eval (Fin.cons b y) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    by_cases hsat : c.any (fun l => (l.fst == (0 : Fin (m + 1))) && (l.snd == b)) = true
    · obtain ⟨l, hl, hcond⟩ := List.any_eq_true.mp hsat
      rw [Bool.and_eq_true, beq_iff_eq, Bool.beq_to_eq] at hcond
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, by rw [hcond.1, Fin.cons_zero, hcond.2]⟩
    · have hc' : c.filterMap (fun l => l.fst.cases none fun i => some (i, l.snd)) ∈
          restrictZeroCNF b F :=
        List.mem_filterMap.mpr ⟨c, hc, by simp [restrictZeroClause, hsat]⟩
      obtain ⟨l', hl', hl'eq⟩ := (Clause.eval_eq_true_iff _ _).mp (h _ hc')
      obtain ⟨l, hl, hmap⟩ := List.mem_filterMap.mp hl'
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, ?_⟩
      cases hv : l.fst using Fin.cases with
      | zero => simp [hv] at hmap
      | succ i =>
        simp only [hv, Fin.cases_succ, Option.some.injEq] at hmap
        rw [← hmap] at hl'eq
        simpa only [Fin.cons_succ] using hl'eq
  · intro h c' hc'
    obtain ⟨c, hc, hres⟩ := List.mem_filterMap.mp hc'
    simp only [restrictZeroClause] at hres
    split_ifs at hres with hsat
    rw [← Option.some.inj hres, Clause.eval_eq_true_iff]
    obtain ⟨l, hl, hleq⟩ := (Clause.eval_eq_true_iff _ _).mp (h c hc)
    cases hv : l.fst using Fin.cases with
    | zero =>
      exfalso
      apply hsat
      rw [List.any_eq_true]
      refine ⟨l, hl, ?_⟩
      rw [hv, Fin.cons_zero] at hleq
      simp [hv, hleq]
    | succ i =>
      rw [hv, Fin.cons_succ] at hleq
      exact ⟨(i, l.snd), List.mem_filterMap.mpr ⟨l, hl, by simp [hv]⟩, hleq⟩

/-- Fixing variable `0` of `f : BitString (m + 1) → Bool` to `b` cannot increase `Σ₃^k` size. -/
private theorem sigmaThreeSize_cons_le {m k : ℕ} (hk : 1 ≤ k) (b : Bool)
    (f : BitString (m + 1) → Bool) :
    sigmaThreeSize k (fun y => f (Fin.cons b y)) ≤ sigmaThreeSize k f := by
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize hk f
  have hres : IsSigmaThree k (fun y => f (Fin.cons b y)) (Fs.map (restrictZeroCNF b)) := by
    refine ⟨fun F' hF' c' hc' => ?_, fun y => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hF'
      exact restrictZeroCNF_width_le b (hFs.1 F hF) c' hc'
    · dsimp only
      rw [hFs.2 (Fin.cons b y), List.any_map]
      congr 1
      funext F
      exact (eval_restrictZeroCNF b F y).symm
  calc sigmaThreeSize k (fun y => f (Fin.cons b y))
      ≤ (Fs.map (restrictZeroCNF b)).length := sigmaThreeSize_le_length hres
    _ = sigmaThreeSize k f := by rw [List.length_map, hlen]

/-- Restricting the polarity bit of `muxBchEvalSlice n t` to `false` or `true` bounds both
`Σ₃^k` and `Π₃^k` below by `sigmaThreeSize k (bchEvalSlice (n - 1) (t (n - 1)))` for every
`k ≥ 1`. -/
theorem sigmaThreeSize_bchEvalSlice_le_min_mux {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (t : ℕ → ℕ) :
    sigmaThreeSize k (bchEvalSlice (n - 1) (t (n - 1))) ≤
      min (sigmaThreeSize k (muxBchEvalSlice n t)) (piThreeSize k (muxBchEvalSlice n t)) := by
  cases n with
  | zero => omega
  | succ m =>
    change sigmaThreeSize k (bchEvalSlice m (t m)) ≤
      min (sigmaThreeSize k (muxBchEvalSlice (m + 1) t))
        (piThreeSize k (muxBchEvalSlice (m + 1) t))
    have hcons (b : Bool) (y : BitString m) :
        muxBchEvalSlice (m + 1) t (Fin.cons (α := fun _ => Bool) b y) =
          xor b (bchEvalSlice m (t m) y) := by
      unfold muxBchEvalSlice
      rw [dite_eq_left hn]
      have htail : (fun i : Fin m =>
          Fin.cons (α := fun _ => Bool) b y ⟨i.val + 1, by omega⟩) = y :=
        funext fun i => Fin.cons_succ (α := fun _ => Bool) b y i
      change xor (Fin.cons (α := fun _ => Bool) b y ⟨0, by omega⟩)
        (bchEvalSlice m (t m) (fun i : Fin m =>
          Fin.cons (α := fun _ => Bool) b y ⟨i.val + 1, by omega⟩)) =
        xor b (bchEvalSlice m (t m) y)
      rw [htail]
      rfl
    refine le_min ?_ ?_
    · have hf : bchEvalSlice m (t m) = fun y => muxBchEvalSlice (m + 1) t (Fin.cons false y) :=
        funext fun y => by rw [hcons false y, Bool.false_xor]
      rw [hf]
      exact sigmaThreeSize_cons_le hk false (muxBchEvalSlice (m + 1) t)
    · rw [piThreeSize_eq_sigmaThreeSize_not]
      have ht : bchEvalSlice m (t m) =
          fun y => !muxBchEvalSlice (m + 1) t (Fin.cons true y) :=
        funext fun y => by rw [hcons true y, Bool.true_xor, Bool.not_not]
      rw [ht]
      exact sigmaThreeSize_cons_le hk true (fun x => !muxBchEvalSlice (m + 1) t x)

/-! ### Polynomial-Time Decidability via `BinaryField.fieldTable` and `powerWord` -/

private theorem fieldOfBits_bits_eq_bchPoint {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d)
    (i : Fin n) :
    BinaryField.fieldOfBits (BinaryField.basis hd0) i.val.bits = bchPoint hd0 hd i := by
  apply (BinaryField.equivBits hd0).injective
  funext j
  rw [BinaryField.equivBits_fieldOfBits hd0, Turing.MultiTapeTM.BinarySub.bits_getD]
  simp only [bchPoint, BinaryField.equivFin, Equiv.symm_trans_apply]
  change i.val.testBit j.val =
    BinaryField.equivBits hd0
      ((BinaryField.equivBits hd0).symm ((BitString.equivFin d).symm ⟨i.val, _⟩)) j
  rw [AddEquiv.apply_symm_apply, BitString.equivFin_symm_apply]

private theorem sum_ite_zmod_two_eq_count (xs : List Bool) :
    (∑ i : Fin xs.length, if xs[i] then (1 : ZMod 2) else 0) = ((xs.count true : ℕ) : ZMod 2) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have hsplit : (∑ i : Fin (b :: xs).length, if (b :: xs)[i] then (1 : ZMod 2) else 0) =
        (if b then (1 : ZMod 2) else 0) +
          ∑ i : Fin xs.length, if xs[i] then (1 : ZMod 2) else 0 :=
      Fin.sum_univ_succ (n := xs.length)
        (fun i : Fin (xs.length + 1) => if (b :: xs)[i] then (1 : ZMod 2) else 0)
    rw [hsplit, ih, List.count_cons]
    cases b <;> simp [add_comm]

private theorem fieldOfBits_eq_zero_iff_all_not {d : ℕ} (hd0 : d ≠ 0) {w : List Bool}
    (hw : w.length = d) :
    BinaryField.fieldOfBits (BinaryField.basis hd0) w = 0 ↔ w.all (fun b => !b) = true := by
  constructor
  · intro h0
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hget := congrFun (congrArg (BinaryField.equivBits hd0) h0) ⟨j, hw ▸ hj⟩
    rw [BinaryField.equivBits_fieldOfBits hd0, map_zero, Pi.zero_apply, Bool.zero_eq_false,
      List.getD_eq_getElem w false hj] at hget
    simp [hget]
  · intro hall
    apply (BinaryField.equivBits hd0).injective
    funext j
    rw [BinaryField.equivBits_fieldOfBits hd0, map_zero, Pi.zero_apply, Bool.zero_eq_false]
    have hj : j.val < w.length := hw ▸ j.isLt
    rw [List.getD_eq_getElem w false hj]
    have hnot := (List.all_eq_true.mp hall) _ (List.getElem_mem hj)
    simpa only [Bool.not_eq_true'] using hnot

private def bchSyndromeTerm (tab : List (List (List Bool))) (xs : List Bool) (r i : ℕ) :
    List Bool :=
  if xs.getD i false then BinaryField.powerWord tab i.bits (2 * r + 1) else []

private def bchSyndromeZero (xs : List Bool) (r : ℕ) : Bool :=
  let d := Nat.clog 2 xs.length
  (Cslib.BitString.listXor d
    ((List.range xs.length).map (bchSyndromeTerm (BinaryField.fieldTable d) xs r))).all
    fun b => !b

private def bchEvalList (tv : ℕ) (xs : List Bool) : Bool :=
  if xs.length < 2 then false
  else decide (xs.count true % 2 = 0) && (List.range tv).all (bchSyndromeZero xs)

private def muxBchEvalList (t : ℕ → ℕ) (w : List Bool) : Bool :=
  if w.length < 3 then false
  else xor (w.headD false) (bchEvalList (t (w.length - 1)) w.tail)

private theorem bchEvalList_eq_bchEvalSlice (tv : ℕ) (xs : List Bool) :
    bchEvalList tv xs = bchEvalSlice xs.length tv (fun i => xs[i]) := by
  by_cases hn : 2 ≤ xs.length
  · have hnotlt : ¬ xs.length < 2 := by omega
    simp only [bchEvalList, bchEvalSlice, hnotlt, ↓reduceIte, hn, ↓reduceDIte]
    set d : ℕ := Nat.clog 2 xs.length
    have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have hd : xs.length ≤ 2 ^ d := Nat.le_pow_clog one_lt_two xs.length
    have hpar : decide (xs.count true % 2 = 0) =
        decide ((∑ i : Fin xs.length, if xs[i] then (1 : ZMod 2) else 0) = 0) := by
      rw [sum_ite_zmod_two_eq_count, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    rw [hpar]
    congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun r _ => ?_
    set sumBits := Cslib.BitString.listXor d
      ((List.range xs.length).map (bchSyndromeTerm (BinaryField.fieldTable d) xs r))
    have hlen : sumBits.length = d := Cslib.BitString.length_listXor d _
    rw [bchSyndromeZero, ← fieldOfBits_eq_zero_iff_all_not hd0 hlen, decide_eq_true_eq]
    have hsum_eq : BinaryField.fieldOfBits (BinaryField.basis hd0) sumBits =
        ∑ i : Fin xs.length, if xs[i] then (bchPoint hd0 hd i) ^ (2 * r + 1) else 0 := by
      rw [BinaryField.fieldOfBits_listXor, List.map_map, List.sum_map_range]
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, bchSyndromeTerm, List.getD_eq_getElem xs false i.isLt]
      change BinaryField.fieldOfBits (BinaryField.basis hd0)
          (if xs[i] = true then BinaryField.powerWord (BinaryField.fieldTable d) i.val.bits
            (2 * r + 1) else []) =
        if xs[i] = true then (bchPoint hd0 hd i) ^ (2 * r + 1) else 0
      split_ifs
      · rw [BinaryField.fieldOfBits_powerWord hd0, fieldOfBits_bits_eq_bchPoint hd0 hd i]
      · exact BinaryField.fieldOfBits_nil (BinaryField.basis hd0)
    rw [hsum_eq]
  · have hlt : xs.length < 2 := by omega
    simp only [bchEvalList, bchEvalSlice, hlt, ↓reduceIte, hn, ↓reduceDIte]

private theorem muxBchEvalList_eq_true_iff (t : ℕ → ℕ) (w : List Bool) :
    muxBchEvalList t w = true ↔ w ∈ muxBchEvalLang t := by
  rw [muxBchEvalLang, Language.mem_ofSlices]
  by_cases hn : 3 ≤ w.length
  · have hnotlt : ¬ w.length < 3 := by omega
    simp only [muxBchEvalList, muxBchEvalSlice, hnotlt, ↓reduceIte, hn, ↓reduceDIte]
    cases w with
    | nil => simp at hn
    | cons b ws =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.headD_cons, List.tail_cons,
        bchEvalList_eq_bchEvalSlice]
      rfl
  · have hlt : w.length < 3 := by omega
    simp only [muxBchEvalList, muxBchEvalSlice, hlt, ↓reduceIte, hn, ↓reduceDIte]

private theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega

private theorem computableInPolyTime_bchSyndromeZero :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : List Bool × ℕ => bchSyndromeZero q.1 q.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  have htab : ComputableInPolyTime
      (fun xs : List Bool => BinaryField.fieldTable (Nat.clog 2 xs.length))
      encBits BinaryField.encTable :=
    BinaryField.computableInPolyTime_fieldTable (by polytime)
      (by growth_poly [fun xs : List Bool => two_pow_clog_le xs.length])
  have hterm : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ =>
        bchSyndromeTerm (BinaryField.fieldTable (Nat.clog 2 q.1.1.length)) q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBits := by
    unfold bchSyndromeTerm
    exact (by polytime : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => q.1.1.getD q.2 false) _ encBool).ite'
      (BinaryField.powerWord_polyTime
        (htab.comp (by polytime))
        (BinaryField.computableInPolyTime_bits_unary.comp (by polytime))
        (by polytime : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => 2 * q.1.2 + 1) _ _))
      (const [])
  have hsum : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        Cslib.BitString.listXor (Nat.clog 2 q.1.length)
          ((List.range q.1.length).map
            (bchSyndromeTerm (BinaryField.fieldTable (Nat.clog 2 q.1.length)) q.1 q.2)))
      (encProd encBits encUnary) encBits :=
    bitsXorWithInput (by polytime) (mapWithInput (by polytime) hterm)
  unfold bchSyndromeZero
  exact bitsAllWithInput hsum (by polytime)

private theorem computableInPolyTime_bchEvalList :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => bchEvalList p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  have hsynd : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.range p.1).all (bchSyndromeZero p.2))
      (encProd encUnary encBits) encBool := by
    have hproj : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => (q.1.2, q.2))
        (encProd (encProd encUnary encBits) encUnary) (encProd encBits encUnary) := by fun_prop
    have hcheck : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ => bchSyndromeZero q.1.2 q.2)
        (encProd (encProd encUnary encBits) encUnary) encBool := by
      simpa only [Function.comp_def] using computableInPolyTime_bchSyndromeZero.comp hproj
    exact allWithInput (encA := encUnary) (by fun_prop) hcheck
  have hpar : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (p.2.count true % 2 = 0))
      (encProd encUnary encBits) encBool := by fun_prop
  have hlt : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (p.2.length < 2))
      (encProd encUnary encBits) encBool := by fun_prop
  have heq : (fun p : ℕ × List Bool => bchEvalList p.1 p.2) =
      fun p => if decide (p.2.length < 2) then false
        else decide (p.2.count true % 2 = 0) && (List.range p.1).all (bchSyndromeZero p.2) :=
    funext fun p => by simp only [bchEvalList, decide_eq_true_eq]
  rw [heq]
  exact hlt.ite' (const false) (bool_and.comp (hpar.prod hsynd))

/-- **Polynomial-time decidability**: if `t` is unary-to-unary polynomial-time computable, then
`muxBchEvalLang t ∈ P Turing.MultiTapeTM.encBits`. -/
theorem muxBchEvalLang_mem_P {t : ℕ → ℕ}
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary) :
    (muxBchEvalLang t : Set (List Bool)) ∈ P Turing.MultiTapeTM.encBits := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  refine ⟨muxBchEvalList t, ?_, fun w => (muxBchEvalList_eq_true_iff t w).symm⟩
  have htail : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits := by
    have heq : (fun w : List Bool => w.tail) = fun w => w.drop 1 :=
      funext fun w => by cases w <;> rfl
    rw [heq]
    polytime
  have hcall : ComputableInPolyTime
      (fun w : List Bool => bchEvalList (t (w.length - 1)) w.tail) encBits encBool :=
    computableInPolyTime_bchEvalList.comp ((ht.comp (by polytime)).prod htail)
  unfold muxBchEvalList
  polytime

/-- `ppszBchParam` is computable in polynomial time on unary counters. -/
theorem computableInPolyTime_ppszBchParam :
    Turing.MultiTapeTM.ComputableInPolyTime ppszBchParam
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  have hdiv : ComputableInPolyTime (fun m : ℕ => m / (Nat.clog 2 m + 1)) encUnary encUnary := by
    polytime
  have hbin : ComputableInPolyTime ppszBchParam encUnary encNat := by
    unfold ppszBchParam
    exact binary_sqrt.comp (unary_to_binary.comp hdiv)
  exact binary_to_unary_bounded hbin id' fun m =>
    (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)

/-! ### Depth-Three Size Lower Bounds Across All Three Regimes -/

private theorem two_rpow_le_min_muxBchEvalLang {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (t : ℕ → ℕ) :
    let m := n - 1
    let d := Nat.clog 2 m
    let τ := t m
    (2 : ℝ) ^ (PPSZ.qbar k (2 * τ + 1) * (m : ℝ) - ((d * τ + 1 : ℕ) : ℝ)) ≤
      (min (sigmaThreeSize k ((muxBchEvalLang t).slice n))
           (piThreeSize k ((muxBchEvalLang t).slice n)) : ℝ) := by
  intro m d τ
  have hm : 2 ≤ m := by omega
  rw [slice_muxBchEvalLang]
  have hmin : (sigmaThreeSize k (bchEvalSlice m τ) : ℝ) ≤
      (min (sigmaThreeSize k (muxBchEvalSlice n t)) (piThreeSize k (muxBchEvalSlice n t)) : ℝ) := by
    exact_mod_cast sigmaThreeSize_bchEvalSlice_le_min_mux (k := k) hn hk t
  refine le_trans ?_ hmin
  have hcard : (2 : ℝ) ^ m ≤
      (#(univ.filter fun x : BitString m => bchEvalSlice m τ x = true) : ℝ) *
        (2 : ℝ) ^ (d * τ + 1) := by
    exact_mod_cast two_pow_le_card_bchEvalSlice_mul (t := τ) hm
  have hcode := card_true_le_sigmaThreeSize_mul_two_rpow (d := 2 * τ + 1) hk (bchEvalSlice m τ)
    (fun x y hx hy hne => two_mul_add_one_lt_hammingDist_bchEvalSlice hm hx hy hne)
  set A : ℝ := (1 - PPSZ.qbar k (2 * τ + 1)) * (m : ℝ)
  set B : ℝ := ((d * τ + 1 : ℕ) : ℝ)
  have hcomb : (2 : ℝ) ^ (m : ℝ) ≤
      (sigmaThreeSize k (bchEvalSlice m τ) : ℝ) * (2 : ℝ) ^ (A + B) := by
    calc (2 : ℝ) ^ (m : ℝ)
        = (2 : ℝ) ^ m := Real.rpow_natCast 2 m
      _ ≤ (#(univ.filter fun x : BitString m => bchEvalSlice m τ x = true) : ℝ) *
            (2 : ℝ) ^ (d * τ + 1) := hcard
      _ ≤ ((sigmaThreeSize k (bchEvalSlice m τ) : ℝ) * (2 : ℝ) ^ A) *
            (2 : ℝ) ^ (d * τ + 1) := mul_le_mul_of_nonneg_right hcode (by positivity)
      _ = (sigmaThreeSize k (bchEvalSlice m τ) : ℝ) * ((2 : ℝ) ^ A * (2 : ℝ) ^ B) := by
          rw [mul_assoc, Real.rpow_natCast]
      _ = (sigmaThreeSize k (bchEvalSlice m τ) : ℝ) * (2 : ℝ) ^ (A + B) := by
          rw [Real.rpow_add zero_lt_two]
  have hexp : (m : ℝ) - (A + B) = PPSZ.qbar k (2 * τ + 1) * (m : ℝ) - B := by
    simp only [A]
    ring
  rw [← hexp, Real.rpow_sub zero_lt_two, div_le_iff₀ (by positivity)]
  exact hcomb

private theorem ppszBchParam_bounds (m : ℕ) :
    let d := Nat.clog 2 m
    let τ := ppszBchParam m
    (τ : ℝ) ≤ Real.sqrt ((m : ℝ) / ((d : ℝ) + 1)) ∧
      Real.sqrt ((m : ℝ) / ((d : ℝ) + 1)) ≤ (τ : ℝ) + 1 := by
  intro d τ
  set q : ℕ := m / (d + 1)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hq_le : (q : ℝ) ≤ (m : ℝ) / ((d : ℝ) + 1) :=
    (le_div_iff₀ hd1).mpr (by exact_mod_cast Nat.div_mul_le_self m (d + 1))
  have hlt_q1 : (m : ℝ) / ((d : ℝ) + 1) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hd1]
    have hnat : m < (q + 1) * (d + 1) := by
      have := Nat.lt_div_mul_add (a := m) (b := d + 1) (Nat.succ_pos d)
      dsimp only [q]
      linarith
    exact_mod_cast hnat
  have hτ_sq_le : (τ : ℝ) ^ 2 ≤ (q : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le q
  have hq_lt_sq : (q : ℝ) + 1 ≤ ((τ : ℝ) + 1) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt q
  exact ⟨(Real.sqrt_sq (Nat.cast_nonneg τ)).symm.trans_le
      (Real.sqrt_le_sqrt (hτ_sq_le.trans hq_le)),
    (Real.sqrt_le_sqrt (hlt_q1.le.trans hq_lt_sq)).trans_eq (Real.sqrt_sq (by positivity))⟩

private theorem bch_redundancy_le_sqrt (m : ℕ) :
    (Nat.clog 2 m : ℝ) * (ppszBchParam m : ℝ) ≤
      Real.sqrt ((m : ℝ) * ((Nat.clog 2 m : ℝ) + 1)) := by
  set D : ℝ := (Nat.clog 2 m : ℝ) + 1
  have hDpos : 0 < D := by positivity
  have h1 : (Nat.clog 2 m : ℝ) * (ppszBchParam m : ℝ) ≤ D * Real.sqrt ((m : ℝ) / D) :=
    mul_le_mul (by linarith) (ppszBchParam_bounds m).1 (Nat.cast_nonneg _) hDpos.le
  refine h1.trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg m), Real.sqrt_mul (Nat.cast_nonneg m)]
  have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  field_simp
  rw [Real.sq_sqrt hDpos.le]
  ring

private theorem clog_add_one_le_two_mul_sqrt {m : ℕ} (hm : 17 ≤ m) :
    (Nat.clog 2 m : ℝ) + 1 ≤ 2 * Real.sqrt (m : ℝ) := by
  set d : ℕ := Nat.clog 2 m
  have hd5 : 5 ≤ d := by
    have : 4 < d := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    omega
  have hsq : (d - 1) ^ 2 < m :=
    (Nat.sq_le_two_pow (by omega)).trans_lt (Nat.pow_pred_clog_lt_self 2 (by omega))
  have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hsq.le))
  have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt (m : ℝ) :=
    (Real.sqrt_sq (by norm_num)).symm.trans_le
      (Real.sqrt_le_sqrt (by exact_mod_cast (show 4 ≤ m by omega)))
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hd_sub
  linarith

private theorem tendsto_sqrt_div_clog_atTop :
    Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) / ((Nat.clog 2 m : ℝ) + 1))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 17 (Nat.ceil ((max B 0) ^ 4) * 4 + 1), fun m hm => ?_⟩
  have hclog := clog_add_one_le_two_mul_sqrt (le_trans (le_max_left _ _) hm)
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 17 ≤ m := le_trans (le_max_left _ _) hm
    positivity
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hdiv : Real.sqrt (m : ℝ) / 2 ≤ (m : ℝ) / ((Nat.clog 2 m : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    calc Real.sqrt (m : ℝ) * ((Nat.clog 2 m : ℝ) + 1)
        ≤ Real.sqrt (m : ℝ) * (2 * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hclog hsqrt_pos.le
      _ = 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
      _ = (m : ℝ) * 2 := by rw [Real.mul_self_sqrt hmpos.le, mul_comm]
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hB4 : (max B 0) ^ 4 * 4 ≤ (m : ℝ) := by
    have hceil : (max B 0) ^ 4 ≤ (Nat.ceil ((max B 0) ^ 4) : ℝ) := Nat.le_ceil _
    have hmN : Nat.ceil ((max B 0) ^ 4) * 4 ≤ m :=
      le_trans (by omega) (le_trans (le_max_right _ _) hm)
    cast_linarith [hmN]
  have hB2 : (max B 0) ^ 2 ≤ Real.sqrt (m : ℝ) / 2 := by
    have hsq : ((max B 0) ^ 2 * 2) ^ 2 ≤ (m : ℝ) := by
      have hid : ((max B 0) ^ 2 * 2) ^ 2 = (max B 0) ^ 4 * 4 := by ring
      linarith
    have h1 : (max B 0) ^ 2 * 2 ≤ Real.sqrt (m : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    linarith
  exact (le_max_left B 0).trans <|
    (Real.sqrt_sq hB0).symm.trans_le (Real.sqrt_le_sqrt (hB2.trans hdiv))

private theorem sqrt_mul_eq_div_sqrt_div {m D : ℝ} (hm : 0 < m) (hD : 0 < D) :
    Real.sqrt (m * D) = m / Real.sqrt (m / D) := by
  rw [Real.sqrt_div hm.le, Real.sqrt_mul hm.le]
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  field_simp
  rw [Real.sq_sqrt hm.le]

/-- **Paturi–Saks–Zane `2 ^ (n - O(√(n log n)))` lower bound for `Σ₃^2` and `Π₃^2`**
(after [PaturiSaksZane2000], proved here for the explicit `P`-uniform language
`muxBchEvalLang ppszBchParam ∈ P encBits` rather than uniform `NC¹`): both `Σ₃^2` and `Π₃^2`
sizes are at least `2 ^ (n - 4 * √(n * (⌈log₂ n⌉ + 1)))` for all sufficiently large `n`. -/
theorem eventually_ppsz_two_near_full_exp :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((n : ℝ) - 4 * Real.sqrt ((n : ℝ) * (Nat.clog 2 n + 1 : ℝ))) ≤
        (min (sigmaThreeSize 2 ((muxBchEvalLang ppszBchParam).slice n))
             (piThreeSize 2 ((muxBchEvalLang ppszBchParam).slice n)) : ℝ) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (two_rpow_le_min_muxBchEvalLang (k := 2) hn (by decide) ppszBchParam)
  set m : ℕ := n - 1
  set D : ℝ := (Nat.clog 2 m : ℝ) + 1
  have hDpos : 0 < D := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by cast_linarith [show 2 ≤ m by omega]
  have hsqrt_mD : Real.sqrt ((m : ℝ) * D) ≤ Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) := by
    have hmn : m ≤ n := by omega
    have hdn : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hmn
    exact Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hmn) (by cast_linarith [hdn])
      hDpos.le (by positivity))
  have hterm1 : (m : ℝ) / (2 * ((ppszBchParam m : ℝ) + 1)) ≤ Real.sqrt ((m : ℝ) * D) / 2 := by
    have hsq_pos : 0 < Real.sqrt ((m : ℝ) / D) := Real.sqrt_pos.mpr (div_pos hmpos hDpos)
    have hdiv1 : (m : ℝ) / (2 * ((ppszBchParam m : ℝ) + 1)) ≤
        (m : ℝ) / (2 * Real.sqrt ((m : ℝ) / D)) :=
      div_le_div_of_nonneg_left hmpos.le (by positivity) (by linarith [(ppszBchParam_bounds m).2])
    refine hdiv1.trans_eq ?_
    rw [sqrt_mul_eq_div_sqrt_div hmpos hDpos]
    ring
  have hterm2 := bch_redundancy_le_sqrt m
  have htwo_le : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) := by
    have hclog_ge : 2 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    have hprod : (4 : ℝ) ≤ (n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) := by cast_nlinarith [hn, hclog_ge]
    exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  rw [PPSZ.qbar_two]
  have hq2 : (((2 * ppszBchParam m + 1 : ℕ) : ℝ) / (((2 * ppszBchParam m + 1 : ℕ) : ℝ) + 1)) *
      (m : ℝ) = (m : ℝ) - (m : ℝ) / (2 * ((ppszBchParam m : ℝ) + 1)) := by
    have hτ1 : (ppszBchParam m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hq2]
  have hmcast : m + 1 = n := by omega
  cast_linarith [hmcast]

/-- **Paturi–Pudlák–Saks–Zane `2 ^ ((μ_k / (k - 1) - ε) * n)` lower bound for fixed `k ≥ 3`**
(instantiating [PaturiPudlakSaksZane2005, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)] on
the explicit `P`-uniform language `muxBchEvalLang ppszBchParam ∈ P encBits`): for every fixed
`k ≥ 3` and `ε > 0`, both `Σ₃^k` and `Π₃^k` sizes are at least
`2 ^ ((PPSZ.mu k / (k - 1) - ε) * n)` for all sufficiently large `n`. -/
theorem eventually_ppsz_fixed_width (k : ℕ) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((PPSZ.mu k / ((k : ℝ) - 1) - ε) * (n : ℝ)) ≤
        (min (sigmaThreeSize k ((muxBchEvalLang ppszBchParam).slice n))
             (piThreeSize k ((muxBchEvalLang ppszBchParam).slice n)) : ℝ) := by
  have hk2 : 2 ≤ k := by omega
  have hmu_nonneg : 0 ≤ PPSZ.mu k / ((k : ℝ) - 1) := by
    rw [← PPSZ.integral_R hk2]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ hr => PPSZ.R_nonneg hr
  have hev_sq : ∀ᶠ n : ℕ in atTop,
      6 / ε ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) / ((Nat.clog 2 (n - 1) : ℝ) + 1)) :=
    (tendsto_sub_atTop_nat 1).eventually ((tendsto_atTop.mp tendsto_sqrt_div_clog_atTop) (6 / ε))
  have hev_n_big : ∀ᶠ n : ℕ in atTop,
      PPSZ.mu k / ((k : ℝ) - 1) + 1 ≤ (ε / 3) * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop
      (Nat.ceil ((PPSZ.mu k / ((k : ℝ) - 1) + 1) / (ε / 3)))] with n hn
    have hceil : (PPSZ.mu k / ((k : ℝ) - 1) + 1) / (ε / 3) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp hceil]
  filter_upwards [eventually_ge_atTop 18, hev_sq, hev_n_big] with n hn hsqn hnbig
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (two_rpow_le_min_muxBchEvalLang (n := n) (k := k) (by omega) (by omega) ppszBchParam)
  set m : ℕ := n - 1
  set τ : ℕ := ppszBchParam m
  have htrunc := PPSZ.mu_div_sub_qbar_le_eps hk (show 1 ≤ 2 * τ + 1 by omega)
  have hτ1 : 6 / ε ≤ (τ : ℝ) + 1 := hsqn.trans (ppszBchParam_bounds m).2
  have hloss1 : 3 / ((((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2) ≤ ε / 3 := by
    have hden_ge : 2 * ((τ : ℝ) + 1) ≤ (((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2 := by
      cast_nlinarith [hk]
    have hden_pos : 0 < (((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2 := by
      linarith [show (0 : ℝ) < 2 * ((τ : ℝ) + 1) by positivity]
    have h12 : 9 / ε ≤ (((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2 := by
      have h912 : 9 / ε ≤ 12 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have : 12 / ε ≤ 2 * ((τ : ℝ) + 1) := by linarith [show (12 : ℝ) / ε = 2 * (6 / ε) by ring]
      linarith
    rw [div_le_iff₀ hden_pos]
    have h9 : 3 ≤ (ε / 3) * (9 / ε) := by
      field_simp
      norm_num
    nlinarith
  have hd_le_m : (Nat.clog 2 m : ℝ) * (τ : ℝ) ≤ (ε / 3) * (n : ℝ) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by cast_linarith [show 2 ≤ m by omega]
    have hdtau : (Nat.clog 2 m : ℝ) * (τ : ℝ) ≤
        (m : ℝ) / Real.sqrt ((m : ℝ) / ((Nat.clog 2 m : ℝ) + 1)) :=
      (bch_redundancy_le_sqrt m).trans_eq (sqrt_mul_eq_div_sqrt_div hmpos (by positivity))
    have hdiv_le := (div_le_div_of_nonneg_left hmpos.le (by positivity) hsqn).trans_eq
      (show (m : ℝ) / (6 / ε) = (ε / 6) * (m : ℝ) by field_simp)
    cast_nlinarith [show m ≤ n by omega]
  have hmul_m : (PPSZ.mu k / ((k : ℝ) - 1) - ε / 3) * (m : ℝ) ≤
      PPSZ.qbar k (2 * τ + 1) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
  cast_nlinarith [show m + 1 = n by omega]

/-- Combining `PPSZ.pi_sq_div_six_mul_le_mu_div` and `PPSZ.mu_div_sub_qbar_le_eps` yields
`(π ^ 2 / 6 - ε / 2) / (k - 1) ≤ PPSZ.qbar k (2 * τ + 1)` once `k` and `τ` are large enough. -/
private theorem qbar_growing_lb {k τ : ℕ} {ε : ℝ} (hε : 0 < ε) (hk : 3 ≤ k)
    (hk_big : 8 / ε ≤ (k : ℝ)) (hτ_big : 12 / ε ≤ (τ : ℝ)) :
    (Real.pi ^ 2 / 6 - ε / 2) / ((k : ℝ) - 1) ≤ PPSZ.qbar k (2 * τ + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith [hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by cast_linarith [hk]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hmu := PPSZ.pi_sq_div_six_mul_le_mu_div (by omega : 2 ≤ k)
  have htrunc := PPSZ.mu_div_sub_qbar_le_eps hk (show 1 ≤ 2 * τ + 1 by omega)
  have herr1 : (Real.pi ^ 2 / 6 - ε / 4) / ((k : ℝ) - 1) ≤ Real.pi ^ 2 / (6 * (k : ℝ)) := by
    have hpi_k : Real.pi ^ 2 / 6 ≤ (ε / 4) * (k : ℝ) := by
      have h8 := (div_le_iff₀ hε).mp hk_big
      linarith
    rw [div_le_div_iff₀ hk1 (by positivity)]
    nlinarith
  have herr2 : 3 / ((((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2) ≤
      (ε / 4) / ((k : ℝ) - 1) := by
    have hden_ge : (τ : ℝ) * ((k : ℝ) - 1) ≤ (((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2 := by
      cast_nlinarith [hk]
    have hτpos : (0 : ℝ) < τ := lt_of_lt_of_le (by positivity) hτ_big
    have hstep : 3 / ((((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2) ≤
        3 / ((τ : ℝ) * ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    refine hstep.trans ?_
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hk1.le
    rw [div_le_iff₀ hτpos]
    linarith [(div_le_iff₀ hε).mp hτ_big]
  have hsplit : (Real.pi ^ 2 / 6 - ε / 4) / ((k : ℝ) - 1) - (ε / 4) / ((k : ℝ) - 1) =
      (Real.pi ^ 2 / 6 - ε / 2) / ((k : ℝ) - 1) := by ring
  linarith

/-- Under `k * √(⌈log₂ n⌉ + 1) ≤ (ε / 8) * √n`, the BCH redundancy `d * τ + 1` on `n - 1` bits is
at most `(ε / 4) * (n / (k - 1))`. -/
private theorem bch_redundancy_div_le {n k : ℕ} {ε : ℝ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    (ho : (k : ℝ) * Real.sqrt ((Nat.clog 2 n : ℝ) + 1) ≤ (ε / 8) * Real.sqrt (n : ℝ)) :
    ((Nat.clog 2 (n - 1) * ppszBchParam (n - 1) + 1 : ℕ) : ℝ) ≤
      (ε / 4) * ((n : ℝ) / ((k : ℝ) - 1)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith [hk]
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmn : n - 1 ≤ n := Nat.sub_le n 1
  have hdn : Nat.clog 2 (n - 1) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hmn
  have hdtau : (Nat.clog 2 (n - 1) : ℝ) * (ppszBchParam (n - 1) : ℝ) ≤
      Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) :=
    (bch_redundancy_le_sqrt (n - 1)).trans (Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hmn)
      (by cast_linarith [hdn]) (by positivity) hnpos.le))
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) :=
    Real.one_le_sqrt.mpr (by cast_nlinarith [hn])
  have hmul_k : ((k : ℝ) - 1) * ((Nat.clog 2 (n - 1) : ℝ) * (ppszBchParam (n - 1) : ℝ) + 1) ≤
      (ε / 4) * (n : ℝ) :=
    calc ((k : ℝ) - 1) * ((Nat.clog 2 (n - 1) : ℝ) * (ppszBchParam (n - 1) : ℝ) + 1)
        ≤ (k : ℝ) * (2 * Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1))) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 2 * ((k : ℝ) * Real.sqrt ((Nat.clog 2 n : ℝ) + 1)) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul hnpos.le]
          ring
      _ ≤ 2 * ((ε / 8) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by gcongr
      _ = (ε / 4) * (n : ℝ) := by
          rw [show 2 * ((ε / 8) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
            (ε / 4) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
            Real.mul_self_sqrt hnpos.le]
  push_cast
  rw [mul_div_assoc', le_div_iff₀ hk1, mul_comm]
  exact hmul_k

/-- **Growing-width Euler `π² / 6` lower bound on `muxBchEvalLang ppszBchParam ∈ P encBits`**
(combining [PaturiPudlakSaksZane2005, Section 5, Theorem 5 and proof of Theorem 6 (p. 363)] in the
bounded-width regime): for any `k n → ∞` with `k n * √(⌈log₂ n⌉ + 1) = o(√n)` and any `ε > 0`,
both `Σ₃^{k n}` and `Π₃^{k n}` sizes are at least `2 ^ ((π ^ 2 / 6 - ε) * (n / (k n - 1)))` for
all sufficiently large `n`. -/
theorem eventually_ppsz_growing_width_pi_sq_div_six {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hko : (fun n => (k n : ℝ) * Real.sqrt (Nat.clog 2 n + 1 : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((Real.pi ^ 2 / 6 - ε) * ((n : ℝ) / ((k n : ℝ) - 1))) ≤
        (min (sigmaThreeSize (k n) ((muxBchEvalLang ppszBchParam).slice n))
             (piThreeSize (k n) ((muxBchEvalLang ppszBchParam).slice n)) : ℝ) := by
  have hev_k : ∀ᶠ n : ℕ in atTop, max 3 (Nat.ceil (8 / ε)) ≤ k n := (tendsto_atTop.mp hk) _
  have hev_sq : ∀ᶠ n : ℕ in atTop,
      12 / ε + 1 ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) / ((Nat.clog 2 (n - 1) : ℝ) + 1)) :=
    (tendsto_sub_atTop_nat 1).eventually ((tendsto_atTop.mp tendsto_sqrt_div_clog_atTop) _)
  have hev_o : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ) * Real.sqrt ((Nat.clog 2 n : ℝ) + 1) ≤ (ε / 8) * Real.sqrt (n : ℝ) := by
    filter_upwards [hko.bound (by positivity : 0 < ε / 8)] with n hn
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have hev_n : ∀ᶠ n : ℕ in atTop, max 18 (Nat.ceil (4 * (Real.pi ^ 2 / 6) / ε) + 1) ≤ n :=
    eventually_ge_atTop _
  filter_upwards [hev_k, hev_sq, hev_o, hev_n] with n hkn hsqn hon hn
  have hn3 : 3 ≤ n := le_trans (by omega) (le_trans (le_max_left _ _) hn)
  have hk3 : 3 ≤ k n := le_trans (le_max_left _ _) hkn
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (two_rpow_le_min_muxBchEvalLang (k := k n) hn3 (by omega) ppszBchParam)
  have hk1 : (0 : ℝ) < (k n : ℝ) - 1 := by cast_linarith [hk3]
  have hqbar_lb := qbar_growing_lb (τ := ppszBchParam (n - 1)) hε hk3
    ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hkn))
    (by linarith [hsqn.trans (ppszBchParam_bounds (n - 1)).2])
  have herr3 : Real.pi ^ 2 / 6 ≤ (ε / 4) * (n : ℝ) := by
    have h1 : Nat.ceil (4 * (Real.pi ^ 2 / 6) / ε) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn)
    have h2 : 4 * (Real.pi ^ 2 / 6) / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith [(div_le_iff₀ hε).mp h2]
  have herr4 := bch_redundancy_div_le hn3 hk3 hon
  have hmul_m := mul_le_mul_of_nonneg_right hqbar_lb (Nat.cast_nonneg (n - 1))
  have hpi_div : (Real.pi ^ 2 / 6) / ((k n : ℝ) - 1) ≤ (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right herr3 hk1.le
  have hsplit : (Real.pi ^ 2 / 6 - ε / 2) / ((k n : ℝ) - 1) * ((n - 1 : ℕ) : ℝ) =
      (Real.pi ^ 2 / 6 - ε / 2) * ((n : ℝ) / ((k n : ℝ) - 1)) -
        (Real.pi ^ 2 / 6) / ((k n : ℝ) - 1) + (ε / 2) / ((k n : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hε2_pos : 0 ≤ (ε / 2) / ((k n : ℝ) - 1) := by positivity
  linarith [show (Real.pi ^ 2 / 6 - ε) * ((n : ℝ) / ((k n : ℝ) - 1)) =
    (Real.pi ^ 2 / 6 - ε / 2) * ((n : ℝ) / ((k n : ℝ) - 1)) -
      (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) - (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) by ring]

/-- **Unified single-language `P` lower bound across all three depth-3 regimes**: a single
language `L ∈ P Turing.MultiTapeTM.encBits` (witnessed by `muxBchEvalLang ppszBchParam`)
simultaneously attains the `k = 2` near-full-exponential bound ([PaturiSaksZane2000]), the fixed
`k ≥ 3` PPSZ bound for every `k ≥ 3` and `ε > 0` ([PaturiPudlakSaksZane2005, Section 5,
Theorem 5]), and the growing-width Euler `π² / 6` bound for every `k n → ∞` with
`k n * √(⌈log₂ n⌉ + 1) = o(√n)` and `ε > 0`. -/
theorem exists_mem_P_sigmaThree_piThree_ppsz :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P Turing.MultiTapeTM.encBits ∧
      (∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ ((n : ℝ) - 4 * Real.sqrt ((n : ℝ) * (Nat.clog 2 n + 1 : ℝ))) ≤
          (min (sigmaThreeSize 2 (L.slice n)) (piThreeSize 2 (L.slice n)) : ℝ)) ∧
      (∀ (k : ℕ), 3 ≤ k → ∀ {ε : ℝ}, 0 < ε →
        ∀ᶠ n : ℕ in atTop,
          (2 : ℝ) ^ ((PPSZ.mu k / ((k : ℝ) - 1) - ε) * (n : ℝ)) ≤
            (min (sigmaThreeSize k (L.slice n)) (piThreeSize k (L.slice n)) : ℝ)) ∧
      (∀ {k : ℕ → ℕ}, Tendsto k atTop atTop →
        ((fun n => (k n : ℝ) * Real.sqrt (Nat.clog 2 n + 1 : ℝ)) =o[atTop]
          fun n => Real.sqrt (n : ℝ)) →
        ∀ {ε : ℝ}, 0 < ε →
          ∀ᶠ n : ℕ in atTop,
            (2 : ℝ) ^ ((Real.pi ^ 2 / 6 - ε) * ((n : ℝ) / ((k n : ℝ) - 1))) ≤
              (min (sigmaThreeSize (k n) (L.slice n))
                   (piThreeSize (k n) (L.slice n)) : ℝ)) :=
  ⟨muxBchEvalLang ppszBchParam,
   muxBchEvalLang_mem_P computableInPolyTime_ppszBchParam,
   eventually_ppsz_two_near_full_exp,
   fun k hk _ hε => eventually_ppsz_fixed_width k hk hε,
   fun hk hko _ hε => eventually_ppsz_growing_width_pi_sq_div_six hk hko hε⟩

end Cslib.Circuits.Boolean.DepthThree
