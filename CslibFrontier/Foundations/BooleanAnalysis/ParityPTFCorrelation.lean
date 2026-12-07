/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aspnes–Beigel–Furst–Rudich PTF correlation bounds against parity

Every real polynomial `P ∈ lowDegree ℝ (Fin n) d` of degree at most `d` strictly agrees in sign
with `parity n` on at most `2 ^ n - #{S : Finset (Fin n) | #S ≤ m}` inputs whenever
`2 * m + d < n` (`BitString.card_agree_parity_le_sub_of_mem_lowDegree`)
[AspnesBeigelFurstRudich1994].

The proof is the classic quadratic-annihilator linear-algebra argument: if `P` failed to agree
strictly with `parity n` on fewer than `#{S | #S ≤ m} = finrank ℝ (lowDegree ℝ (Fin n) m)`
inputs `Bad`, then restricting `lowDegree ℝ (Fin n) m` to `Bad` would have a nonzero kernel
element `Q`. Then `Q ^ 2 * P` has degree at most `2 * m + d < n`, vanishes on `Bad`, and satisfies
`0 ≤ signVal (parity n x) * (Q x ^ 2 * P x)` everywhere with strict inequality wherever `Q x ≠ 0`.
Its expectation against `signVal ∘ parity n = chi ℝ univ` is therefore strictly positive,
contradicting that its top Fourier coefficient vanishes by `fourierCoeff_eq_zero_of_mem_lowDegree`.

Consequences:
* **Exact weak PTF degree of parity** (`BitString.not_weakPTF_parity_of_lt`): no nonzero real
  polynomial of degree `d < n` can agree in sign with `parity n` on all inputs where it is nonzero.
  This strengthens the strong-PTF degree lower bound `BitString.not_isPTF_parity_of_lt` (in
  `CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert`) to weak PTFs.
* **Agreement count and correlation bounds for degree-`d` PTFs**
  (`BitString.abfr_card_agree_parity_le_of_isPTF`,
  `BitString.abfr_parity_correlation_le_of_isPTF`,
  `BitString.abfr_dens_agree_parity_le_of_isPTF`): choosing `m = (n - d - 1) / 2` when `d < n`
  (and using the trivial middle-binomial cover when `n ≤ d`) shows that every degree-`d` polynomial
  threshold function `f` satisfies
  `2 * #{x | f x = parity n x} ≤ 2 ^ n + (d + 1) * n.choose (n / 2)`,
  `|𝔼 x, signVal (f x) * signVal (parity n x)| ≤ (d + 1) / √(n + 1)`, and
  `#{x | f x = parity n x} / 2 ^ n ≤ 1 / 2 + (d + 1) / (2 * √(n + 1))`
  (non-trivial when `d + 1 < √(n + 1)`; both right-hand sides are `≥ 1` once `d + 1 ≥ √(n + 1)`).

## Main results

* `Cslib.BitString.card_agree_parity_le_sub_of_mem_lowDegree`: the ABFR quadratic-annihilator
  upper bound on the number of inputs where a degree-`d` real polynomial strictly agrees in sign
  with `parity n`.
* `Cslib.BitString.not_weakPTF_parity_of_lt`: exact weak PTF degree `n` lower bound for `parity n`.
* `Cslib.BitString.abfr_card_agree_parity_le_of_isPTF`: agreement count bound
  `2 * #{x | f x = parity n x} ≤ 2 ^ n + (d + 1) * n.choose (n / 2)` for every `IsPTF d f`.
* `Cslib.BitString.abfr_parity_correlation_le_of_isPTF`: correlation bound
  `|𝔼 x, signVal (f x) * signVal (parity n x)| ≤ (d + 1) / √(n + 1)` for every `IsPTF d f`.
* `Cslib.BitString.abfr_dens_agree_parity_le_of_isPTF`: agreement density bound
  `#{x | f x = parity n x} / 2 ^ n ≤ 1 / 2 + (d + 1) / (2 * √(n + 1))` for every `IsPTF d f`.

## References

* [J. Aspnes, R. Beigel, M. Furst, S. Rudich, *The Expressive Power of Voting
  Polynomials*][AspnesBeigelFurstRudich1994]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### Quadratic-annihilator linear algebra -/

/-- If `B` has fewer points than there are subsets of `Fin n` of size at most `m`, then some
nonzero real function of degree at most `m` vanishes on every point of `B`. -/
private theorem exists_nonzero_mem_lowDegree_eq_zero_on {n m : ℕ}
    {B : Finset (BitString n)} (hB : #B < #{S : Finset (Fin n) | #S ≤ m}) :
    ∃ Q ∈ lowDegree ℝ (Fin n) m, Q ≠ 0 ∧ ∀ x ∈ B, Q x = 0 := by
  let restrict : lowDegree ℝ (Fin n) m →ₗ[ℝ] (B → ℝ) :=
    (LinearMap.funLeft ℝ ℝ ((↑) : B → BitString n)).comp (lowDegree ℝ (Fin n) m).subtype
  have hlt : Module.finrank ℝ (B → ℝ) < Module.finrank ℝ (lowDegree ℝ (Fin n) m) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_lowDegree]
    exact hB
  have hnotinj : ¬ Function.Injective restrict := fun hinj =>
    hlt.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨⟨Q, hQ⟩, hQzero, hQne⟩ := hnotinj
  refine ⟨Q, hQ, fun h => hQne (Subtype.ext h), fun x hx => ?_⟩
  exact congrFun hQzero ⟨x, hx⟩

/-- A real function of degree strictly less than `n` has zero expectation against
`signVal ∘ parity n`. -/
private theorem expect_signVal_parity_mul_eq_zero {n D : ℕ} {R : BitString n → ℝ}
    (hR : R ∈ lowDegree ℝ (Fin n) D) (hD : D < n) :
    𝔼 x : BitString n, signVal (parity n x) * R x = 0 := by
  have hconv : (𝔼 x : BitString n, signVal (parity n x) * R x) = fourierCoeff R univ := by
    rw [fourierCoeff]
    refine expect_congr rfl fun x _ => ?_
    rw [parity, chi_eq_signVal_parityOn, mul_comm]
  rw [hconv]
  exact fourierCoeff_eq_zero_of_mem_lowDegree hR
    (by simpa only [card_univ, Fintype.card_fin] using hD)

/-- **ABFR quadratic-annihilator bound** [AspnesBeigelFurstRudich1994]: if `P` is a real function
on `BitString n` of degree at most `d` and `2 * m + d < n`, then `P` strictly agrees in sign with
`parity n` on at most `2 ^ n - #{S : Finset (Fin n) | #S ≤ m}` inputs. -/
theorem card_agree_parity_le_sub_of_mem_lowDegree {n d m : ℕ} {P : BitString n → ℝ}
    (hP : P ∈ lowDegree ℝ (Fin n) d) (hdeg : 2 * m + d < n) :
    #{x : BitString n | 0 < signVal (parity n x) * P x} ≤
      2 ^ n - #{S : Finset (Fin n) | #S ≤ m} := by
  set G : Finset (BitString n) := {x | 0 < signVal (parity n x) * P x}
  set B : Finset (BitString n) := Gᶜ
  have hGB : #G + #B = 2 ^ n := by
    rw [card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  suffices hB : #{S : Finset (Fin n) | #S ≤ m} ≤ #B by omega
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨Q, hQ, hQne, hQB⟩ := exists_nonzero_mem_lowDegree_eq_zero_on hlt
  let R : BitString n → ℝ := Q ^ 2 * P
  have hR : R ∈ lowDegree ℝ (Fin n) (2 * m + d) :=
    mul_mem_lowDegree (pow_mem_lowDegree hQ 2) hP
  have hnonneg : ∀ x : BitString n, 0 ≤ signVal (parity n x) * R x := by
    intro x
    change 0 ≤ signVal (parity n x) * (Q x ^ 2 * P x)
    by_cases hx : x ∈ G
    · have hpos : 0 < signVal (parity n x) * P x := (mem_filter.1 hx).2
      have hrew : signVal (parity n x) * (Q x ^ 2 * P x) =
          Q x ^ 2 * (signVal (parity n x) * P x) := by ring
      rw [hrew]
      exact mul_nonneg (sq_nonneg _) hpos.le
    · have hQx : Q x = 0 := hQB x (mem_compl.2 hx)
      rw [hQx]
      norm_num
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hQne
  have hx₀G : x₀ ∈ G := by
    by_contra hnotG
    exact hx₀ (hQB x₀ (mem_compl.2 hnotG))
  have hpos₀ : 0 < signVal (parity n x₀) * R x₀ := by
    change 0 < signVal (parity n x₀) * (Q x₀ ^ 2 * P x₀)
    have hrew : signVal (parity n x₀) * (Q x₀ ^ 2 * P x₀) =
        Q x₀ ^ 2 * (signVal (parity n x₀) * P x₀) := by ring
    rw [hrew]
    exact mul_pos (sq_pos_of_ne_zero hx₀) (mem_filter.1 hx₀G).2
  have hexp_pos : 0 < 𝔼 x : BitString n, signVal (parity n x) * R x :=
    expect_pos' (fun x _ => hnonneg x) ⟨x₀, mem_univ x₀, hpos₀⟩
  have hexp_zero : 𝔼 x : BitString n, signVal (parity n x) * R x = 0 :=
    expect_signVal_parity_mul_eq_zero hR hdeg
  linarith

/-! ### Exact weak PTF degree of parity -/

/-- **Exact weak PTF degree of parity** [AspnesBeigelFurstRudich1994]: no nonzero real function
of degree `d < n` agrees in sign with `parity n` at every point where it is nonzero. Together with
`isPTF_card (parity n)`, this shows `deg_w(parity n) = n`, strengthening the strong-PTF lower bound
`not_isPTF_parity_of_lt` (in `CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert`). -/
theorem not_weakPTF_parity_of_lt {n d : ℕ} (hd : d < n) {P : BitString n → ℝ}
    (hP : P ∈ lowDegree ℝ (Fin n) d) (hnonzero : P ≠ 0)
    (hagree : ∀ x, P x ≠ 0 → 0 < signVal (parity n x) * P x) : False := by
  have hnonneg : ∀ x : BitString n, 0 ≤ signVal (parity n x) * P x := fun x => by
    by_cases hx : P x = 0
    · rw [hx, mul_zero]
    · exact (hagree x hx).le
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hnonzero
  have hexp_pos : 0 < 𝔼 x : BitString n, signVal (parity n x) * P x :=
    expect_pos' (fun x _ => hnonneg x) ⟨x₀, mem_univ x₀, hagree x₀ hx₀⟩
  have hexp_zero : 𝔼 x : BitString n, signVal (parity n x) * P x = 0 :=
    expect_signVal_parity_mul_eq_zero hP hd
  linarith

/-! ### Combinatorial middle-band bounds and PTF correlation against parity -/

/-- For `2 * m < n`, twice the number of subsets of `Fin n` of size greater than `m` is at most
`2 ^ n + (n - 2 * m - 1) * n.choose (n / 2)`. -/
private theorem two_mul_sub_card_filter_card_le {n m : ℕ} (hm : 2 * m < n) :
    2 * (2 ^ n - #{S : Finset (Fin n) | #S ≤ m}) ≤
      2 ^ n + (n - 2 * m - 1) * n.choose (n / 2) := by
  set Small : Finset (Finset (Fin n)) := {S | #S ≤ m}
  set Large : Finset (Finset (Fin n)) := {S | n - m ≤ #S}
  set Mid : Finset (Finset (Fin n)) := {S | m < #S ∧ #S < n - m}
  have hSmall_eq_Large : #Small = #Large := by
    refine card_nbij' (·ᶜ) (·ᶜ) (fun S hS => ?_) (fun S hS => ?_)
      (fun S _ => compl_compl S) (fun S _ => compl_compl S)
    · simp only [Small, Large, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [card_compl, Fintype.card_fin]
      have hSn : #S ≤ n := by simpa only [Fintype.card_fin] using card_le_univ S
      omega
    · simp only [Small, Large, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [card_compl, Fintype.card_fin]
      have hSn : #S ≤ n := by simpa only [Fintype.card_fin] using card_le_univ S
      omega
  have hdisj_SL : Disjoint Small Large := disjoint_filter.2 fun _ _ => by omega
  have hdisj_SLM : Disjoint (Small ∪ Large) Mid := by
    rw [disjoint_left]
    intro S hSL hM
    simp only [Small, Large, Mid, mem_union, mem_filter, mem_univ, true_and] at hSL hM
    omega
  have hunion : (Small ∪ Large) ∪ Mid = univ := by
    ext S
    simp only [Small, Large, Mid, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have htotal : #Small + #Large + #Mid = 2 ^ n := by
    calc #Small + #Large + #Mid
        = #(Small ∪ Large) + #Mid := by rw [card_union_of_disjoint hdisj_SL]
      _ = #((Small ∪ Large) ∪ Mid) := (card_union_of_disjoint hdisj_SLM).symm
      _ = #(univ : Finset (Finset (Fin n))) := by rw [hunion]
      _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  have hMid : #Mid ≤ (n - 2 * m - 1) * n.choose (n / 2) := by
    calc #Mid
        ≤ #((Icc (m + 1) (n - m - 1)).biUnion fun k =>
            powersetCard k (univ : Finset (Fin n))) :=
          card_le_card fun S hS => by
            obtain ⟨h1, h2⟩ := (mem_filter.1 hS).2
            exact mem_biUnion.2 ⟨#S, mem_Icc.2 ⟨by omega, by omega⟩,
              mem_powersetCard.2 ⟨subset_univ S, rfl⟩⟩
      _ ≤ ∑ k ∈ Icc (m + 1) (n - m - 1), #(powersetCard k (univ : Finset (Fin n))) :=
          card_biUnion_le
      _ ≤ ∑ _k ∈ Icc (m + 1) (n - m - 1), n.choose (n / 2) :=
          sum_le_sum fun k _ => by
            simpa only [card_powersetCard, card_univ, Fintype.card_fin] using
              Nat.choose_le_middle k n
      _ = (n - 2 * m - 1) * n.choose (n / 2) := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul]
          congr 1
          omega
  omega

/-- The middle binomial coefficient satisfies `C(n, ⌊n / 2⌋) * √(n + 1) ≤ 2 ^ n` for every
`n : ℕ`. -/
private theorem choose_half_mul_sqrt_le (n : ℕ) :
    (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1 : ℝ) ≤ 2 ^ n := by
  have h4 : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsq : (n.choose (n / 2) : ℝ) ^ 2 * (n + 1 : ℝ) ≤ (2 ^ n : ℝ) ^ 2 := by
    exact_mod_cast (choose_half_sq_mul_le n).trans_eq h4
  have h2_nn : (0 : ℝ) ≤ 2 ^ n := by positivity
  rw [← Real.sqrt_sq h2_nn, ← Real.sqrt_sq (Nat.cast_nonneg (n.choose (n / 2))),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **ABFR agreement-count bound for degree-`d` PTFs** [AspnesBeigelFurstRudich1994]: every
polynomial threshold function `f` of degree at most `d` on `n` bits agrees with `parity n` on at
most `(2 ^ n + (d + 1) * n.choose (n / 2)) / 2` inputs. -/
theorem abfr_card_agree_parity_le_of_isPTF {n d : ℕ} {f : BooleanFunction n} (hf : IsPTF d f) :
    2 * #{x : BitString n | f x = parity n x} ≤ 2 ^ n + (d + 1) * n.choose (n / 2) := by
  by_cases hd : d < n
  · obtain ⟨P, hPdeg, hPsign⟩ := isPTF_iff.1 hf
    have hPmem : P ∈ lowDegree ℝ (Fin n) d := mem_lowDegree_iff_fourierCoeff_eq_zero.2 hPdeg
    have hsub : #{x : BitString n | f x = parity n x} ≤
        #{x : BitString n | 0 < signVal (parity n x) * P x} := by
      refine card_le_card fun x hx => ?_
      rw [mem_filter] at hx ⊢
      refine ⟨mem_univ x, ?_⟩
      rw [← hx.2]
      exact hPsign x
    set m : ℕ := (n - d - 1) / 2
    have hdeg : 2 * m + d < n := by omega
    have hm : 2 * m < n := by omega
    have hband : n - 2 * m - 1 ≤ d + 1 := by omega
    calc 2 * #{x : BitString n | f x = parity n x}
        ≤ 2 * #{x : BitString n | 0 < signVal (parity n x) * P x} := Nat.mul_le_mul_left 2 hsub
      _ ≤ 2 * (2 ^ n - #{S : Finset (Fin n) | #S ≤ m}) :=
          Nat.mul_le_mul_left 2 (card_agree_parity_le_sub_of_mem_lowDegree hPmem hdeg)
      _ ≤ 2 ^ n + (n - 2 * m - 1) * n.choose (n / 2) := two_mul_sub_card_filter_card_le hm
      _ ≤ 2 ^ n + (d + 1) * n.choose (n / 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hband) _
  · have hnd : n ≤ d := not_lt.1 hd
    have hcard : #{x : BitString n | f x = parity n x} ≤ 2 ^ n := by
      calc #{x : BitString n | f x = parity n x}
          ≤ #(univ : Finset (BitString n)) := card_le_univ _
        _ = 2 ^ n := by rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ n ≤ (d + 1) * n.choose (n / 2) := by
      calc 2 ^ n = ∑ k ∈ range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
        _ ≤ ∑ _k ∈ range (n + 1), n.choose (n / 2) :=
            sum_le_sum fun k _ => Nat.choose_le_middle k n
        _ = (n + 1) * n.choose (n / 2) := by rw [sum_const, card_range, smul_eq_mul]
        _ ≤ (d + 1) * n.choose (n / 2) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hnd 1)
    omega

/-- **ABFR correlation bound for degree-`d` PTFs against parity** [AspnesBeigelFurstRudich1994]:
every polynomial threshold function `f` of degree at most `d` on `n` bits has correlation at most
`(d + 1) / √(n + 1)` with `parity n` (non-trivial for `d + 1 < √(n + 1)`; trivial `≥ 1` once
`d + 1 ≥ √(n + 1)`). -/
theorem abfr_parity_correlation_le_of_isPTF {n d : ℕ} {f : BooleanFunction n} (hf : IsPTF d f) :
    |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤
      (d + 1 : ℝ) / Real.sqrt (n + 1) := by
  have h₁ : 2 * (#{x : BitString n | f x = parity n x} : ℝ) ≤
      2 ^ n + (d + 1 : ℝ) * n.choose (n / 2) := by
    exact_mod_cast abfr_card_agree_parity_le_of_isPTF hf
  have h₂ : 2 * (#{x : BitString n | (!f x) = parity n x} : ℝ) ≤
      2 ^ n + (d + 1 : ℝ) * n.choose (n / 2) := by
    exact_mod_cast abfr_card_agree_parity_le_of_isPTF (IsPTFOn.not hf)
  have hnot (x : BitString n) : (!f x) = parity n x ↔ ¬ f x = parity n x := by
    cases f x <;> cases parity n x <;> decide
  have hham : #{x : BitString n | (!f x) = parity n x} = hammingDist f (parity n) := by
    simp only [hammingDist, hnot]
  have hsum : (#{x : BitString n | f x = parity n x} : ℝ) +
      #{x : BitString n | (!f x) = parity n x} = 2 ^ n := by
    simp only [hnot, ← Nat.cast_add, card_filter_add_card_filter_not, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hrew : 1 - 2 * (hammingDist f (parity n) : ℝ) / 2 ^ n =
      (2 ^ n - 2 * (#{x : BitString n | (!f x) = parity n x} : ℝ)) / 2 ^ n := by
    rw [← hham]
    field_simp
  have hcorr : |𝔼 x : BitString n, signVal (f x) * signVal (parity n x)| ≤
      ((d + 1 : ℝ) * n.choose (n / 2)) / 2 ^ n := by
    rw [expect_signVal_mul_signVal, Fintype.card_fin, hrew, abs_div, abs_of_pos hpos,
      div_le_div_iff_of_pos_right hpos, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsqrt_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  refine hcorr.trans ?_
  rw [div_le_div_iff₀ hpos hsqrt_pos]
  calc (d + 1 : ℝ) * n.choose (n / 2) * Real.sqrt (n + 1 : ℝ)
      = (d + 1 : ℝ) * (n.choose (n / 2) * Real.sqrt (n + 1 : ℝ)) := by ring
    _ ≤ (d + 1 : ℝ) * 2 ^ n :=
        mul_le_mul_of_nonneg_left (choose_half_mul_sqrt_le n) (by positivity)

/-- **ABFR agreement-density bound for degree-`d` PTFs against parity**
[AspnesBeigelFurstRudich1994]: every polynomial threshold function `f` of degree at most `d` on
`n` bits agrees with `parity n` on at most a `1 / 2 + (d + 1) / (2 * √(n + 1))` fraction of
inputs (non-trivial for `d + 1 < √(n + 1)`; trivial `≥ 1` once `d + 1 ≥ √(n + 1)`). -/
theorem abfr_dens_agree_parity_le_of_isPTF {n d : ℕ} {f : BooleanFunction n} (hf : IsPTF d f) :
    (#{x : BitString n | f x = parity n x} : ℝ) / 2 ^ n ≤
      1 / 2 + (d + 1 : ℝ) / (2 * Real.sqrt (n + 1)) := by
  have h₁ : 2 * (#{x : BitString n | f x = parity n x} : ℝ) ≤
      2 ^ n + (d + 1 : ℝ) * n.choose (n / 2) := by
    exact_mod_cast abfr_card_agree_parity_le_of_isPTF hf
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hstep : (#{x : BitString n | f x = parity n x} : ℝ) / 2 ^ n ≤
      1 / 2 + ((d + 1 : ℝ) * n.choose (n / 2)) / (2 * 2 ^ n) := by
    have h2pos : (0 : ℝ) < 2 * 2 ^ n := by positivity
    rw [show (1 / 2 : ℝ) + ((d + 1 : ℝ) * n.choose (n / 2)) / (2 * 2 ^ n) =
        (2 ^ n + (d + 1 : ℝ) * n.choose (n / 2)) / (2 * 2 ^ n) by field_simp]
    rw [div_le_div_iff₀ hpos h2pos]
    nlinarith
  refine hstep.trans (add_le_add le_rfl ?_)
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * 2 ^ n) (by positivity)]
  calc (d + 1 : ℝ) * n.choose (n / 2) * (2 * Real.sqrt (n + 1 : ℝ))
      = 2 * (d + 1 : ℝ) * (n.choose (n / 2) * Real.sqrt (n + 1 : ℝ)) := by ring
    _ ≤ 2 * (d + 1 : ℝ) * 2 ^ n :=
        mul_le_mul_of_nonneg_left (choose_half_mul_sqrt_le n) (by positivity)
    _ = (d + 1 : ℝ) * (2 * 2 ^ n) := by ring

end Cslib.BitString
