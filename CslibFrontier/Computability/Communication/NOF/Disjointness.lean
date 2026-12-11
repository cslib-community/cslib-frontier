/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Cube
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.Communication.PatternMatrix
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty number-on-forehead set disjointness lower bounds

In the `k`-party *number-on-forehead* (NOF) set disjointness problem (`NOF.disjointness k N`), each
of the `k` players holds a subset of `Fin N` encoded as a bit string `x i : Fin N → Bool`, and the
players want to decide whether the `k` sets have empty common intersection (`∀ t, ∃ i, x i t =
false`), the negation of `NOF.intersect k N` (`∃ t, ∀ i, x i t = true`)
[Chattopadhyay and Ada][ChattopadhyayAda2008], [Lee and Shraibman][LeeShraibman2009].

This module proves unconditional `Ω_k(N ^ (1 / (k + 1)))` randomized NOF communication complexity
lower bounds for `NOF.disjointness k N` for every `k ≥ 2`, breaking the classical `O(log N)`
barrier for `k ≥ 3` players:

1. **Nisan–Szegedy dual polynomial for `OR_n` (`exists_dualPoly_orBool`):** chains
   `QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree` (`NisanSzegedy.lean`)
   on `orBool n` (`blockSensitivity ≥ n`) with Hahn–Banach separation on
   `BitString.lowDegree ℝ (Fin n) d` to obtain a pure high-degree (`> d`) dual polynomial `ψ` with
   `∑ z, |ψ z| = 1` and correlation `> 2 / 3` whenever `6 * d ^ 2 < n`.
2. **The `(r + 1)`-party disjointness pattern tensor (`NOF.DisjInput`, `NOF.disjExtract`):**
   embeds `orBool n ∘ disjExtract` as an exact subfunction of
   `NOF.intersect (r + 1) (n * m ^ r)` (`exists_embed_intersect_eq_orBool`), where player `0` holds
   `n` blocks of `m ^ r` bits and each of the remaining `r` players holds one coordinate in `Fin m`
   per block, encoded as a coordinate hyperplane indicator.
3. **Multiparty cube-norm & Chernoff bound (`NOF.cubeExpectation_disjPattern_le`):** lifts any
   degree-`d` dual polynomial `ψ` to `Φ x = 2 ^ n * ψ (disjExtract x)` and evaluates the
   `2 ^ (r + 1)`-corner BNS–Chung–Raz cube expectation (`NOF.pow_expect_mul_prod_le`):
   - Whenever fewer than `d` blocks have a pointer collision between `a` and `b`, the expectation
     over player `0`'s input vanishes identically by orthogonality to degree `< d`.
   - Whenever `B ≥ d` blocks collide, conditioning on the bad blocks factors the expectation over
     the `2 ^ r` distinct pointers on the good blocks, giving `≤ (2 ^ (2 ^ (r + 1))) ^ B`.
   - An exponential moment (Chernoff) bound over the `n` independent blocks yields cube expectation
     at most `(1 / 4) ^ d` whenever `n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`.
4. **Unconditional `Ω_k(N ^ (1 / (k + 1)))` NOF disjointness lower bounds:**
   via `ViewProtocol.PublicCoin.generalized_discrepancy_bound` (`ViewProtocol.Discrepancy`) and
   `NOF.PublicCoin.ecomplexityFun_comap_le` (`NOF.Protocol`):
   - `NOF.PublicCoin.disjPattern_lower_bound`: general dual-to-NOF lifting theorem.
   - `NOF.PublicCoin.disjointness_lower_bound_quarter`: explicit `1 / 4`-error bound
     `d / 2 ^ r - 3 ≤ ecomplexityFun (1 / 4) (disjointness (r + 1) (n * m ^ r))` for
     `6 * d ^ 2 < n` and `n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`.
   - `NOF.PublicCoin.disjointness_lower_bound_one_third`,
     `NOF.PublicCoin.disjointness_poly_lower_bound`: amplified `1 / 3`-error polynomial lower bound
     `N ≤ B_k * (c + 1) ^ (k + 1)` for every `k ≥ 2` and every `N : ℕ`.
   - `NOF.PublicCoin.disjointness_superpolylog`: for every `k ≥ 2` and every `p : ℕ`,
     `(Nat.log 2 N) ^ p < NOF.PublicCoin.ecomplexityFun (1 / 3) (NOF.disjointness k N)` for all
     sufficiently large `N`.

## Main definitions

* `Cslib.Communication.NOF.intersect`, `Cslib.Communication.NOF.disjointness`: `k`-party NOF set
  intersection and set disjointness on `Fin N`.
* `Cslib.Communication.NOF.DisjInput`, `Cslib.Communication.NOF.disjExtract`: the `(r + 1)`-party
  disjointness pattern-tensor input space and projection map.

## Main results

* `Cslib.Communication.NOF.PublicCoin.ecomplexityFun_disjointness_eq_intersect`,
  `Cslib.Communication.NOF.PublicCoin.ecomplexityFun_disjointness_mono`: negation invariance and
  universe monotonicity for NOF disjointness.
* `Cslib.Communication.NOF.PublicCoin.disjPattern_lower_bound`: general dual-to-NOF lifting on the
  disjointness pattern tensor.
* `Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_quarter`,
  `Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_one_third`,
  `Cslib.Communication.NOF.PublicCoin.disjointness_poly_lower_bound`,
  `Cslib.Communication.NOF.PublicCoin.disjointness_superpolylog`: unconditional
  `Ω_k(N ^ (1 / (k + 1)))` and super-polylogarithmic lower bounds for `k`-party NOF set
  disjointness [Chattopadhyay and Ada][ChattopadhyayAda2008],
  [Lee and Shraibman][LeeShraibman2009].

## References

* [A. Chattopadhyay and A. Ada, *Multiparty Communication Complexity of
  Disjointness*][ChattopadhyayAda2008]
* [T. Lee and A. Shraibman, *Disjointness is Hard in the Multiparty Number-on-the-Forehead
  Model*][LeeShraibman2009]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability QueryComplexity
open scoped BigOperators

/-! ### Multiparty NOF set disjointness and protocol reductions -/

/-- `k`-party set intersection on `Fin N`: `true` iff all `k` players hold `true` at some common
coordinate `t : Fin N`. -/
@[expose]
def intersect (k N : ℕ) (x : Fin k → Fin N → Bool) : Bool :=
  decide (∃ t : Fin N, ∀ i : Fin k, x i t = true)

/-- `k`-party set disjointness on `Fin N` [Chattopadhyay and Ada][ChattopadhyayAda2008],
[Lee and Shraibman][LeeShraibman2009]: `true` iff no coordinate `t : Fin N` is set by all `k`
players. -/
@[expose]
def disjointness (k N : ℕ) (x : Fin k → Fin N → Bool) : Bool :=
  !(intersect k N x)

/-- `disjointness k N` and `intersect k N` have identical public-coin NOF complexity. -/
theorem PublicCoin.ecomplexityFun_disjointness_eq_intersect (ε : ℝ) (k N : ℕ) :
    PublicCoin.ecomplexityFun ε (disjointness k N) =
      PublicCoin.ecomplexityFun ε (intersect k N) :=
  ViewProtocol.PublicCoin.ecomplexityFun_not view ε (intersect k N)

/-- Universe monotonicity: for every `k` and `N₁ ≤ N₂`, `disjointness k N₁` reduces to
`disjointness k N₂`. -/
theorem PublicCoin.ecomplexityFun_disjointness_mono (ε : ℝ) {k N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) :
    PublicCoin.ecomplexityFun ε (disjointness k N₁) ≤
      PublicCoin.ecomplexityFun ε (disjointness k N₂) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let f₂ : (Fin 0 → Fin N₂ → Bool) → Bool :=
      fun x => if N₁ = 0 ∧ N₂ ≠ 0 then !(disjointness 0 N₂ x) else disjointness 0 N₂ x
    have hf₂ :
        PublicCoin.ecomplexityFun ε f₂ = PublicCoin.ecomplexityFun ε (disjointness 0 N₂) := by
      by_cases h : N₁ = 0 ∧ N₂ ≠ 0
      · simpa only [f₂, ite_eq_left h] using
          ViewProtocol.PublicCoin.ecomplexityFun_not view ε (disjointness 0 N₂)
      · simp only [f₂, ite_eq_right h]
    let emb0 : ∀ _ : Fin 0, (Fin N₁ → Bool) → (Fin N₂ → Bool) := fun i => i.elim0
    have heq :
        (fun x : Fin 0 → Fin N₁ → Bool => f₂ (fun i => emb0 i (x i))) = disjointness 0 N₁ := by
      funext x
      have hf2eq : (fun i : Fin 0 => emb0 i (x i)) = fun i => i.elim0 := funext fun i => i.elim0
      rw [hf2eq]
      by_cases h1 : N₁ = 0
      · subst h1
        by_cases h2 : N₂ = 0
        · subst h2; simp [f₂, disjointness, intersect]
        · have h2e : ∃ _ : Fin N₂, True := ⟨⟨0, Nat.pos_of_ne_zero h2⟩, trivial⟩
          simp [f₂, h2, disjointness, intersect, h2e]
      · have h1e : ∃ _ : Fin N₁, True := ⟨⟨0, Nat.pos_of_ne_zero h1⟩, trivial⟩
        have h2e : ∃ _ : Fin N₂, True := ⟨⟨0, by omega⟩, trivial⟩
        simp [f₂, h1, disjointness, intersect, h1e, h2e]
    rw [← hf₂, ← heq]
    exact PublicCoin.ecomplexityFun_comap_le ε f₂ emb0
  · let emb : ∀ _ : Fin k, (Fin N₁ → Bool) → (Fin N₂ → Bool) :=
      fun _ v t => if ht : t.val < N₁ then v ⟨t.val, ht⟩ else false
    have heq : (fun x : Fin k → Fin N₁ → Bool => disjointness k N₂ (fun i => emb i (x i))) =
        disjointness k N₁ := by
      funext x
      simp only [disjointness, intersect]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨t, ht⟩
        by_cases hlt : t.val < N₁
        · exact ⟨⟨t.val, hlt⟩, fun i => by simpa [emb, hlt] using ht i⟩
        · have h0 := ht ⟨0, by omega⟩
          simp [emb, hlt] at h0
      · rintro ⟨t, ht⟩
        refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hN⟩, fun i => ?_⟩
        simp [emb, t.isLt, ht i]
    rw [← heq]
    exact PublicCoin.ecomplexityFun_comap_le ε (disjointness k N₂) emb

/-! ### Nisan–Szegedy dual polynomial for `OR_n` -/

/-- The `n`-bit Boolean `OR` function. -/
private def orBool (n : ℕ) (z : BitString n) : Bool :=
  decide (∃ r : Fin n, z r = true)

/-- `orBool n` has block sensitivity at least `n` (at the all-`false` string, every singleton
coordinate is a sensitive block). -/
private theorem le_blockSensitivity_orBool (n : ℕ) :
    n ≤ blockSensitivity (orBool n) := by
  let x₀ : BitString n := fun _ => false
  let F : Finset (Block n) := Finset.univ.image fun r : Fin n => ({r} : Finset (Fin n))
  have hF_mem : F ∈ sensitiveFamilies (orBool n) x₀ := by
    rw [mem_sensitiveFamilies]
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨r, _, rfl⟩ := mem_image.mp hB
      change orBool n (flipBlock {r} x₀) ≠ orBool n x₀
      have h0 : orBool n x₀ = false := by simp [orBool, x₀]
      have h1 : orBool n (flipBlock {r} x₀) = true := by
        rw [orBool, decide_eq_true_iff]
        exact ⟨r, by simp [flipBlock_apply_of_mem, x₀]⟩
      rw [h0, h1]
      decide
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨r₁, _, rfl⟩ := mem_image.mp hB₁
      obtain ⟨r₂, _, rfl⟩ := mem_image.mp hB₂
      have hr : r₁ ≠ r₂ := fun h => hne (congrArg _ h)
      exact Finset.disjoint_singleton.mpr hr
  have hF_card : #F = n := by
    rw [card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h), card_univ,
      Fintype.card_fin]
  calc n = #F := hF_card.symm
    _ ≤ blockSensitivityAt (orBool n) x₀ := Finset.le_sup (f := Finset.card) hF_mem
    _ ≤ blockSensitivity (orBool n) :=
        Finset.le_sup (f := blockSensitivityAt (orBool n)) (mem_univ x₀)

/-- **Nisan–Szegedy dual polynomial for `OR_n`**: whenever `6 * d ^ 2 < n`, there exists a dual
polynomial `ψ : (Fin n → Bool) → ℝ` orthogonal to all degree-`≤ d` characters, with `∑ z, |ψ z| = 1`
and `2 / 3 < ∑ z, ψ z * signVal (orBool n z)`. -/
private theorem exists_dualPoly_orBool {n d : ℕ} (hnd : 6 * d ^ 2 < n) :
    ∃ ψ : (Fin n → Bool) → ℝ,
      (∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0) ∧
      (∑ z, |ψ z| = 1) ∧
      (2 / 3 : ℝ) < ∑ z, ψ z * signVal (orBool n z) := by
  have hnot : ¬ Communication.IsApproxByDegree d (2 / 3 : ℝ) (orBool n) := by
    rintro ⟨p, hp, hperr⟩
    let q : BitString n → ℝ := fun z => (1 - p z) / 2
    have hq_mem : q ∈ lowDegree ℝ (Fin n) d := by
      have h2 := Submodule.smul_mem (lowDegree ℝ (Fin n) d) (1 / 2 : ℝ) (one_sub_mem_lowDegree hp)
      convert h2 using 1
      funext z
      simp only [q, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      ring
    have hq_err : ∀ z, |q z - bitVal ℝ (orBool n z)| ≤ (1 / 3 : ℝ) := fun z => by
      have hdiff : q z - bitVal ℝ (orBool n z) = (signVal (orBool n z) - p z) / 2 := by
        cases orBool n z <;> simp [q]; ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hperr z]
    have hns := one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree hq_mem hq_err
    have hbs := le_blockSensitivity_orBool n
    cast_linarith
  obtain ⟨ψ, hdual, hcorr⟩ :=
    Communication.exists_isDualPoly_of_not_isApproxByDegree (by norm_num) hnot
  exact ⟨ψ, hdual.orth, hdual.l1_eq_one, hcorr⟩

/-! ### The `(r + 1)`-party disjointness pattern tensor and cube-norm bound -/

/-- The `(r + 1)`-party disjointness pattern-tensor input family: player `0` holds an array of bits
`Fin n → (Fin r → Fin m) → Bool` (`n` blocks of `m ^ r` bits), and each of the remaining `r`
players holds a block pointer `Fin n → Fin m` [Chattopadhyay and Ada][ChattopadhyayAda2008],
[Lee and Shraibman][LeeShraibman2009]. -/
@[expose]
def DisjInput (r n m : ℕ) : Fin (r + 1) → Type :=
  Fin.cases (Fin n → (Fin r → Fin m) → Bool) (fun _ => Fin n → Fin m)

instance (r n m : ℕ) (i : Fin (r + 1)) : Fintype (DisjInput r n m i) := by
  induction i using Fin.cases with
  | zero => dsimp [DisjInput]; infer_instance
  | succ j => dsimp [DisjInput]; infer_instance

/-- Extract the `n`-bit string `b ↦ x₀ b (v₁ b, ..., v_r b)` from a `DisjInput r n m` tuple. -/
@[expose]
def disjExtract {r n m : ℕ} (x : ∀ i, DisjInput r n m i) : Fin n → Bool :=
  fun b => x 0 b (fun p : Fin r => x p.succ b)

/-- Split `∀ i : Fin (r + 1), DisjInput r n m i` into player `0`'s bit array and the `r` pointer
players' arrays. -/
private def disjSplitEquiv (r n m : ℕ) :
    (∀ i, DisjInput r n m i) ≃
      (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m) where
  toFun x := (x 0, fun p => x p.succ)
  invFun p := Fin.cases p.1 (fun j => p.2 j)
  left_inv x := funext fun i => by induction i using Fin.cases <;> rfl
  right_inv p := rfl

private theorem disjSplitEquiv_symm_zero {r n m : ℕ} (a₀ : Fin n → (Fin r → Fin m) → Bool)
    (a' : Fin r → Fin n → Fin m) :
    (disjSplitEquiv r n m).symm (a₀, a') 0 = a₀ := rfl

private theorem disjSplitEquiv_symm_succ {r n m : ℕ} (a₀ : Fin n → (Fin r → Fin m) → Bool)
    (a' : Fin r → Fin n → Fin m) (p : Fin r) :
    (disjSplitEquiv r n m).symm (a₀, a') p.succ = a' p := rfl

/-- Exact embedding of `orBool n ∘ disjExtract` into `intersect (r + 1) (n * m ^ r)`. -/
private theorem exists_embed_intersect_eq_orBool (r n m : ℕ) :
    ∃ emb : ∀ i : Fin (r + 1), DisjInput r n m i → (Fin (n * m ^ r) → Bool),
      ∀ x : ∀ i, DisjInput r n m i,
        intersect (r + 1) (n * m ^ r) (fun i => emb i (x i)) = orBool n (disjExtract x) := by
  have hcard : Fintype.card (Fin n × (Fin r → Fin m)) = n * m ^ r := by
    simp [Fintype.card_prod]
  let e : Fin (n * m ^ r) ≃ Fin n × (Fin r → Fin m) := (Fintype.equivFinOfCardEq hcard).symm
  let emb : ∀ i : Fin (r + 1), DisjInput r n m i → (Fin (n * m ^ r) → Bool) :=
    Fin.cases
      (fun x₀ t => x₀ (e t).1 (e t).2)
      (fun p v t => decide ((e t).2 p = v (e t).1))
  refine ⟨emb, fun x => ?_⟩
  simp only [intersect, orBool]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(e t).1, ?_⟩
    have h0 : x 0 (e t).1 (e t).2 = true := ht 0
    have hvec : (e t).2 = fun p : Fin r => x p.succ (e t).1 := by
      funext p
      have hp := ht p.succ
      simpa [emb] using hp
    simpa [disjExtract, hvec] using h0
  · rintro ⟨b, hb⟩
    refine ⟨e.symm (b, fun p => x p.succ b), fun i => ?_⟩
    induction i using Fin.cases with
    | zero => simpa [emb, disjExtract] using hb
    | succ p => simp [emb]

/-- Glue an assignment `w` on `Bad` with an assignment `y` on `Badᶜ`. -/
private def glueBad {n : ℕ} (Bad : Finset (Fin n)) (w : Bad → Bool) (y : ↥Badᶜ → Bool) :
    Fin n → Bool :=
  fun b => if hb : b ∈ Bad then w ⟨b, hb⟩ else y ⟨b, mem_compl.mpr hb⟩

/-- Averaging `2 ^ n * ψ (glueBad Bad w y)` over the uniform random bits `y : ↥Badᶜ → Bool`:
1. vanishes identically when `#Bad < d` and `ψ` is orthogonal to degree `< d`, and
2. has absolute value at most `2 ^ #Bad * ∑ z, |ψ z|`. -/
private theorem expect_good_slice_props {n d : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (Bad : Finset (Fin n)) (w : Bad → Bool) :
    (#Bad < d → 𝔼 y : ↥Badᶜ → Bool, (2 : ℝ) ^ n * ψ (glueBad Bad w y) = 0) ∧
    |𝔼 y : ↥Badᶜ → Bool, (2 : ℝ) ^ n * ψ (glueBad Bad w y)| ≤ (2 : ℝ) ^ #Bad * ∑ z, |ψ z| := by
  classical
  constructor
  · intro hlt
    have hexp (y : ↥Badᶜ → Bool) :
        ψ (glueBad Bad w y) = ∑ S : Finset (Fin n), fourierCoeff ψ S * chi ℝ S (glueBad Bad w y) :=
      (sum_fourierCoeff_mul_chi ψ (glueBad Bad w y)).symm
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hsub : S ⊆ Bad
    · have hcard : #S < d := lt_of_le_of_lt (card_le_card hsub) hlt
      simp [horth S hcard]
    · -- `S` contains a coordinate outside `Bad`, so averaging `chi ℝ S (glueBad Bad w y)` is `0`.
      have hsplit (y : ↥Badᶜ → Bool) :
          chi ℝ S (glueBad Bad w y) =
            (∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (glueBad Bad w y b).toNat) *
            chi ℝ (Finset.univ.filter fun b : ↥Badᶜ => b.val ∈ S) y := by
        have hunion : S = (S \ Bad) ∪ (S ∩ Bad) := (Finset.sdiff_union_inter S Bad).symm
        have hdisj : Disjoint (S \ Bad) (S ∩ Bad) := Finset.disjoint_sdiff_inter S Bad
        conv_lhs => rw [chi, hunion, Finset.prod_union hdisj, mul_comm]
        congr 1
        change ∏ b ∈ S \ Bad, (-1 : ℝ) ^ (glueBad Bad w y b).toNat =
          ∏ b ∈ Finset.univ.filter (fun b : ↥Badᶜ => b.val ∈ S), (-1 : ℝ) ^ (y b).toNat
        refine Finset.prod_bij (fun b hb => ⟨b, mem_compl.mpr (mem_sdiff.mp hb).2⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hb).1⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b hb => ⟨b.val, mem_sdiff.mpr ⟨(mem_filter.mp hb).2, mem_compl.mp b.property⟩, rfl⟩)
          fun b hb => by
            have hnb : b ∉ Bad := (mem_sdiff.mp hb).2
            simp [glueBad, hnb]
      have hconst (y : ↥Badᶜ → Bool) :
          ∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (glueBad Bad w y b).toNat =
            ∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (if hb : b ∈ Bad then (w ⟨b, hb⟩).toNat else 0) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        have hb' : b ∈ Bad := (mem_inter.mp hb).2
        simp [glueBad, hb']
      let T : Finset ↥Badᶜ := Finset.univ.filter fun b : ↥Badᶜ => b.val ∈ S
      have hT_ne : T ≠ ∅ := by
        obtain ⟨b, hbS, hbBad⟩ := Finset.not_subset.mp hsub
        exact Finset.ne_empty_iff_nonempty.mpr ⟨⟨b, mem_compl.mpr hbBad⟩,
          mem_filter.mpr ⟨mem_univ _, hbS⟩⟩
      have hchi0 : 𝔼 y : ↥Badᶜ → Bool, chi ℝ T y = 0 := by
        have h1 := expect_chi_mul_chi T (∅ : Finset ↥Badᶜ)
        simpa [hT_ne] using h1
      have hfac :
          𝔼 y : ↥Badᶜ → Bool, (2 : ℝ) ^ n * (fourierCoeff ψ S * chi ℝ S (glueBad Bad w y)) =
            ((2 : ℝ) ^ n * fourierCoeff ψ S *
              ∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (if hb : b ∈ Bad then (w ⟨b, hb⟩).toNat else 0)) *
            𝔼 y : ↥Badᶜ → Bool, chi ℝ T y := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [hsplit y, hconst y]
        ring
      rw [hfac, hchi0, mul_zero]
  · -- `|𝔼 y, 2 ^ n * ψ (glueBad Bad w y)| ≤ 2 ^ #Bad * ∑ z, |ψ z|`.
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (↥Badᶜ → Bool) : ℝ) = (2 : ℝ) ^ (n - #Bad) := by
      simp
    have hpow : (2 : ℝ) ^ n / (2 : ℝ) ^ (n - #Bad) = (2 : ℝ) ^ #Bad := by
      rw [div_eq_iff (by positivity), ← pow_add,
        Nat.add_sub_cancel' (by simpa [Fintype.card_fin] using card_le_univ Bad)]
    rw [hcard, ← Finset.mul_sum, mul_div_right_comm, hpow,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ #Bad)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinj : Function.Injective (glueBad Bad w) := by
      intro y₁ y₂ hEq
      funext ⟨b, hb⟩
      have hnb : b ∉ Bad := mem_compl.mp hb
      have := congrFun hEq b
      simpa [glueBad, hnb] using this
    have himg : ∑ y : ↥Badᶜ → Bool, |ψ (glueBad Bad w y)| =
        ∑ z ∈ Finset.univ.image (glueBad Bad w), |ψ z| :=
      (Finset.sum_image (f := fun z => |ψ z|) (fun _ _ _ _ h => hinj h)).symm
    calc |∑ y : ↥Badᶜ → Bool, ψ (glueBad Bad w y)|
        ≤ ∑ y : ↥Badᶜ → Bool, |ψ (glueBad Bad w y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ Finset.univ.image (glueBad Bad w), |ψ z| := himg
      _ ≤ ∑ z : Fin n → Bool, |ψ z| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

/-- The set of blocks in which two pointer tuples `a', b'` collide for at least one player. -/
private def badBlocks {r n m : ℕ} (a' b' : Fin r → Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n => ∃ p : Fin r, a' p b = b' p b

/-- Coordinate splitting equivalence for player `0`'s bit array relative to pointers `a', b'`:
separates the active good-block corner coordinates `(T, b)` (`b ∉ badBlocks a' b'`) from all
remaining coordinates `Uᶜ`. -/
private theorem expect_player0_eq_expect_prod {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (a' b' : Fin r → Fin n → Fin m) :
    let Bad := badBlocks a' b'
    let corner (T : Finset (Fin r)) (b : Fin n) : Fin r → Fin m :=
      fun p => if p ∈ T then b' p b else a' p b
    let U : Finset (Fin n × (Fin r → Fin m)) :=
      Finset.univ.filter fun q => q.1 ∉ Bad ∧ ∃ T : Finset (Fin r), corner T q.1 = q.2
    (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
      ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b))) =
    𝔼 rest : ↥Uᶜ → Bool, ∏ T : Finset (Fin r),
      𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
        ψ (glueBad Bad
          (fun b => rest ⟨(b.val, corner T b.val),
            mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT) := by
  classical
  intro Bad corner U
  have hcorner_inj : ∀ {b : Fin n}, b ∉ Bad → Function.Injective (fun T => corner T b) := by
    intro b hb T₁ T₂ hEq
    ext p
    have hne : a' p b ≠ b' p b := fun heq => hb (mem_filter.mpr ⟨mem_univ b, p, heq⟩)
    have hp := congrFun hEq p
    dsimp only [corner] at hp
    by_cases h1 : p ∈ T₁ <;> by_cases h2 : p ∈ T₂
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · simp only [h1, h2, ↓reduceIte] at hp; exact absurd hp.symm hne
    · simp only [h1, h2, ↓reduceIte] at hp; exact absurd hp hne
    · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  have hU_mem (T : Finset (Fin r)) (b : ↥Badᶜ) : (b.val, corner T b.val) ∈ U :=
    mem_filter.mpr ⟨mem_univ _, mem_compl.mp b.property, T, rfl⟩
  let eU : (Finset (Fin r) × ↥Badᶜ) ≃ U :=
    Equiv.ofBijective (fun p => ⟨(p.2.val, corner p.1 p.2.val), hU_mem p.1 p.2⟩)
      ⟨fun ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ hEq => by
          have hb' : b₁ = b₂ := Subtype.ext (congrArg (fun q : U => q.val.1) hEq)
          subst hb'
          exact Prod.ext (hcorner_inj (mem_compl.mp b₁.property)
            (congrArg (fun q : U => q.val.2) hEq)) rfl,
       fun ⟨⟨b, v⟩, hq⟩ => by
          obtain ⟨_, hb, T, hT⟩ := mem_filter.mp hq
          exact ⟨(T, ⟨b, mem_compl.mpr hb⟩), Subtype.ext (Prod.ext rfl hT)⟩⟩
  let splitX :
      (Fin n → (Fin r → Fin m) → Bool) ≃ (Finset (Fin r) → ↥Badᶜ → Bool) × (↥Uᶜ → Bool) :=
    { toFun := fun x₀ =>
        (fun T b => x₀ b.val (corner T b.val), fun q => x₀ q.val.1 q.val.2)
      invFun := fun p b v =>
        if hq : (b, v) ∈ U then
          p.1 (eU.symm ⟨(b, v), hq⟩).1 (eU.symm ⟨(b, v), hq⟩).2
        else
          p.2 ⟨(b, v), mem_compl.mpr hq⟩
      left_inv := fun x₀ => by
        funext b v
        by_cases hq : (b, v) ∈ U
        · simp only [dite_eq_left hq]
          have heq :
              ((eU.symm ⟨(b, v), hq⟩).2.val,
                corner (eU.symm ⟨(b, v), hq⟩).1 (eU.symm ⟨(b, v), hq⟩).2.val) = (b, v) :=
            congrArg Subtype.val (eU.apply_symm_apply ⟨(b, v), hq⟩)
          have ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h2, h1]
        · simp [hq]
      right_inv := fun ⟨y, rest⟩ => by
        refine Prod.ext (funext fun T => funext fun b => ?_) (funext fun ⟨⟨b, v⟩, hq⟩ => ?_)
        · have hmem : (b.val, corner T b.val) ∈ U := hU_mem T b
          have he : (⟨(b.val, corner T b.val), hmem⟩ : U) = eU (T, b) := rfl
          simp only [dite_eq_left hmem, he, eU.symm_apply_apply]
        · simp [mem_compl.mp hq] }
  let badVal (rest : ↥Uᶜ → Bool) (T : Finset (Fin r)) (b : Bad) : Bool :=
    rest ⟨(b.val, corner T b.val), mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩
  have hsp := Fintype.expect_equiv splitX
    (fun x₀ => ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b)))
    (fun p => ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (glueBad Bad (badVal p.2 T) (p.1 T)))
    (fun x₀ => Finset.prod_congr rfl fun T _ => by
      congr 2
      funext b
      by_cases hb : b ∈ Bad <;> simp [glueBad, badVal, splitX, hb])
  rw [hsp, Fintype.expect_prod_type, Finset.expect_comm]
  refine Finset.expect_congr rfl fun rest _ => ?_
  exact (Fintype.prod_expect (fun T yT =>
    (2 : ℝ) ^ n * ψ (glueBad Bad (badVal rest T) yT))).symm

/-- Inner cube-expectation bound over player `0`'s bit array for fixed pointers `a', b'`. -/
private theorem sq_expect_player0_le {r n m d : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (a' b' : Fin r → Fin n → Fin m) :
    let corner (T : Finset (Fin r)) (b : Fin n) : Fin r → Fin m :=
      fun p => if p ∈ T then b' p b else a' p b
    (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
      ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b))) ^ 2 ≤
      if #(badBlocks a' b') < d then 0 else ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
  classical
  set Bad := badBlocks a' b'
  intro corner
  let U : Finset (Fin n × (Fin r → Fin m)) :=
    Finset.univ.filter fun q => q.1 ∉ Bad ∧ ∃ T : Finset (Fin r), corner T q.1 = q.2
  rw [expect_player0_eq_expect_prod ψ a' b']
  change (𝔼 rest : ↥Uᶜ → Bool, ∏ T : Finset (Fin r),
      𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
        ψ (glueBad Bad
          (fun b => rest ⟨(b.val, corner T b.val),
            mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT)) ^ 2 ≤ _
  split_ifs with hlt
  · rw [Finset.expect_eq_zero fun rest _ =>
      Finset.prod_eq_zero (mem_univ (∅ : Finset (Fin r)))
        ((expect_good_slice_props ψ horth Bad _).1 hlt)]
    simp
  · have hbound (rest : ↥Uᶜ → Bool) :
        |∏ T : Finset (Fin r),
          𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
            ψ (glueBad Bad
              (fun b => rest ⟨(b.val, corner T b.val),
                mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT)| ≤
          ((2 : ℝ) ^ #Bad) ^ (2 ^ r) := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ _T : Finset (Fin r), (2 : ℝ) ^ #Bad := by
            gcongr with T _
            simpa only [hl1, mul_one] using (expect_good_slice_props ψ horth Bad _).2
        _ = ((2 : ℝ) ^ #Bad) ^ (2 ^ r) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have havg :
        |𝔼 rest : ↥Uᶜ → Bool, ∏ T : Finset (Fin r),
          𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
            ψ (glueBad Bad
              (fun b => rest ⟨(b.val, corner T b.val),
                mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT)| ≤
          ((2 : ℝ) ^ #Bad) ^ (2 ^ r) := by
      rw [Fintype.expect_eq_sum_div_card, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card _))]
      refine (div_le_div_of_nonneg_right
        (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
      rw [← Fintype.expect_eq_sum_div_card]
      exact Finset.expect_le Finset.univ_nonempty fun rest _ => hbound rest
    have hsq := pow_le_pow_left₀ (abs_nonneg _) havg 2
    rw [sq_abs] at hsq
    calc _ ≤ (((2 : ℝ) ^ #Bad) ^ (2 ^ r)) ^ 2 := hsq
      _ = (2 : ℝ) ^ (#Bad * (2 ^ r * 2)) := by rw [← pow_mul, ← pow_mul]
      _ = ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #Bad := by rw [← pow_mul, pow_succ, mul_comm]

private theorem prod_cube_split_player0 {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (a₀ b₀ : Fin n → (Fin r → Fin m) → Bool) (a' b' : Fin r → Fin n → Fin m) :
    (∏ S : Finset (Fin (r + 1)),
      (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise
        ((disjSplitEquiv r n m).symm (b₀, b')) ((disjSplitEquiv r n m).symm (a₀, a'))))) =
    (∏ T : Finset (Fin r), (2 : ℝ) ^ n *
      ψ (fun b => a₀ b (fun p => if p ∈ T then b' p b else a' p b))) *
    (∏ T : Finset (Fin r), (2 : ℝ) ^ n *
      ψ (fun b => b₀ b (fun p => if p ∈ T then b' p b else a' p b))) := by
  classical
  let Φ (x : ∀ i, DisjInput r n m i) : ℝ := (2 : ℝ) ^ n * ψ (disjExtract x)
  let succEmb : Fin r ↪ Fin (r + 1) := ⟨Fin.succ, Fin.succ_injective r⟩
  let liftT : Finset (Fin r) → Finset (Fin (r + 1)) := fun T => T.map succEmb
  let P (flag : Bool) : Finset (Finset (Fin (r + 1))) :=
    Finset.univ.filter fun S => decide ((0 : Fin (r + 1)) ∈ S) = flag
  have huniv : (Finset.univ : Finset (Finset (Fin (r + 1)))) = P false ∪ P true := by
    ext S
    simp [P]
    tauto
  have hdisj : Disjoint (P false) (P true) := Finset.disjoint_left.mpr fun S h0 h1 =>
    Bool.false_ne_true ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
  have hside (flag : Bool) :
      ∏ S ∈ P flag,
          Φ (S.piecewise ((disjSplitEquiv r n m).symm (b₀, b'))
            ((disjSplitEquiv r n m).symm (a₀, a'))) =
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => (if flag then b₀ else a₀) b
            (fun p => if p ∈ T then b' p b else a' p b)) := by
    refine Finset.prod_bij (fun S _ => S.preimage Fin.succ (Fin.succ_injective r).injOn)
      (fun _ _ => mem_univ _)
      (fun S₁ h₁ S₂ h₂ hEq => by
        ext i
        induction i using Fin.cases with
        | zero =>
          exact decide_eq_decide.mp ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
        | succ p => simpa using Finset.ext_iff.mp hEq p)
      (fun T _ => ⟨if flag then insert 0 (liftT T) else liftT T,
        mem_filter.mpr ⟨mem_univ _, by cases flag <;> simp [liftT, succEmb]⟩,
        by ext p; cases flag <;> simp [liftT, succEmb]⟩)
      fun S hS => by
        have h0 : decide ((0 : Fin (r + 1)) ∈ S) = flag := (mem_filter.mp hS).2
        dsimp only [Φ]
        congr 2
        funext b
        simp only [disjExtract, Finset.piecewise]
        cases flag
        · have h0' : (0 : Fin (r + 1)) ∉ S := of_decide_eq_false h0
          simp only [h0', ↓reduceIte, Bool.false_eq_true,
            disjSplitEquiv_symm_zero, disjSplitEquiv_symm_succ]
          congr 1
          funext p
          by_cases hp : p.succ ∈ S <;> simp [hp]
        · have h0' : (0 : Fin (r + 1)) ∈ S := of_decide_eq_true h0
          simp only [h0', ↓reduceIte,
            disjSplitEquiv_symm_zero, disjSplitEquiv_symm_succ]
          congr 1
          funext p
          by_cases hp : p.succ ∈ S <;> simp [hp]
  change (∏ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))),
    Φ (S.piecewise ((disjSplitEquiv r n m).symm (b₀, b'))
      ((disjSplitEquiv r n m).symm (a₀, a')))) = _
  rw [huniv, Finset.prod_union hdisj, hside false, hside true]
  rfl

/-- Split the `(r + 1)`-party cube expectation of `Φ x = 2 ^ n * ψ (disjExtract x)` into the
expectation over pointer pairs `(a', b')` of the squared player-`0` expectation. -/
private theorem cubeExpectation_split_player0 {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
      ∏ S : Finset (Fin (r + 1)), (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise b a))) =
    𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => x₀ b (fun p => if p ∈ T then b' p b else a' p b))) ^ 2 := by
  classical
  let Φ (x : ∀ i, DisjInput r n m i) : ℝ := (2 : ℝ) ^ n * ψ (disjExtract x)
  have h1 :
      (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
        ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a)) =
      𝔼 p : (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m),
        𝔼 q : (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m),
          ∏ S : Finset (Fin (r + 1)),
            Φ (S.piecewise ((disjSplitEquiv r n m).symm q) ((disjSplitEquiv r n m).symm p)) := by
    rw [Fintype.expect_equiv (disjSplitEquiv r n m)
      (fun a => 𝔼 b, ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a))
      (fun p => 𝔼 q, ∏ S : Finset (Fin (r + 1)),
        Φ (S.piecewise ((disjSplitEquiv r n m).symm q) ((disjSplitEquiv r n m).symm p)))
      (fun a => by
        rw [Fintype.expect_equiv (disjSplitEquiv r n m)
          (fun b => ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a))
          (fun q => ∏ S : Finset (Fin (r + 1)),
            Φ (S.piecewise ((disjSplitEquiv r n m).symm q)
              ((disjSplitEquiv r n m).symm (disjSplitEquiv r n m a))))
          (fun b => by simp)])]
  change (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
    ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a)) = _
  rw [h1, Fintype.expect_prod_type]
  simp_rw [Fintype.expect_prod_type]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a' _ => ?_
  calc _ = 𝔼 b' : Fin r → Fin n → Fin m, 𝔼 a₀, 𝔼 b₀,
          ∏ S : Finset (Fin (r + 1)),
            Φ (S.piecewise ((disjSplitEquiv r n m).symm (b₀, b'))
              ((disjSplitEquiv r n m).symm (a₀, a'))) := by
        simp_rw [Finset.expect_comm (t := (Finset.univ : Finset (Fin r → Fin n → Fin m)))]
    _ = _ := by
        refine Finset.expect_congr rfl fun b' _ => ?_
        simp_rw [Φ, prod_cube_split_player0 ψ, sq]
        rw [Fintype.expect_mul_expect]

/-- Probability that two uniform pointers `u, v : Fin r → Fin m` agree at coordinate `p`
is `1 / m`. -/
private theorem expect_eq_coord_eq_inv {r m : ℕ} (hm : 1 ≤ m) (p : Fin r) :
    (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0) =
      1 / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hinner (u : Fin r → Fin m) :
      (𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0) = 1 / (m : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcnt : ∑ v : Fin r → Fin m, (if u p = v p then (1 : ℝ) else 0) =
        ((m : ℝ) ^ (r - 1)) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      let e : {v : Fin r → Fin m // u p = v p} ≃ ({q : Fin r // q ≠ p} → Fin m) :=
        { toFun := fun v q => v.val q.val
          invFun := fun f =>
            ⟨fun q => if hq : q = p then u p else f ⟨q, hq⟩, by simp⟩
          left_inv := fun ⟨v, hv⟩ => Subtype.ext <| funext fun q => by
            by_cases hq : q = p
            · subst hq; simp [hv]
            · simp [hq]
          right_inv := fun f => funext fun ⟨q, hq⟩ => by simp [hq] }
      have hc : #(Finset.univ.filter fun v : Fin r → Fin m => u p = v p) = m ^ (r - 1) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
        have hcard_ne : Fintype.card {q : Fin r // q ≠ p} = r - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hcard_ne]
      rw [hc, Nat.cast_pow]
    rw [hcnt]
    have hrc : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) p.isLt)
    have htot : (Fintype.card (Fin r → Fin m) : ℝ) = (m : ℝ) ^ (r - 1) * m := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [← pow_succ, Nat.sub_add_cancel hrc]
    rw [htot, div_mul_eq_div_div, div_self (pow_ne_zero _ hm_pos.ne')]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

/-- Exponential moment (Chernoff) bound for the number of bad blocks across `n` independent
pointer-pair draws. -/
private theorem chernoff_bad_blocks_le {r n m d : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α)
    (hge : (n : ℝ) * r * α ≤ (d : ℝ) * m) :
    (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
      ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1) ≤ (3 : ℝ) ^ d := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  -- Factor across the `n` independent blocks via `Equiv.piComm`.
  let swap : (Fin r → Fin n → Fin m) ≃ (Fin n → Fin r → Fin m) := Equiv.piComm _
  have hfac :
      (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
        ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1) =
      (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if ∃ p : Fin r, u p = v p then α else 1) ^ n := by
    have h1 := Fintype.expect_equiv swap
      (fun a' : Fin r → Fin n → Fin m => 𝔼 b' : Fin r → Fin n → Fin m,
        ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1)
      (fun a'' : Fin n → Fin r → Fin m => 𝔼 b'' : Fin n → Fin r → Fin m,
        ∏ b : Fin n, if ∃ p : Fin r, a'' b p = b'' b p then α else 1)
      (fun a' => Fintype.expect_equiv swap
        (fun b' => ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1)
        (fun b'' => ∏ b : Fin n, if ∃ p : Fin r, a' p b = b'' b p then α else 1)
        (fun _ => rfl))
    have hprod_ex :
        (𝔼 a'' : Fin n → Fin r → Fin m, 𝔼 b'' : Fin n → Fin r → Fin m,
          ∏ b : Fin n, if ∃ p : Fin r, a'' b p = b'' b p then α else 1) =
        𝔼 ab : (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m),
          ∏ b : Fin n, if ∃ p : Fin r, ab.1 b p = ab.2 b p then α else 1 :=
      (Fintype.expect_prod_type (fun ab : (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m) =>
        ∏ b : Fin n, if ∃ p : Fin r, ab.1 b p = ab.2 b p then α else 1)).symm
    let pairEquiv :
        (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m) ≃
          (Fin n → (Fin r → Fin m) × (Fin r → Fin m)) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
    have h2 := Fintype.expect_equiv pairEquiv
      (fun ab : (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m) =>
        ∏ b : Fin n, if ∃ p : Fin r, ab.1 b p = ab.2 b p then α else 1)
      (fun q : Fin n → (Fin r → Fin m) × (Fin r → Fin m) =>
        ∏ b : Fin n, if ∃ p : Fin r, (q b).1 p = (q b).2 p then α else 1)
      (fun _ => rfl)
    rw [h1, hprod_ex, h2, ← Fintype.prod_expect
      (fun (_ : Fin n) (uv : (Fin r → Fin m) × (Fin r → Fin m)) =>
        if ∃ p : Fin r, uv.1 p = uv.2 p then α else 1)]
    simp_rw [Fintype.expect_prod_type]
    simp [Finset.prod_const]
  rw [hfac]
  -- Bound the single-block expectation by `1 + α * r / m ≤ 1 + d / n ≤ exp (d / n)`.
  have hsingle :
      (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
        if ∃ p : Fin r, u p = v p then α else 1) ≤ Real.exp ((d : ℝ) / n) := by
    have hite (u v : Fin r → Fin m) :
        (if ∃ p : Fin r, u p = v p then α else 1) ≤
          1 + α * ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0 := by
      by_cases h : ∃ p : Fin r, u p = v p
      · obtain ⟨p₀, hp₀⟩ := h
        rw [ite_eq_left ⟨p₀, hp₀⟩]
        have hsum_ge : (1 : ℝ) ≤ ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun p : Fin r => if u p = v p then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) (mem_univ p₀)
          simpa [hp₀] using hmem
        nlinarith
      · rw [ite_eq_right h]
        have hsum_nn : 0 ≤ ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
        nlinarith
    have h1 :
        (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
          if ∃ p : Fin r, u p = v p then α else 1) ≤
        1 + α * ∑ p : Fin r,
          𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0 := by
      calc _ ≤ 𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
              (1 + α * ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0) :=
            Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => hite u v
        _ = 1 + α * ∑ p : Fin r,
              𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0 := by
            simp_rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
              ← Finset.mul_expect, Finset.expect_sum_comm]
    simp_rw [expect_eq_coord_eq_inv hm] at h1
    have h2 : 1 + α * ∑ _p : Fin r, (1 / (m : ℝ)) ≤ 1 + (d : ℝ) / n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv : α * ((r : ℝ) * (1 / (m : ℝ))) ≤ (d : ℝ) / n := by
        rw [le_div_iff₀ hn_pos]
        have : α * ((r : ℝ) * (1 / (m : ℝ))) * n = ((n : ℝ) * r * α) / m := by ring
        rw [this, div_le_iff₀ hm_pos]
        exact hge
      linarith
    exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp ((d : ℝ) / n)]))
  have hnn : 0 ≤ 𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
      if ∃ p : Fin r, u p = v p then α else 1 :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> positivity
  calc _ ≤ (Real.exp ((d : ℝ) / n)) ^ n := pow_le_pow_left₀ hnn hsingle n
    _ = Real.exp ((n : ℝ) * ((d : ℝ) / n)) := (Real.exp_natCast_mul n _).symm
    _ = Real.exp d := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hn_ne]
    _ = (Real.exp 1) ^ d := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ (3 : ℝ) ^ d :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))) d

/-- **Chernoff cube-expectation bound for the `(r + 1)`-party disjointness pattern tensor**:
if `ψ` is orthogonal to degree `< d`, `∑ z, |ψ z| = 1`, `1 ≤ n`, `1 ≤ m`, and
`n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`, then the `(r + 1)`-party cube expectation of
`Φ x = 2 ^ n * ψ (disjExtract x)` is at most `(1 / 4) ^ d`. -/
private theorem cubeExpectation_disjPattern_le {r n m d : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m)
    (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) :
    𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
        ∏ S : Finset (Fin (r + 1)),
          (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise b a)) ≤
      (1 / 4 : ℝ) ^ d := by
  rw [cubeExpectation_split_player0]
  have hC_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (r + 1)) := one_le_pow₀ one_le_two
  have hα_ge : (1 : ℝ) ≤ 12 * (2 : ℝ) ^ (2 ^ (r + 1)) := by linarith
  have hgeR : (n : ℝ) * r * (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ≤ (d : ℝ) * m := by
    have h1 : n * r * (12 * 2 ^ (2 ^ (r + 1))) ≤ d * m := by
      linarith [show n * r * (12 * 2 ^ (2 ^ (r + 1))) = n * r * 12 * 2 ^ (2 ^ (r + 1)) by ring]
    cast_linarith
  have hpt (a' b' : Fin r → Fin n → Fin m) :
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => x₀ b (fun p => if p ∈ T then b' p b else a' p b))) ^ 2 ≤
      (12 : ℝ)⁻¹ ^ d *
        ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 := by
    have h1 := sq_expect_player0_le (d := d) ψ horth hl1 a' b'
    have hprod :
        (∏ b : Fin n,
          if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1) =
        (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    rw [hprod]
    refine h1.trans ?_
    split_ifs with hlt
    · positivity
    · push Not at hlt
      have h12 : (12 : ℝ) ^ d ≤ (12 : ℝ) ^ #(badBlocks a' b') :=
        pow_le_pow_right₀ (by norm_num) hlt
      have hCeq : (2 : ℝ) ^ (2 ^ (r + 1)) = (12 : ℝ)⁻¹ * (12 * (2 : ℝ) ^ (2 ^ (r + 1))) := by
        ring
      calc ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b')
          = (12 : ℝ)⁻¹ ^ #(badBlocks a' b') *
              (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
            rw [← mul_pow, ← hCeq]
        _ ≤ (12 : ℝ)⁻¹ ^ d * (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [inv_pow, inv_pow]
            exact inv_anti₀ (by positivity) h12
  have hch := chernoff_bad_blocks_le hn hm hα_ge hgeR
  have hpull :
      (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
        (12 : ℝ)⁻¹ ^ d * ∏ b : Fin n,
          if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1) =
      (12 : ℝ)⁻¹ ^ d *
        𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
          ∏ b : Fin n,
            if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun a' _ => ?_
    exact (Finset.mul_expect _ _ _).symm
  calc _ ≤ 𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
            (12 : ℝ)⁻¹ ^ d *
              ∏ b : Fin n,
                if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 :=
        Finset.expect_le_expect fun a' _ => Finset.expect_le_expect fun b' _ => hpt a' b'
    _ = (12 : ℝ)⁻¹ ^ d * 𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
          ∏ b : Fin n,
            if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 := hpull
    _ ≤ (12 : ℝ)⁻¹ ^ d * (3 : ℝ) ^ d := mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (1 / 4 : ℝ) ^ d := by rw [← mul_pow]; norm_num

/-! ### General dual-to-NOF lifting and multiparty NOF disjointness lower bounds -/

/-- Under the uniform distribution on `DisjInput r n m`, the extracted `n`-bit vector
`disjExtract x` is uniformly distributed on `Fin n → Bool`. -/
private theorem expect_disjExtract {r n m : ℕ} (hm : 1 ≤ m) (g : (Fin n → Bool) → ℝ) :
    𝔼 x : ∀ i, DisjInput r n m i, g (disjExtract x) = 𝔼 z : Fin n → Bool, g z := by
  classical
  have h1 := Fintype.expect_equiv (disjSplitEquiv r n m)
    (fun x : ∀ i, DisjInput r n m i => g (disjExtract x))
    (fun p : (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m) =>
      g (fun b => p.1 b (fun q => p.2 q b)))
    (fun _ => rfl)
  rw [h1, Fintype.expect_prod_type, Finset.expect_comm]
  have hinner (v : Fin r → Fin n → Fin m) :
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool, g (fun b => x₀ b (fun q => v q b))) =
        𝔼 z : Fin n → Bool, g z := by
    let ev : (Fin n → (Fin r → Fin m) → Bool) ≃
        (Fin n → Bool) × (∀ b : Fin n, {t : Fin r → Fin m // t ≠ fun q => v q b} → Bool) :=
      { toFun := fun x₀ => (fun b => x₀ b (fun q => v q b), fun b t => x₀ b t.val)
        invFun := fun p b t => if ht : t = fun q => v q b then p.1 b else p.2 b ⟨t, ht⟩
        left_inv := fun x₀ => funext fun b => funext fun t => by
          by_cases ht : t = fun q => v q b
          · subst ht; simp
          · simp [ht]
        right_inv := fun ⟨z, rest⟩ => Prod.ext (funext fun b => by simp)
          (funext fun b => funext fun ⟨t, ht⟩ => by simp [ht]) }
    have hev := Fintype.expect_equiv ev
      (fun x₀ : Fin n → (Fin r → Fin m) → Bool => g (fun b => x₀ b (fun q => v q b)))
      (fun p => g p.1) (fun _ => rfl)
    rw [hev, Fintype.expect_prod_type]
    simp [Finset.expect_const]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

/-- **General dual-to-NOF lifting theorem on the `(r + 1)`-party disjointness pattern tensor**:
if `f : (Fin n → Bool) → Bool` admits a degree-`d` dual polynomial
(`∀ #S < d, fourierCoeff ψ S = 0`, `∑ z, |ψ z| = 1`, `γ ≤ ∑ z, ψ z * signVal (f z)`) and
`n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`, then every `(r + 1)`-party public-coin NOF protocol of
depth at most `c` computing `f ∘ disjExtract` with error at most `ε` (`2 * ε ≤ γ`) satisfies
`(γ - 2 * ε) ^ (2 ^ (r + 1)) * 4 ^ d ≤ 2 ^ (c * 2 ^ (r + 1))`. -/
theorem PublicCoin.disjPattern_lower_bound {r n m d c : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m)
    {γ ε : ℝ} (hγε : 2 * ε ≤ γ)
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (hcorr_ψ : γ ≤ ∑ z, ψ z * signVal (f z))
    {μ : PublicCoin (DisjInput r n m) Bool}
    (hsol : μ.Solves ε (fun x b => f (disjExtract x) = b) Set.univ)
    (hdepth : μ.depth ≤ c) :
    (γ - 2 * ε) ^ (2 ^ (r + 1)) * (4 : ℝ) ^ d ≤ (2 : ℝ) ^ (c * 2 ^ (r + 1)) := by
  classical
  let Φ : (∀ i, DisjInput r n m i) → ℝ := fun x => (2 : ℝ) ^ n * ψ (disjExtract x)
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ i, DisjInput r n m i) : ℝ) := by
    have : Nonempty (∀ i, DisjInput r n m i) :=
      ⟨(disjSplitEquiv r n m).symm (fun _ _ => false, fun _ _ => ⟨0, by omega⟩)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_eq : ∑ x : ∀ i, DisjInput r n m i, |Φ x| =
      (Fintype.card (∀ i, DisjInput r n m i) : ℝ) := by
    have h1 : 𝔼 x : ∀ i, DisjInput r n m i, |Φ x| = 1 := by
      have h3 : (𝔼 x : ∀ i, DisjInput r n m i, |Φ x|) =
          𝔼 x : ∀ i, DisjInput r n m i, (2 : ℝ) ^ n * |ψ (disjExtract x)| :=
        Finset.expect_congr rfl fun x _ => by
          simp only [Φ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      rw [h3, expect_disjExtract hm (fun z => (2 : ℝ) ^ n * |ψ z|),
        Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, hl1, mul_one]
      simp
    rw [Fintype.expect_eq_sum_div_card] at h1
    exact (div_eq_iff hcard_pos.ne').mp h1 |>.trans (one_mul _)
  have hnorm_pos : 0 < ∑ x, |Φ x| := hnorm_eq.symm ▸ hcard_pos
  have hcorr : γ * (∑ x, |Φ x|) ≤ ∑ x, Φ x * signVal (f (disjExtract x)) := by
    have h1 : 𝔼 x : ∀ i, DisjInput r n m i, Φ x * signVal (f (disjExtract x)) =
        ∑ z, ψ z * signVal (f z) := by
      rw [expect_disjExtract hm (fun z => (2 : ℝ) ^ n * ψ z * signVal (f z)),
        Fintype.expect_eq_sum_div_card]
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
      rw [hcard, div_eq_iff (by positivity), Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [Fintype.expect_eq_sum_div_card] at h1
    rw [(div_eq_iff hcard_pos.ne').mp h1, hnorm_eq]
    exact mul_le_mul_of_nonneg_right hcorr_ψ hcard_pos.le
  set D : ℝ := ((1 / 4 : ℝ) ^ d) ^ ((2 ^ (r + 1) : ℝ)⁻¹)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hD_pow : D ^ (2 ^ (r + 1)) = (1 / 4 : ℝ) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hcast : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by norm_cast
    rw [hcast, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hcyl : ∀ φ : ∀ i, View (DisjInput r n m) i → Bool,
      |∑ x with x ∈ cylinderIntersection φ, Φ x| ≤ D * (∑ x, |Φ x|) := by
    intro φ
    let g : ∀ i : Fin (r + 1), (∀ j, DisjInput r n m j) → ℝ :=
      fun i x => if φ i (view i x) then 1 else 0
    have hcube := pow_expect_mul_prod_le (Finset.univ : Finset (Fin (r + 1))) Φ g
      (fun i _ x e => by simp [g, view_update_self])
      (fun i _ x => by dsimp only [g]; split_ifs <;> norm_num)
    have hprod_ind (x : ∀ i, DisjInput r n m i) :
        (∏ i : Fin (r + 1), g i x) = if x ∈ cylinderIntersection φ then 1 else 0 := by
      by_cases hx : x ∈ cylinderIntersection φ
      · rw [ite_eq_left hx]
        exact Finset.prod_eq_one fun i _ => by simp [g, hx i]
      · rw [ite_eq_right hx]
        simp only [ViewProtocol.mem_viewCylinder] at hx
        push Not at hx
        obtain ⟨i, hi⟩ := hx
        exact Finset.prod_eq_zero (mem_univ i) (by simp [g, hi])
    have hexp_eq :
        𝔼 x, Φ x * ∏ i : Fin (r + 1), g i x =
          (∑ x with x ∈ cylinderIntersection φ, Φ x) /
            (Fintype.card (∀ i, DisjInput r n m i) : ℝ) := by
      simp_rw [hprod_ind, mul_ite, mul_one, mul_zero, Fintype.expect_eq_sum_div_card,
        Finset.sum_filter]
    rw [hexp_eq, Finset.card_univ, Fintype.card_fin] at hcube
    have hbound :
        (|(∑ x with x ∈ cylinderIntersection φ, Φ x) /
          (Fintype.card (∀ i, DisjInput r n m i) : ℝ)|) ^ (2 ^ (r + 1)) ≤ D ^ (2 ^ (r + 1)) := by
      rw [(Even.pow_of_ne_zero even_two (Nat.succ_ne_zero r)).pow_abs, hD_pow]
      exact hcube.trans (cubeExpectation_disjPattern_le hn hm hm_ge ψ horth hl1)
    have habs_le := le_of_pow_le_pow_left₀ (by positivity : 2 ^ (r + 1) ≠ 0) hD_nn hbound
    rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos] at habs_le
    rwa [hnorm_eq]
  have hpow_gd := pow_le_pow_left₀ (by linarith : 0 ≤ γ - 2 * ε)
    (ViewProtocol.PublicCoin.generalized_discrepancy_bound Φ hnorm_pos hcorr hcyl hsol hdepth)
    (2 ^ (r + 1))
  rw [mul_pow, hD_pow, ← pow_mul] at hpow_gd
  have hmul := mul_le_mul_of_nonneg_right hpow_gd (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ d)
  have hcancel : (1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
  rwa [mul_assoc, hcancel, mul_one] at hmul

/-- **Explicit `1 / 4`-error multiparty NOF set disjointness lower bound**
[Chattopadhyay and Ada][ChattopadhyayAda2008], [Lee and Shraibman][LeeShraibman2009]:
for every `r ≥ 1` (`k = r + 1 ≥ 2` players) and `d : ℕ`, setting `n = 6 * d ^ 2 + 1` and
`m = 12 * r * 2 ^ (2 ^ (r + 1)) * (6 * d + 1)`, every public-coin `(r + 1)`-party NOF protocol of
depth at most `c` computing `disjointness (r + 1) (n * m ^ r)` with error at most `1 / 4` satisfies
`d / 2 ^ r ≤ c + 3`. -/
theorem PublicCoin.disjointness_lower_bound_quarter (r d : ℕ) (hr : 1 ≤ r) :
    let n := 6 * d ^ 2 + 1
    let m := 12 * r * 2 ^ (2 ^ (r + 1)) * (6 * d + 1)
    ((d / 2 ^ r - 3 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 4) (disjointness (r + 1) (n * m ^ r)) := by
  intro n m
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [PublicCoin.ecomplexityFun_disjointness_eq_intersect]
  obtain ⟨emb, hemb⟩ := exists_embed_intersect_eq_orBool r n m
  have hred :
      PublicCoin.ecomplexityFun (1 / 4)
          (fun x : ∀ i, DisjInput r n m i => orBool n (disjExtract x)) ≤
        PublicCoin.ecomplexityFun (1 / 4) (intersect (r + 1) (n * m ^ r)) := by
    have hfun : (fun x : ∀ i, DisjInput r n m i => orBool n (disjExtract x)) =
        fun x => intersect (r + 1) (n * m ^ r) (fun i => emb i (x i)) :=
      funext fun x => (hemb x).symm
    rw [hfun]
    exact PublicCoin.ecomplexityFun_comap_le (1 / 4) (intersect (r + 1) (n * m ^ r)) emb
  refine le_trans ?_ hred
  change ((d / 2 ^ r - 3 : ℕ) : ℕ∞) ≤
    PublicCoin.ecomplexity (1 / 4) (fun x b => orBool n (disjExtract x) = b) Set.univ
  rw [ViewProtocol.PublicCoin.le_ecomplexity_iff]
  intro μ hsol
  by_cases hfin : μ.depth = ⊤
  · simp [hfin]
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hc, Nat.cast_le]
    obtain ⟨ψ, horth, hl1, hcorr⟩ := exists_dualPoly_orBool (n := n) (d := d) (by omega)
    have hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ (d + 1) * m := by
      have h1 : n ≤ (d + 1) * (6 * d + 1) := by dsimp only [n]; nlinarith
      have h2 :
          n * (12 * r * 2 ^ (2 ^ (r + 1))) ≤
            (d + 1) * (6 * d + 1) * (12 * r * 2 ^ (2 ^ (r + 1))) :=
        Nat.mul_le_mul_right _ h1
      linarith [
        show n * r * 12 * 2 ^ (2 ^ (r + 1)) = n * (12 * r * 2 ^ (2 ^ (r + 1))) by ring,
        show (d + 1) * m = (d + 1) * (6 * d + 1) * (12 * r * 2 ^ (2 ^ (r + 1))) by
          simp only [m]; ring]
    have hm_pos : 1 ≤ m := by
      have : 0 < 12 * r * 2 ^ (2 ^ (r + 1)) * (6 * d + 1) := by positivity
      exact this
    have hlb := PublicCoin.disjPattern_lower_bound (d := d + 1) (by omega) hm_pos hm_ge
      (γ := 2 / 3) (ε := 1 / 4) (by norm_num) (orBool n) ψ
      (fun S hS => horth S (Nat.lt_succ_iff.mp hS)) hl1 hcorr.le hsol (by rw [hc])
    -- `(1 / 6) ^ (2 ^ (r + 1)) * 4 ^ (d + 1) ≤ 2 ^ (c * 2 ^ (r + 1))`.
    -- Since `6 ≤ 8 = 2 ^ 3`, `4 ^ (d + 1) ≤ 2 ^ ((c + 3) * 2 ^ (r + 1))`.
    have hpow2 : (2 : ℝ) ^ (2 * (d + 1)) ≤ (2 : ℝ) ^ ((c + 3) * 2 ^ (r + 1)) := by
      have h6le8 : (6 : ℝ) ^ (2 ^ (r + 1)) ≤ (8 : ℝ) ^ (2 ^ (r + 1)) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hmul := mul_le_mul_of_nonneg_left hlb
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (2 ^ (r + 1)))
      have hlhs :
          (6 : ℝ) ^ (2 ^ (r + 1)) *
              ((2 / 3 - 2 * (1 / 4 : ℝ)) ^ (2 ^ (r + 1)) * (4 : ℝ) ^ (d + 1)) =
            (4 : ℝ) ^ (d + 1) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      have hrhs : (6 : ℝ) ^ (2 ^ (r + 1)) * (2 : ℝ) ^ (c * 2 ^ (r + 1)) ≤
          (2 : ℝ) ^ ((c + 3) * 2 ^ (r + 1)) := by
        calc _ ≤ (8 : ℝ) ^ (2 ^ (r + 1)) * (2 : ℝ) ^ (c * 2 ^ (r + 1)) :=
              mul_le_mul_of_nonneg_right h6le8 (by positivity)
          _ = (2 : ℝ) ^ (3 * 2 ^ (r + 1)) * (2 : ℝ) ^ (c * 2 ^ (r + 1)) := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
          _ = (2 : ℝ) ^ ((c + 3) * 2 ^ (r + 1)) := by
              rw [← pow_add]
              congr 1
              ring
      have h4eq : (4 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (2 * (d + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      linarith
    have hnat : 2 ^ (2 * (d + 1)) ≤ 2 ^ ((c + 3) * 2 ^ (r + 1)) := by exact_mod_cast hpow2
    have hexp : 2 * (d + 1) ≤ (c + 3) * 2 ^ (r + 1) :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat
    have hdiv : d ≤ (c + 3) * 2 ^ r := by
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      rw [hpow] at hexp
      nlinarith
    have hq : d / 2 ^ r ≤ c + 3 := Nat.div_le_of_le_mul (by linarith [mul_comm (c + 3) (2 ^ r)])
    omega

/-- **Explicit `1 / 3`-error multiparty NOF set disjointness lower bound** (amplified via
`ViewProtocol.PublicCoin.ecomplexity_le_two_mul_mul` with `24` repetitions):
`d / 2 ^ r - 3 ≤ 24 * ecomplexityFun (1 / 3) (disjointness (r + 1) (n * m ^ r))`. -/
theorem PublicCoin.disjointness_lower_bound_one_third (r d : ℕ) (hr : 1 ≤ r) :
    let n := 6 * d ^ 2 + 1
    let m := 12 * r * 2 ^ (2 ^ (r + 1)) * (6 * d + 1)
    ((d / 2 ^ r - 3 : ℕ) : ℕ∞) ≤
      24 * PublicCoin.ecomplexityFun (1 / 3) (disjointness (r + 1) (n * m ^ r)) := by
  intro n m
  have h1 := PublicCoin.disjointness_lower_bound_quarter r d hr
  have h2 : PublicCoin.ecomplexityFun (1 / 4) (disjointness (r + 1) (n * m ^ r)) ≤
      PublicCoin.ecomplexityFun ((8 / 9) ^ 12) (disjointness (r + 1) (n * m ^ r)) := by
    change PublicCoin.ecomplexity (1 / 4)
        (fun x b => disjointness (r + 1) (n * m ^ r) x = b) Set.univ ≤
      PublicCoin.ecomplexity ((8 / 9) ^ 12)
        (fun x b => disjointness (r + 1) (n * m ^ r) x = b) Set.univ
    rw [ViewProtocol.PublicCoin.le_ecomplexity_iff]
    intro μ hsol
    exact ViewProtocol.PublicCoin.ecomplexity_le_depth
      (hsol.mono (by norm_num : ((8 / 9 : ℝ) ^ 12) ≤ 1 / 4) Set.Subset.rfl)
  have h3 := ViewProtocol.PublicCoin.ecomplexity_le_two_mul_mul (view := view)
    (f := disjointness (r + 1) (n * m ^ r)) (A := Set.univ) (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) 12
  rw [show (4 : ℝ) * (1 / 3) * (1 - 1 / 3) = 8 / 9 by norm_num] at h3
  have h3' : PublicCoin.ecomplexityFun ((8 / 9) ^ 12) (disjointness (r + 1) (n * m ^ r)) ≤
      24 * PublicCoin.ecomplexityFun (1 / 3) (disjointness (r + 1) (n * m ^ r)) := by
    simpa only [show (2 : ℕ∞) * (12 : ℕ) = 24 from rfl] using h3
  exact h1.trans (h2.trans h3')

/-- **Unconditional `Ω_k(N ^ (1 / (k + 1)))` polynomial lower bound for `k`-party NOF set
disjointness** [Chattopadhyay and Ada][ChattopadhyayAda2008],
[Lee and Shraibman][LeeShraibman2009]: for every `k ≥ 2`, there is a constant `B > 0` depending
only on `k` such that for every `N : ℕ` and every `1 / 3`-error public-coin `k`-party NOF protocol
of depth at most `c` computing `disjointness k N`, `N ≤ B * (c + 1) ^ (k + 1)`. -/
theorem PublicCoin.disjointness_poly_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℕ, 0 < B ∧ ∀ (N c : ℕ),
      PublicCoin.ecomplexityFun (1 / 3) (disjointness k N) ≤ c →
      N ≤ B * (c + 1) ^ (k + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  set K : ℕ := 12 * r * 2 ^ (2 ^ (r + 1))
  let sz : ℕ → ℕ := fun d => (6 * d ^ 2 + 1) * (K * (6 * d + 1)) ^ r
  -- For any `d`, `sz (d + 1) ≤ 7 * (7 * K) ^ r * (d + 1) ^ (r + 2)`.
  have hsz_le (d : ℕ) : sz (d + 1) ≤ 7 * (7 * K) ^ r * (d + 1) ^ (r + 2) := by
    have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (by omega)
    have h1 : 6 * (d + 1) ^ 2 + 1 ≤ 7 * (d + 1) ^ 2 := by omega
    have h2 : K * (6 * (d + 1) + 1) ≤ (7 * K) * (d + 1) := by nlinarith
    have h3 : (K * (6 * (d + 1) + 1)) ^ r ≤ ((7 * K) * (d + 1)) ^ r := Nat.pow_le_pow_left h2 r
    calc sz (d + 1) ≤ (7 * (d + 1) ^ 2) * ((7 * K) * (d + 1)) ^ r := Nat.mul_le_mul h1 h3
      _ = 7 * (7 * K) ^ r * ((d + 1) ^ 2 * (d + 1) ^ r) := by rw [mul_pow]; ring
      _ = 7 * (7 * K) ^ r * (d + 1) ^ (r + 2) := by rw [← pow_add, add_comm 2 r]
  -- Choose `B := 7 * (7 * K) ^ r * (30 * 2 ^ r) ^ (r + 2)`.
  set B : ℕ := 7 * (7 * K) ^ r * (30 * 2 ^ r) ^ (r + 2)
  have hK_pos : 0 < K := by positivity
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun N c hc => ?_⟩
  -- Let `d` be the largest natural number with `sz d ≤ N` (or `d = 0` if `N < sz 1`).
  have hex_gt : ∃ t : ℕ, N < sz t := by
    refine ⟨N + 1, ?_⟩
    have hK1 : 1 ≤ (K * (6 * (N + 1) + 1)) ^ r := Nat.one_le_pow r _ (by positivity)
    have h1 : N < 6 * (N + 1) ^ 2 + 1 := by nlinarith
    calc N < 6 * (N + 1) ^ 2 + 1 := h1
      _ ≤ (6 * (N + 1) ^ 2 + 1) * (K * (6 * (N + 1) + 1)) ^ r :=
        Nat.le_mul_of_pos_right _ hK1
  let t₀ := Nat.find hex_gt
  have ht₀ : N < sz t₀ := Nat.find_spec hex_gt
  rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
  · -- `N < sz 0 = K ^ r ≤ B ≤ B * (c + 1) ^ (r + 2)`.
    have hN0 : N < sz 0 := h0 ▸ ht₀
    have hsz0 : sz 0 ≤ 7 * (7 * K) ^ r := by
      have : K ^ r ≤ (7 * K) ^ r := Nat.pow_le_pow_left (by omega) r
      simp only [sz, Nat.zero_pow (by omega : 0 < 2), mul_zero, zero_add, one_mul, mul_one]
      omega
    have h1 : 7 * (7 * K) ^ r ≤ B := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : B ≤ B * (c + 1) ^ (r + 1 + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · set d := t₀ - 1
    have hd_lt : d < t₀ := by omega
    have hsz_d : sz d ≤ N := not_lt.mp (Nat.find_min hex_gt hd_lt)
    have hN_lt : N < sz (d + 1) := by rwa [show d + 1 = t₀ by omega]
    -- Show `d + 1 ≤ 30 * 2 ^ r * (c + 1)`.
    have hd_bound : d + 1 ≤ 30 * 2 ^ r * (c + 1) := by
      have hlb := PublicCoin.disjointness_lower_bound_one_third r d hr
      have hmono := PublicCoin.ecomplexityFun_disjointness_mono (1 / 3) (k := r + 1) hsz_d
      have hcomb : ((d / 2 ^ r - 3 : ℕ) : ℕ∞) ≤ 24 * (c : ℕ∞) :=
        hlb.trans (by gcongr; exact hmono.trans hc)
      have hnat : d / 2 ^ r - 3 ≤ 24 * c := by
        have : ((d / 2 ^ r - 3 : ℕ) : ℕ∞) ≤ ((24 * c : ℕ) : ℕ∞) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcomb
        exact Nat.cast_le.mp this
      have hdiv_le : d / 2 ^ r ≤ 24 * c + 3 := by omega
      have hlt_mul : d < 2 ^ r * (d / 2 ^ r + 1) := Nat.lt_mul_div_succ d (by positivity)
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      nlinarith
    have hN_le : N ≤ 7 * (7 * K) ^ r * (d + 1) ^ (r + 2) := (le_of_lt hN_lt).trans (hsz_le d)
    have hpow_d : (d + 1) ^ (r + 2) ≤ (30 * 2 ^ r * (c + 1)) ^ (r + 2) :=
      Nat.pow_le_pow_left hd_bound (r + 2)
    rw [mul_pow] at hpow_d
    calc N ≤ 7 * (7 * K) ^ r * (d + 1) ^ (r + 2) := hN_le
      _ ≤ 7 * (7 * K) ^ r * ((30 * 2 ^ r) ^ (r + 2) * (c + 1) ^ (r + 2)) :=
          Nat.mul_le_mul_left _ hpow_d
      _ = B * (c + 1) ^ (r + 1 + 1) := by ring

/-- **Super-polylogarithmic `k`-party NOF set disjointness lower bound**: for every `k ≥ 2` and
every exponent `p : ℕ`, there exists `N₀` such that for all `N ≥ N₀`,
`(Nat.log 2 N) ^ p < NOF.PublicCoin.ecomplexityFun (1 / 3) (NOF.disjointness k N)`. -/
theorem PublicCoin.disjointness_superpolylog (k p : ℕ) (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.log 2 N ^ p : ℕ) : ℕ∞) < PublicCoin.ecomplexityFun (1 / 3) (disjointness k N) := by
  obtain ⟨B, _, hB⟩ := PublicCoin.disjointness_poly_lower_bound k hk
  -- Elementary bound: `∀ K C, ∃ T, ∀ t ≥ T, C * t ^ K < 2 ^ t`.
  have hpow : ∀ K C : ℕ, ∃ T : ℕ, ∀ t ≥ T, C * t ^ K < 2 ^ t := by
    intro K C
    refine ⟨(K + 1) * (C * (K + 1) ^ K + 1), fun t ht => ?_⟩
    set q := t / (K + 1)
    have hq_ge : C * (K + 1) ^ K + 1 ≤ q := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).2 (by
      simpa [mul_comm] using ht)
    have ht_lt : t < (K + 1) * (q + 1) := Nat.lt_mul_div_succ t (Nat.succ_pos K)
    calc C * t ^ K
        ≤ C * ((K + 1) * (q + 1)) ^ K :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left ht_lt.le K)
      _ = C * (K + 1) ^ K * (q + 1) ^ K := by rw [mul_pow, mul_assoc]
      _ < (q + 1) * (q + 1) ^ K :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Nat.succ_pos q))
      _ = (q + 1) ^ (K + 1) := by rw [pow_succ']
      _ ≤ (2 ^ q) ^ (K + 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)) (K + 1)
      _ = 2 ^ (q * (K + 1)) := (pow_mul 2 q (K + 1)).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self t (K + 1))
  obtain ⟨T, hT⟩ := hpow (p * (k + 1)) (B * 2 ^ (k + 1))
  refine ⟨2 ^ max T 1, fun N hN => ?_⟩
  by_contra hle
  push Not at hle
  have hbound := hB N (Nat.log 2 N ^ p) hle
  set t := Nat.log 2 N
  have ht_ge : max T 1 ≤ t := by
    have h1 := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have h2t_le : 2 ^ t ≤ N := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ max T 1 := Nat.one_le_pow _ 2 (by omega)
    omega)
  have ht_pos : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
  have htp_pos : 1 ≤ t ^ p := Nat.one_le_pow p t ht_pos
  have hpoly : B * (t ^ p + 1) ^ (k + 1) ≤ B * 2 ^ (k + 1) * t ^ (p * (k + 1)) := by
    have h1 : t ^ p + 1 ≤ 2 * t ^ p := by omega
    have h2 : (t ^ p + 1) ^ (k + 1) ≤ (2 * t ^ p) ^ (k + 1) := Nat.pow_le_pow_left h1 (k + 1)
    rw [mul_pow, ← pow_mul] at h2
    calc B * (t ^ p + 1) ^ (k + 1) ≤ B * (2 ^ (k + 1) * t ^ (p * (k + 1))) :=
          Nat.mul_le_mul_left B h2
      _ = B * 2 ^ (k + 1) * t ^ (p * (k + 1)) := by ring
  have hlt := hT t (le_trans (le_max_left _ _) ht_ge)
  omega

end Cslib.Communication.NOF
