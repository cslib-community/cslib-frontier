/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Basic
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.Basic
public import CslibFrontier.GameTheory.Bimatrix.PPADHardness.WellSupported
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Hardness
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.BrouwerReduction
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.GCircuitReduction
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `PPAD`-completeness of two-player Nash equilibria, `BrouwerF1`, and `Poly3GCircuit`

This module composes the Chen-Deng-Teng reduction chain [ChenDengTeng2009] on native multi-tape
Turing-machine polynomial-time search reductions (`Cslib.Complexity.SearchReducible`):

`EndOfLine ≤ Sperner2D ≤ BrouwerF1 ≤ Poly3GCircuit ≤ PolyBimatrixNash 13 1`
`≤ PolyBimatrixNash num den`

and `Poly3GCircuit ≤ BimatrixNash`, combining with `BimatrixNash_mem_PPAD` and
`Sperner2D_searchComplete` to establish the flagship `PPAD`-completeness theorems of
[ChenDengTeng2009] (Theorems 1.1, 1.2, 4.6, 5.1, and the `PPAD`-completeness clause of
Theorem 5.2) together with bit-truncation approximation of exact Nash equilibria
(Proposition 2.3).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.bitTrunc`: componentwise `P`-bit truncation
  `⌊2 ^ P * x i⌋ / 2 ^ P`.
* `Cslib.GameTheory.BimatrixGame.bitApprox`: `ℓ₁`-normalized `P`-bit approximation of a mixed
  strategy.

## Main results

* `Cslib.Complexity.BrouwerF1_mem_PPAD`, `Cslib.Complexity.BrouwerF1_searchComplete`:
  `BrouwerF1` is `PPAD`-complete ([ChenDengTeng2009], Theorem 4.6 for `f₁ = 3` in the
  three-bit presentation of Section 8).
* `Cslib.Complexity.Poly3GCircuit_searchHard`, `Cslib.Complexity.Poly3GCircuit_searchComplete`:
  `Poly3GCircuit` is `PPAD`-complete ([ChenDengTeng2009], Lemmas 5.6-5.7).
* `Cslib.GameTheory.BimatrixCode.BimatrixNash_searchHard`,
  `Cslib.GameTheory.BimatrixCode.BimatrixNash_searchComplete`: exact rational two-player Nash
  equilibrium (`BimatrixNash`) is `PPAD`-complete ([ChenDengTeng2009], Theorem 1.1 and
  Theorem 5.2, `PPAD`-completeness clause).
* `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchHard`,
  `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchComplete`: `PolyBimatrixNash num den` is
  `PPAD`-complete for every `0 < num` and `den : ℕ` ([ChenDengTeng2009], Theorems 1.2 and 5.1).
  For `den > 0`, `IsRationalPolyApproxNash num den` encodes `n ^ (-(num / den))`-approximate
  rational Nash equilibria (via `(n : ℚ) ^ num * (max 0 r) ^ den ≤ 1`), covering all positive
  rational exponents `num / den > 0`; for `den = 0`, it branches to `r ≤ 0`, i.e., exact
  rational Nash equilibrium on positively normalized square games (not `n ^ (-(num / 0))`).
* `Cslib.GameTheory.BimatrixCode.not_PolyBimatrixNash_mem_FPSearch_of_not_PPAD_subset_FPSearch`:
  fixed-exponent `FPSearch` exclusion corollary: if `¬ PPAD enc ⊆ FPSearch enc`, then
  `PolyBimatrixNash num den ∉ FPSearch encBimatrix` for every `0 < num` and `den : ℕ` (with
  `den > 0` encoding `n ^ (-(num / den))`-approximate Nash and `den = 0` encoding exact rational
  Nash `r ≤ 0`, both subject to the cubic witness-length bound `witnessPoly`). A formal FPTAS
  definition and witness-length rounding bridge into `witnessPoly` for `den > 0`
  ([ChenDengTeng2009], Theorems 1.3 and 5.2) are left open.
* `Cslib.GameTheory.BimatrixGame.bitApprox_isApproxNash`: the normalized `P`-bit truncation of any
  exact Nash equilibrium of a `[0, 1]`-normalized `M × N` game with `|M|, |N| ≤ 2 ^ P` is a
  `(3 * max |M| |N| / 2 ^ P)`-approximate Nash equilibrium ([ChenDengTeng2009], Proposition 2.3).

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 1 (Theorems 1.1 and 1.2, p. 7), Section 2
  (Proposition 2.3, p. 14), Section 4.1 (Theorem 4.6, p. 18), and Section 5 (Theorem 5.1 and
  the `PPAD`-completeness clause of Theorem 5.2, p. 21).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009] (historical background).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009CACM] (expository background).
* [P. W. Goldberg and C. H. Papadimitriou, *Reducibility Among Equilibrium
  Problems*][GoldbergPapadimitriou2006] (historical background).
* Reuses in-repo `TFNP`, `PPAD`, `Sperner2D`, `BrouwerF1`, `Poly3GCircuit`, and `Bimatrix` modules
  authored by Christian Reitwiessner and Samuel Schlesinger.
-/

public section

namespace Cslib.Complexity

open Cslib.GameTheory.BimatrixCode

/-! ### `PPAD`-completeness of `BrouwerF1` and `Poly3GCircuit` -/

/-- **`BrouwerF1` is in `PPAD`.** -/
theorem BrouwerF1_mem_PPAD : BrouwerF1 ∈ PPAD encBrouwerF1 :=
  BrouwerF1_searchReducible_Poly3GCircuit.mem_PPAD BrouwerF1_mem_FNP Poly3GCircuit_mem_PPAD

/-- **`BrouwerF1` is `PPAD`-complete** ([ChenDengTeng2009], Theorem 4.6 for `f₁ = 3` in the
three-bit circuit presentation of Section 8). -/
theorem BrouwerF1_searchComplete : SearchComplete @PPAD encBrouwerF1 BrouwerF1 :=
  ⟨BrouwerF1_mem_PPAD, BrouwerF1_searchHard⟩

/-- **`Poly3GCircuit` is `PPAD`-hard** ([ChenDengTeng2009], Lemma 5.6). -/
theorem Poly3GCircuit_searchHard : SearchHard @PPAD encGCircuit Poly3GCircuit :=
  BrouwerF1_searchHard.trans BrouwerF1_searchReducible_Poly3GCircuit

/-- **`Poly3GCircuit` is `PPAD`-complete** ([ChenDengTeng2009], Lemmas 5.6 and 5.7). -/
theorem Poly3GCircuit_searchComplete : SearchComplete @PPAD encGCircuit Poly3GCircuit :=
  ⟨Poly3GCircuit_mem_PPAD, Poly3GCircuit_searchHard⟩

end Cslib.Complexity

namespace Cslib.GameTheory.BimatrixCode

open Cslib.Complexity

/-! ### `PPAD`-completeness of exact and inverse-polynomial approximate bimatrix Nash -/

/-- **Two-player rational Nash equilibrium is `PPAD`-hard** ([ChenDengTeng2009], Theorem 5.2,
`PPAD`-completeness clause). -/
theorem BimatrixNash_searchHard : SearchHard @PPAD encBimatrix BimatrixNash :=
  Poly3GCircuit_searchHard.trans Poly3GCircuit_searchReducible_BimatrixNash

/-- **Two-player rational Nash equilibrium is `PPAD`-complete** ([ChenDengTeng2009], Theorem 1.1
and Theorem 5.2, `PPAD`-completeness clause). -/
theorem BimatrixNash_searchComplete : SearchComplete @PPAD encBimatrix BimatrixNash :=
  ⟨BimatrixNash_mem_PPAD, BimatrixNash_searchHard⟩

/-- **`PolyBimatrixNash num den` is `PPAD`-hard** for every `0 < num` and `den : ℕ`
([ChenDengTeng2009], Theorems 1.2 and 5.1). For `den > 0`, `IsRationalPolyApproxNash num den`
encodes `n ^ (-(num / den))`-approximate rational Nash equilibria (via
`(n : ℚ) ^ num * (max 0 r) ^ den ≤ 1`), covering every positive rational exponent `num / den > 0`;
for `den = 0`, it branches to `r ≤ 0`, i.e., exact rational Nash equilibrium on positively
normalized square games (not `n ^ (-(num / 0))`). -/
theorem PolyBimatrixNash_searchHard {num den : ℕ} (hnum : 0 < num) :
    SearchHard @PPAD encBimatrix (PolyBimatrixNash num den) :=
  Poly3GCircuit_searchHard.trans
    (Poly3GCircuit_searchReducible_Poly13Bimatrix.trans
      (PolyBimatrixNash_searchReducible_of_pos Nat.one_pos hnum))

/-- **`PolyBimatrixNash num den` is `PPAD`-complete** for every `0 < num` and `den : ℕ`
([ChenDengTeng2009], Theorems 1.2 and 5.1). For `den > 0`, `IsRationalPolyApproxNash num den`
encodes `n ^ (-(num / den))`-approximate rational Nash equilibria (via
`(n : ℚ) ^ num * (max 0 r) ^ den ≤ 1`), covering every positive rational exponent `num / den > 0`;
for `den = 0`, it branches to `r ≤ 0`, i.e., exact rational Nash equilibrium on positively
normalized square games (not `n ^ (-(num / 0))`). -/
theorem PolyBimatrixNash_searchComplete {num den : ℕ} (hnum : 0 < num) :
    SearchComplete @PPAD encBimatrix (PolyBimatrixNash num den) :=
  ⟨PolyBimatrixNash_mem_PPAD num den, PolyBimatrixNash_searchHard hnum⟩

/-- **Fixed-exponent `FPSearch` exclusion corollary:** if `¬ PPAD enc ⊆ FPSearch enc` for some
instance encoding `enc`, then `PolyBimatrixNash num den ∉ FPSearch encBimatrix` for every
`0 < num` and `den : ℕ`. For `den > 0`, `IsRationalPolyApproxNash num den` encodes
`n ^ (-(num / den))`-approximate rational Nash equilibria (via
`(n : ℚ) ^ num * (max 0 r) ^ den ≤ 1`), whereas for `den = 0` it branches to `r ≤ 0`, i.e., exact
rational Nash equilibrium on positively normalized square games (not `n ^ (-(num / 0))`).
Because `PolyBimatrixNash num den` enforces the cubic witness-length bound `witnessPoly` (and
demands exact rational Nash at `den = 0`), bridging a general FPTAS into `PolyBimatrixNash num den`
would require defining an FPTAS predicate and rounding witnesses into `witnessPoly` for `den > 0`;
deriving a formal no-FPTAS theorem ([ChenDengTeng2009], Theorems 1.3 and 5.2) is left open. -/
theorem not_PolyBimatrixNash_mem_FPSearch_of_not_PPAD_subset_FPSearch
    {α : Type} {enc : α ↪ List Bool} (hnot : ¬ PPAD enc ⊆ FPSearch enc)
    {num den : ℕ} (hnum : 0 < num) :
    PolyBimatrixNash num den ∉ FPSearch encBimatrix :=
  fun hmem => hnot ((PolyBimatrixNash_searchHard hnum).subset_FPSearch
    (fun _ => PPAD_subset_TFNP.trans TFNP_subset_FNP) hmem enc)

end Cslib.GameTheory.BimatrixCode

namespace Cslib.GameTheory.BimatrixGame

open Finset Matrix

/-! ### `P`-bit approximation of Nash equilibria (CDT Proposition 2.3) -/

/-- Componentwise `P`-bit binary truncation `⌊2 ^ P * x i⌋ / 2 ^ P` of a vector `x`
([ChenDengTeng2009], Section 2, p. 14). -/
noncomputable def bitTrunc {ι : Type*} (P : ℕ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (⌊(2 : ℝ) ^ P * x i⌋ : ℝ) / (2 : ℝ) ^ P

/-- Componentwise formula for `bitTrunc`. -/
@[simp, scoped grind =]
theorem bitTrunc_apply {ι : Type*} (P : ℕ) (x : ι → ℝ) (i : ι) :
    bitTrunc P x i = (⌊(2 : ℝ) ^ P * x i⌋ : ℝ) / (2 : ℝ) ^ P := by
  unfold bitTrunc
  rfl

/-- `ℓ₁`-normalized `P`-bit approximation `bitTrunc P x / ∑ k, bitTrunc P x k` of a mixed strategy
([ChenDengTeng2009], Proposition 2.3, p. 14). -/
noncomputable def bitApprox {ι : Type*} [Fintype ι] (P : ℕ) (x : ι → ℝ) : ι → ℝ :=
  fun i => bitTrunc P x i / ∑ k : ι, bitTrunc P x k

/-- Componentwise formula for `bitApprox`. -/
@[simp, scoped grind =]
theorem bitApprox_apply {ι : Type*} [Fintype ι] (P : ℕ) (x : ι → ℝ) (i : ι) :
    bitApprox P x i = bitTrunc P x i / ∑ k : ι, bitTrunc P x k := by
  unfold bitApprox
  rfl

private lemma bitTrunc_bounds {ι : Type*} [Fintype ι] {P : ℕ} {x : ι → ℝ}
    (hx : IsMixedStrategy x) (hP : Fintype.card ι ≤ 2 ^ P) :
    (∀ i, 0 ≤ bitTrunc P x i ∧ bitTrunc P x i ≤ x i ∧
      x i - bitTrunc P x i < 1 / (2 : ℝ) ^ P) ∧
    0 < ∑ i : ι, bitTrunc P x i ∧
    ∑ i : ι, bitTrunc P x i ≤ 1 ∧
    1 - ∑ i : ι, bitTrunc P x i ≤ (Fintype.card ι : ℝ) / (2 : ℝ) ^ P := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hpt (i : ι) : 0 ≤ bitTrunc P x i ∧ bitTrunc P x i ≤ x i ∧
      x i - bitTrunc P x i < 1 / (2 : ℝ) ^ P := by
    rw [bitTrunc_apply]
    have hfl_nn : (0 : ℝ) ≤ (⌊(2 : ℝ) ^ P * x i⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.2 (mul_nonneg h2pos.le (hx.nonneg i))
    have hfl_le : (⌊(2 : ℝ) ^ P * x i⌋ : ℝ) ≤ (2 : ℝ) ^ P * x i := Int.floor_le _
    have hfl_lt : (2 : ℝ) ^ P * x i < (⌊(2 : ℝ) ^ P * x i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨div_nonneg hfl_nn h2pos.le, (div_le_iff₀ h2pos).2 (by linarith), ?_⟩
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]
    linarith
  have hne : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨i, _⟩ := hx.exists_pos
    exact ⟨i, Finset.mem_univ i⟩
  have hdiff_lt : 1 - ∑ i : ι, bitTrunc P x i < (Fintype.card ι : ℝ) / (2 : ℝ) ^ P := by
    rw [← hx.sum_eq_one, ← Finset.sum_sub_distrib]
    calc ∑ i : ι, (x i - bitTrunc P x i)
        < ∑ _i : ι, (1 / (2 : ℝ) ^ P) := Finset.sum_lt_sum_of_nonempty hne fun i _ => (hpt i).2.2
      _ = (Fintype.card ι : ℝ) / (2 : ℝ) ^ P := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  have hcard_le : (Fintype.card ι : ℝ) / (2 : ℝ) ^ P ≤ 1 :=
    (div_le_one h2pos).2 (by exact_mod_cast hP)
  have hsum_le : ∑ i : ι, bitTrunc P x i ≤ 1 := by
    rw [← hx.sum_eq_one]
    exact Finset.sum_le_sum fun i _ => (hpt i).2.1
  exact ⟨hpt, by linarith, hsum_le, hdiff_lt.le⟩

/-- For any mixed strategy `x` on `ι` with `|ι| ≤ 2 ^ P`, `bitApprox P x` is a mixed strategy. -/
theorem isMixedStrategy_bitApprox {ι : Type*} [Fintype ι] {P : ℕ} {x : ι → ℝ}
    (hx : IsMixedStrategy x) (hP : Fintype.card ι ≤ 2 ^ P) :
    IsMixedStrategy (bitApprox P x) := by
  obtain ⟨hpt, hpos, -, -⟩ := bitTrunc_bounds hx hP
  refine isMixedStrategy_iff.2 ⟨fun i => div_nonneg (hpt i).1 hpos.le, ?_⟩
  simp only [bitApprox_apply, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']

private lemma dotProduct_sub_le_sum_sub {ι : Type*} [Fintype ι] {a b w : ι → ℝ}
    (hab : ∀ k, b k ≤ a k) (hw : ∀ k, w k ≤ 1) :
    a ⬝ᵥ w - b ⬝ᵥ w ≤ ∑ k, a k - ∑ k, b k := by
  simp only [dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (sub_nonneg.2 (hab k)) (hw k)

private lemma bitApprox_isApproxBestResponse₁ {M N : Type*} [Fintype M] [Fintype N]
    {G : BimatrixGame M N}
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hbr : ∀ i : M, (G.A *ᵥ y) i ≤ G.payoff₁ x y)
    {P : ℕ} (hM : Fintype.card M ≤ 2 ^ P) (hN : Fintype.card N ≤ 2 ^ P) :
    G.IsApproxBestResponse₁
      (((Fintype.card M : ℝ) + 2 * (Fintype.card N : ℝ)) / (2 : ℝ) ^ P)
      (bitApprox P x) (bitApprox P y) := by
  obtain ⟨hptX, hSx_pos, hSx_le, hSx_gap⟩ := bitTrunc_bounds hx hM
  obtain ⟨hptY, hSy_pos, hSy_le, hSy_gap⟩ := bitTrunc_bounds hy hN
  set xt := bitTrunc P x
  set yt := bitTrunc P y
  set xb := bitApprox P x
  set yb := bitApprox P y
  have hxb_ge (i : M) : xt i ≤ xb i :=
    (le_div_iff₀ hSx_pos).2 (mul_le_of_le_one_right (hptX i).1 hSx_le)
  have hyb_ge (j : N) : yt j ≤ yb j :=
    (le_div_iff₀ hSy_pos).2 (mul_le_of_le_one_right (hptY j).1 hSy_le)
  have hxb_mix : IsMixedStrategy xb := isMixedStrategy_bitApprox hx hM
  have hyb_mix : IsMixedStrategy yb := isMixedStrategy_bitApprox hy hN
  refine isApproxBestResponse₁_iff_pure.2 ⟨hxb_mix, fun i => ?_⟩
  have h1 : (G.A *ᵥ yb) i - (G.A *ᵥ yt) i ≤ (Fintype.card N : ℝ) / (2 : ℝ) ^ P := by
    have h := dotProduct_sub_le_sum_sub hyb_ge fun j => (hA i j).2
    rw [hyb_mix.sum_eq_one, dotProduct_comm yb, dotProduct_comm yt] at h
    change (G.A *ᵥ yb) i - (G.A *ᵥ yt) i ≤ 1 - ∑ k, yt k at h
    linarith
  have h2 : (G.A *ᵥ yt) i ≤ (G.A *ᵥ y) i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hptY j).2.1 (hA i j).1
  have h4 : G.payoff₁ x y - xt ⬝ᵥ (G.A *ᵥ y) ≤ (Fintype.card M : ℝ) / (2 : ℝ) ^ P := by
    have hAy_le (k : M) : (G.A *ᵥ y) k ≤ 1 :=
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA k j).2 (hy.nonneg j)).trans_eq
        (by simp [hy.sum_eq_one])
    have h := dotProduct_sub_le_sum_sub (fun k => (hptX k).2.1) hAy_le
    rw [hx.sum_eq_one, ← payoff₁_eq_dotProduct] at h
    linarith
  have h5 : xt ⬝ᵥ (G.A *ᵥ y) - xt ⬝ᵥ (G.A *ᵥ yt) ≤ (Fintype.card N : ℝ) / (2 : ℝ) ^ P := by
    have hrow (k : M) : (G.A *ᵥ y) k - (G.A *ᵥ yt) k ≤ (Fintype.card N : ℝ) / (2 : ℝ) ^ P := by
      have h := dotProduct_sub_le_sum_sub (fun j => (hptY j).2.1) fun j => (hA k j).2
      rw [hy.sum_eq_one, dotProduct_comm y, dotProduct_comm yt] at h
      change (G.A *ᵥ y) k - (G.A *ᵥ yt) k ≤ 1 - ∑ k, yt k at h
      linarith
    have hle : ∑ k : M, xt k * ((G.A *ᵥ y) k - (G.A *ᵥ yt) k) ≤
        ∑ k : M, xt k * ((Fintype.card N : ℝ) / (2 : ℝ) ^ P) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (hptX k).1
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_mul] at hle ⊢
    exact hle.trans (mul_le_of_le_one_left (by positivity) hSx_le)
  have h6 : xt ⬝ᵥ (G.A *ᵥ yt) ≤ xb ⬝ᵥ (G.A *ᵥ yt) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hxb_ge k)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hA k j).1 (hptY j).1)
  have h7 : xb ⬝ᵥ (G.A *ᵥ yt) ≤ G.payoff₁ xb yb := by
    rw [payoff₁_eq_dotProduct]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hyb_ge j) (hA k j).1)
      (hxb_mix.nonneg k)
  have hsum_err : ((Fintype.card M : ℝ) + 2 * (Fintype.card N : ℝ)) / (2 : ℝ) ^ P =
      (Fintype.card M : ℝ) / (2 : ℝ) ^ P + (Fintype.card N : ℝ) / (2 : ℝ) ^ P +
        (Fintype.card N : ℝ) / (2 : ℝ) ^ P := by ring
  linarith [hbr i]

/-- **CDT Proposition 2.3:** for any exact Nash equilibrium `(x, y)` of a `[0, 1]`-normalized
`M × N` bimatrix game `G` and any precision `P` with `|M| ≤ 2 ^ P` and `|N| ≤ 2 ^ P`, the
normalized `P`-bit approximation `(bitApprox P x, bitApprox P y)` is a
`(3 * max |M| |N| / 2 ^ P)`-approximate Nash equilibrium of `G`. -/
theorem bitApprox_isApproxNash {M N : Type*} [Fintype M] [Fintype N]
    {G : BimatrixGame M N}
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {x : M → ℝ} {y : N → ℝ} (hNash : G.IsNash x y)
    {P : ℕ} (hM : Fintype.card M ≤ 2 ^ P) (hN : Fintype.card N ≤ 2 ^ P) :
    G.IsApproxNash (3 * (max (Fintype.card M) (Fintype.card N) : ℝ) / (2 : ℝ) ^ P)
      (bitApprox P x) (bitApprox P y) := by
  obtain ⟨hbr1, hbr2⟩ := isNash_iff.1 hNash
  obtain ⟨hx, hp1⟩ := isBestResponse₁_iff_le_payoff₁.1 hbr1
  obtain ⟨hy, hp2⟩ := isBestResponse₂_iff_le_payoff₂.1 hbr2
  have h1 := bitApprox_isApproxBestResponse₁ hA hx hy hp1 hM hN
  have hbr2_sw : ∀ j : N, (G.swap.A *ᵥ x) j ≤ G.swap.payoff₁ y x := fun j => by
    simpa only [swap_A, mulVec_transpose, payoff₁_swap] using hp2 j
  have h2 := bitApprox_isApproxBestResponse₁ (G := G.swap)
    (fun j i => by simpa only [swap_A, transpose_apply] using hB i j) hy hx hbr2_sw hN hM
  have h2' : G.IsApproxBestResponse₂
      (((Fintype.card N : ℝ) + 2 * (Fintype.card M : ℝ)) / (2 : ℝ) ^ P)
      (bitApprox P y) (bitApprox P x) := by
    rw [isApproxBestResponse₂_iff_pure]
    obtain ⟨hyb, hbr⟩ := isApproxBestResponse₁_iff_pure.1 h2
    exact ⟨hyb, fun j => by simpa only [swap_A, mulVec_transpose, payoff₁_swap] using hbr j⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hmaxM : (Fintype.card M : ℝ) ≤ (max (Fintype.card M) (Fintype.card N) : ℝ) := by
    exact_mod_cast le_max_left (Fintype.card M) (Fintype.card N)
  have hmaxN : (Fintype.card N : ℝ) ≤ (max (Fintype.card M) (Fintype.card N) : ℝ) := by
    exact_mod_cast le_max_right (Fintype.card M) (Fintype.card N)
  have hm1 : ((Fintype.card M : ℝ) + 2 * (Fintype.card N : ℝ)) / (2 : ℝ) ^ P ≤
      3 * (max (Fintype.card M) (Fintype.card N) : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (by linarith) h2pos.le
  have hm2 : ((Fintype.card N : ℝ) + 2 * (Fintype.card M : ℝ)) / (2 : ℝ) ^ P ≤
      3 * (max (Fintype.card M) (Fintype.card N) : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (by linarith) h2pos.le
  exact ⟨⟨h1.1, fun x' hx' => (h1.2 x' hx').trans (by linarith)⟩,
    ⟨h2'.1, fun y' hy' => (h2'.2 y' hy').trans (by linarith)⟩⟩

end Cslib.GameTheory.BimatrixGame
