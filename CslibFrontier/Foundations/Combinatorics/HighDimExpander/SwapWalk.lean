/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Swap walks, local spectral expansion, and up-down sampling on weighted HDXs

Formalization of two-sided local spectral expansion, the sharp double-inductive swap-walk spectral
bound, the expander mixing lemma for swap walks, and the inclusion-sampling up-down operator
variance bound on finite weighted pure simplicial complexes.

## Main definitions

* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk`: the disjoint swap-walk operator
  `(S_{a,b} f)(s) = ∑_{t ∈ X_s(b)} μ_{s, b}(t) * f(t)` mapping `L²(X(b), μ_b)` to `L²(X(a), μ_a)`.
* `Cslib.HighDimExpander.WeightedPureComplex.IsTwoSidedHDX`: predicate requiring every link
  `1`-skeleton non-lazy walk `A_τ = S_{1,1}^{(X_τ)}` (`|τ| + 2 ≤ d`) to have squared operator
  norm at most `λ²` on functions orthogonal to the constants.
* `Cslib.HighDimExpander.WeightedPureComplex.upOp`: the inclusion averaging operator `U_{a→m}`.
* `Cslib.HighDimExpander.WeightedPureComplex.downOp`: the adjoint conditional-expectation
  operator `D_{m→a}`.

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_adjoint`: `S_{a,b}* = S_{b,a}`.
* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_normSq_le_sharp`: sharp double-inductive
  bound `‖S_{a,b} f‖² ≤ (1 - (1 - λ²)^(a * b)) * ‖f‖²` for `f ⊥ 1` and `λ ∈ [0, 1]`.
* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_normSq_le`: bound
  `‖S_{a,b} f‖² ≤ a * b * λ² * ‖f‖²` for all `λ ≥ 0` and `f ⊥ 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_expander_mixing`: two-level expander mixing
  lemma `|⟨1_A, S_{a,b} 1_B⟩ - μ_a(A) μ_b(B)| ≤ √(ab) λ √(p(1-p) q(1-q))`.
* `Cslib.HighDimExpander.WeightedPureComplex.upOp_adjoint_downOp`: `U_{a→m}* = D_{m→a}`.
* `Cslib.HighDimExpander.WeightedPureComplex.upOp_normSq_le`:
  `‖U_{a→m} ψ‖² ≤ (a²/m + aλ) ‖ψ‖²` for `ψ ⊥ 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.downOp_normSq_le`:
  `‖D_{m→a} f‖² ≤ (a²/m + aλ) ‖f‖²` for `f ⊥ 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.downOp_variance_indicator_le`: inclusion-sampling
  variance bound `Var_{u ∼ μ_a}(D_{m→a} 1_A) ≤ (a²/m + aλ) * p * (1 - p) ≤ (a²/m + aλ) * p`.
-/

@[expose] public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ}

/-- The disjoint swap-walk operator `S_{a,b}` sending `f : Finset α → ℝ` on `X(b)` to
`(S_{a,b} f)(s) = ∑_{t ∈ X_s(b)} μ_{s, b}(t) * f(t)` on `X(a)`. -/
noncomputable def swapWalk (W : WeightedPureComplex α d) (a b : ℕ)
    (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ t ∈ W.complex.linkLevel s b, W.condWeight a s b t * f t

/-- Linearity of `swapWalk` under addition. -/
theorem swapWalk_add (W : WeightedPureComplex α d) (a b : ℕ) (f g : Finset α → ℝ)
    (s : Finset α) :
    W.swapWalk a b (fun t => f t + g t) s = W.swapWalk a b f s + W.swapWalk a b g s := by
  simp only [swapWalk, mul_add, sum_add_distrib]

/-- Linearity of `swapWalk` under subtraction. -/
theorem swapWalk_sub (W : WeightedPureComplex α d) (a b : ℕ) (f g : Finset α → ℝ)
    (s : Finset α) :
    W.swapWalk a b (fun t => f t - g t) s = W.swapWalk a b f s - W.swapWalk a b g s := by
  simp only [swapWalk, mul_sub, sum_sub_distrib]

/-- Action of `swapWalk` on constant functions (`s ∈ X(a)`). -/
theorem swapWalk_const (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    (c : ℝ) {s : Finset α} (hs : s ∈ W.complex.level a) :
    W.swapWalk a b (fun _ => c) s = c := by
  unfold swapWalk
  rw [← sum_mul, W.sum_condWeight_eq_one hab hs, one_mul]

private theorem wdot_swapWalk_expand (W : WeightedPureComplex α d) (a b : ℕ)
    (h f : Finset α → ℝ) :
    wdot (W.complex.level a) (W.weight a) h (W.swapWalk a b f) =
      ∑ s ∈ W.complex.level a, ∑ t ∈ W.complex.level b,
        if t ∈ W.complex.linkLevel s b then
          W.weight a s * W.condWeight a s b t * (h s * f t) else 0 := by
  unfold wdot swapWalk
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (W.complex.linkLevel_subset_level s b), mul_sum, mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- Adjointness of swap-walk operators: `⟨h, S_{a,b} f⟩_a = ⟨S_{b,a} h, f⟩_b`. -/
theorem swapWalk_adjoint (W : WeightedPureComplex α d) (a b : ℕ) (h f : Finset α → ℝ) :
    wdot (W.complex.level a) (W.weight a) h (W.swapWalk a b f) =
      wdot (W.complex.level b) (W.weight b) (W.swapWalk b a h) f := by
  rw [W.wdot_swapWalk_expand a b h f, wdot_comm, W.wdot_swapWalk_expand b a f h, sum_comm]
  refine sum_congr rfl fun t ht => sum_congr rfl fun s hs => ?_
  by_cases hmem : t ∈ W.complex.linkLevel s b
  · have hmem' : s ∈ W.complex.linkLevel t a :=
      (PureComplex.mem_linkLevel_comm hs ht).mp hmem
    simp only [hmem, hmem', ↓reduceIte, W.condWeight_symm hs hmem, mul_comm (f t) (h s)]
  · have hmem' : s ∉ W.complex.linkLevel t a := fun hh =>
      hmem ((PureComplex.mem_linkLevel_comm hs ht).mpr hh)
    simp only [hmem, hmem', ↓reduceIte]

/-- Swap walk preserves weighted mean. -/
theorem swapWalk_mean (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    (f : Finset α → ℝ) :
    wmean (W.complex.level a) (W.weight a) (W.swapWalk a b f) =
      wmean (W.complex.level b) (W.weight b) f := by
  have ha := W.swapWalk_adjoint a b (fun _ => 1) f
  rw [wdot_one_left] at ha
  rw [ha]
  unfold wdot wmean
  refine sum_congr rfl fun t ht => ?_
  rw [W.swapWalk_const (by omega) 1 ht, one_mul]

/-- `swapWalk` is an `L²` contraction: `‖S_{a,b} f‖² ≤ ‖f‖²`. -/
theorem swapWalk_normSq_le_self (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    (f : Finset α → ℝ) :
    wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
      wnormSq (W.complex.level b) (W.weight b) f := by
  have hj : ∀ s ∈ W.complex.level a, W.weight a s * W.swapWalk a b f s ^ 2 ≤
      W.weight a s * ∑ t ∈ W.complex.linkLevel s b, W.condWeight a s b t * f t ^ 2 := by
    intro s hs
    refine mul_le_mul_of_nonneg_left ?_ (W.weight_nonneg a s)
    exact sq_wmean_le_wnormSq (fun t _ => W.condWeight_nonneg a s b t)
      (W.sum_condWeight_eq_one hab hs) f
  calc wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f)
      ≤ ∑ s ∈ W.complex.level a, W.weight a s *
          ∑ t ∈ W.complex.linkLevel s b, W.condWeight a s b t * f t ^ 2 := sum_le_sum hj
    _ = wnormSq (W.complex.level b) (W.weight b) f :=
        W.sum_marginal_link hab (fun t => f t ^ 2)

private theorem normSq_le_of_adjoint_bound (W : WeightedPureComplex α d) {a b : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {g h T : Finset α → ℝ}
    (hself : wnormSq (W.complex.level b) (W.weight b) g =
      wdot (W.complex.level a) (W.weight a) h T)
    (hT : wnormSq (W.complex.level a) (W.weight a) T ≤
      c * wnormSq (W.complex.level b) (W.weight b) g) :
    wnormSq (W.complex.level b) (W.weight b) g ≤
      c * wnormSq (W.complex.level a) (W.weight a) h := by
  have hgnn : 0 ≤ wnormSq (W.complex.level b) (W.weight b) g :=
    wnormSq_nonneg (fun t _ => W.weight_nonneg b t) g
  have hhnn : 0 ≤ wnormSq (W.complex.level a) (W.weight a) h :=
    wnormSq_nonneg (fun s _ => W.weight_nonneg a s) h
  rcases hgnn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hc hhnn
  · have hcs := sq_wdot_le (S := W.complex.level a) (fun s _ => W.weight_nonneg a s) h T
    rw [← hself] at hcs
    have hmul : wnormSq (W.complex.level b) (W.weight b) g ^ 2 ≤
        wnormSq (W.complex.level a) (W.weight a) h *
          (c * wnormSq (W.complex.level b) (W.weight b) g) :=
      hcs.trans (mul_le_mul_of_nonneg_left hT hhnn)
    nlinarith

/-- Elementary `L²` adjoint norm duality for `swapWalk`: bounding `‖S_{a,b}|_{1⊥}‖² ≤ c`
implies the identical bound `‖S_{b,a}|_{1⊥}‖² ≤ c`. -/
theorem swapWalk_normSq_dual (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ f : Finset α → ℝ, wmean (W.complex.level b) (W.weight b) f = 0 →
      wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
        c * wnormSq (W.complex.level b) (W.weight b) f)
    {h : Finset α → ℝ} (hh : wmean (W.complex.level a) (W.weight a) h = 0) :
    wnormSq (W.complex.level b) (W.weight b) (W.swapWalk b a h) ≤
      c * wnormSq (W.complex.level a) (W.weight a) h := by
  set g := W.swapWalk b a h
  have hgm : wmean (W.complex.level b) (W.weight b) g = 0 := by
    rw [W.swapWalk_mean (by omega : b + a ≤ d) h, hh]
  exact W.normSq_le_of_adjoint_bound hc
    (by rw [← wdot_self, wdot_comm, ← W.swapWalk_adjoint a b h g])
    (hbound g hgm)

/-- Compatibility of `swapWalk` on a link `W.link r τ hτ` with `W.swapWalk` at `τ ∪ η`. -/
theorem link_swapWalk_eq (W : WeightedPureComplex α d) {r t u : ℕ} (hrtu : r + t + u ≤ d)
    {τ η : Finset α} (hτ : τ ∈ W.complex.level r) (hη : η ∈ W.complex.linkLevel τ t)
    (f : Finset α → ℝ) :
    (W.link r τ hτ).swapWalk t u f η = W.swapWalk (r + t) u f (τ ∪ η) := by
  have hηf : η ∈ W.complex.linkFaces τ := (mem_filter.mp hη).1
  unfold swapWalk
  rw [show (W.link r τ hτ).complex.linkLevel η u = W.complex.linkLevel (τ ∪ η) u from
    W.complex.link_linkLevel_eq hτ hηf u]
  refine sum_congr rfl fun σ _ => ?_
  rw [W.link_condWeight_eq hτ hη hrtu]

/-- The link `1`-skeleton swap walk at `∅` equals `W.swapWalk 1 1`. -/
theorem link_empty_swapWalk (W : WeightedPureComplex α d) (hd : 2 ≤ d)
    (f : Finset α → ℝ) (v : Finset α) :
    let h0 : (∅ : Finset α) ∈ W.complex.level 0 :=
      PureComplex.mem_level.mpr ⟨W.complex.empty_mem, card_empty⟩
    (W.link 0 ∅ h0).swapWalk 1 1 f v = W.swapWalk 1 1 f v := by
  intro h0
  by_cases hv : v ∈ W.complex.level 1
  · have hv' : v ∈ W.complex.linkLevel ∅ 1 := by rwa [W.complex.linkLevel_empty]
    have h := W.link_swapWalk_eq (r := 0) (t := 1) (u := 1) (by omega) h0 hv' f
    simpa only [zero_add, empty_union] using h
  · have hcond : ∀ u, (W.link 0 ∅ h0).condWeight 1 v 1 u = 0 := fun u => by
      have hv' : v ∉ (W.link 0 ∅ h0).complex.level 1 := by
        change v ∉ W.complex.linkLevel ∅ 1
        rwa [W.complex.linkLevel_empty]
      simp only [condWeight, hv', false_and, ↓reduceIte]
    have hcond2 : ∀ u, W.condWeight 1 v 1 u = 0 := fun u => by
      simp only [condWeight, hv, false_and, ↓reduceIte]
    unfold swapWalk
    simp only [hcond, hcond2, zero_mul, sum_const_zero]

/-- Two-sided `λ`-local spectral expansion: `0 ≤ λ` and for every face `τ ∈ X.level r` with
`r + 2 ≤ d`, the non-lazy `1`-skeleton walk operator `A_τ = S_{1,1}^{(X_τ)}` satisfies
`‖A_τ f‖² ≤ λ² ‖f‖²` for every mean-zero function `f : Finset α → ℝ` on `X_τ(1)`. -/
def IsTwoSidedHDX (W : WeightedPureComplex α d) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ (r : ℕ) (τ : Finset α) (hτ : τ ∈ W.complex.level r), r + 2 ≤ d →
    ∀ f : Finset α → ℝ,
      wmean (W.complex.linkLevel τ 1) (W.condWeight r τ 1) f = 0 →
      wnormSq (W.complex.linkLevel τ 1) (W.condWeight r τ 1)
          ((W.link r τ hτ).swapWalk 1 1 f) ≤
        lam ^ 2 * wnormSq (W.complex.linkLevel τ 1) (W.condWeight r τ 1) f

/-- Equivalence between the unbundled link predicate `IsTwoSidedHDX` and `W.link` weights. -/
theorem isTwoSidedHDX_iff (W : WeightedPureComplex α d) (lam : ℝ) :
    W.IsTwoSidedHDX lam ↔
      0 ≤ lam ∧ ∀ (r : ℕ) (τ : Finset α) (hτ : τ ∈ W.complex.level r), r + 2 ≤ d →
        ∀ f : Finset α → ℝ,
          wmean ((W.link r τ hτ).complex.level 1) ((W.link r τ hτ).weight 1) f = 0 →
          wnormSq ((W.link r τ hτ).complex.level 1) ((W.link r τ hτ).weight 1)
              ((W.link r τ hτ).swapWalk 1 1 f) ≤
            lam ^ 2 *
              wnormSq ((W.link r τ hτ).complex.level 1) ((W.link r τ hτ).weight 1) f := by
  refine and_congr_right fun _ => forall₄_congr fun r τ hτ hle => ?_
  have hwt : ∀ σ, (W.link r τ hτ).weight 1 σ = W.condWeight r τ 1 σ := fun σ =>
    W.link_weight_eq hτ (by omega)
  refine forall_congr' fun f => ?_
  simp only [wmean, wnormSq, hwt]
  rfl

/-- On `r = 0` (`τ = ∅`), `IsTwoSidedHDX` gives `‖S_{1,1} f‖² ≤ λ² ‖f‖²` for `f ⊥ 1`. -/
theorem swapWalk_one_one_normSq_le {W : WeightedPureComplex α d} {lam : ℝ}
    (hW : W.IsTwoSidedHDX lam) (hd : 2 ≤ d)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level 1) (W.weight 1) f = 0) :
    wnormSq (W.complex.level 1) (W.weight 1) (W.swapWalk 1 1 f) ≤
      lam ^ 2 * wnormSq (W.complex.level 1) (W.weight 1) f := by
  have h0 : (∅ : Finset α) ∈ W.complex.level 0 :=
    PureComplex.mem_level.mpr ⟨W.complex.empty_mem, card_empty⟩
  have hcond : ∀ σ, W.condWeight 0 ∅ 1 σ = W.weight 1 σ := W.condWeight_empty 1
  have hL : W.complex.linkLevel ∅ 1 = W.complex.level 1 := W.complex.linkLevel_empty 1
  have hspec := hW.2 0 ∅ h0 hd f
  have hm : wmean (W.complex.linkLevel ∅ 1) (W.condWeight 0 ∅ 1) f = 0 := by
    rw [hL]; simpa only [wmean, hcond] using hf
  have hb := hspec hm
  have heq : ∀ v ∈ W.complex.level 1,
      (W.link 0 ∅ h0).swapWalk 1 1 f v = W.swapWalk 1 1 f v := fun v _ =>
    W.link_empty_swapWalk hd f v
  rw [hL] at hb
  simp only [wnormSq, hcond] at hb
  calc wnormSq (W.complex.level 1) (W.weight 1) (W.swapWalk 1 1 f)
      = ∑ v ∈ W.complex.level 1, W.weight 1 v * ((W.link 0 ∅ h0).swapWalk 1 1 f v) ^ 2 :=
        sum_congr rfl fun v hv => by rw [heq v hv]
    _ ≤ lam ^ 2 * wnormSq (W.complex.level 1) (W.weight 1) f := hb

/-- Link heredity: every link `W.link r τ hτ` of a two-sided `λ`-HDX is a two-sided `λ`-HDX. -/
theorem IsTwoSidedHDX.link {W : WeightedPureComplex α d} {lam : ℝ}
    (hW : W.IsTwoSidedHDX lam) {r : ℕ} {τ : Finset α} (hτ : τ ∈ W.complex.level r) :
    (W.link r τ hτ).IsTwoSidedHDX lam := by
  refine ⟨hW.1, fun t η hη hle f hf => ?_⟩
  have hr : r ≤ d := (PureComplex.mem_level.mp hτ).2 ▸
    W.complex.card_le_dim (PureComplex.mem_level.mp hτ).1
  have hηm := PureComplex.mem_linkLevel.mp hη
  have hηf : η ∈ W.complex.linkFaces τ := (mem_filter.mp hη).1
  have hτυ : τ ∪ η ∈ W.complex.level (r + t) :=
    W.complex.union_mem_level_of_mem_linkLevel hτ hη
  have hrt2 : r + t + 2 ≤ d := by omega
  have hL : (W.link r τ hτ).complex.linkLevel η 1 = W.complex.linkLevel (τ ∪ η) 1 :=
    W.complex.link_linkLevel_eq hτ hηf 1
  have hwt : ∀ σ, (W.link r τ hτ).condWeight t η 1 σ = W.condWeight (r + t) (τ ∪ η) 1 σ :=
    fun σ => W.link_condWeight_eq hτ hη (by omega)
  have hf' : wmean (W.complex.linkLevel (τ ∪ η) 1) (W.condWeight (r + t) (τ ∪ η) 1) f = 0 := by
    rw [← hL]; simpa only [wmean, hwt] using hf
  have hb := hW.2 (r + t) (τ ∪ η) hτυ hrt2 f hf'
  have hwalk : ∀ v ∈ W.complex.linkLevel (τ ∪ η) 1,
      ((W.link r τ hτ).link t η hη).swapWalk 1 1 f v =
        (W.link (r + t) (τ ∪ η) hτυ).swapWalk 1 1 f v := by
    intro v hv
    have hv' : v ∈ (W.link r τ hτ).complex.linkLevel η 1 := hL ▸ hv
    have hηv : η ∪ v ∈ W.complex.linkLevel τ (t + 1) := by
      have hvm := PureComplex.mem_linkLevel.mp hv'
      have hvmf := mem_filter.mp hvm.2.2.1
      refine PureComplex.mem_linkLevel.mpr ⟨by rw [union_comm]; exact hvmf.1,
        by rw [union_comm]; exact hvmf.2.1,
        by rw [union_comm η v]; exact hvmf.2.2, ?_⟩
      rw [card_union_of_disjoint hvm.2.1.symm, hηm.2.2.2, hvm.2.2.2]
    rw [(W.link r τ hτ).link_swapWalk_eq (by omega) hη hv' f,
      W.link_swapWalk_eq (by omega) hτυ hv f,
      W.link_swapWalk_eq (r := r) (t := t + 1) (u := 1) (by omega) hτ hηv f]
    congr 1; simp only [union_assoc]
  rw [hL]
  have hwL : wnormSq (W.complex.linkLevel (τ ∪ η) 1) ((W.link r τ hτ).condWeight t η 1)
        (((W.link r τ hτ).link t η hη).swapWalk 1 1 f) =
      wnormSq (W.complex.linkLevel (τ ∪ η) 1) (W.condWeight (r + t) (τ ∪ η) 1)
        ((W.link (r + t) (τ ∪ η) hτυ).swapWalk 1 1 f) := by
    unfold wnormSq
    exact sum_congr rfl fun v hv => by rw [hwt v, hwalk v hv]
  have hwR : wnormSq (W.complex.linkLevel (τ ∪ η) 1) ((W.link r τ hτ).condWeight t η 1) f =
      wnormSq (W.complex.linkLevel (τ ∪ η) 1) (W.condWeight (r + t) (τ ∪ η) 1) f :=
    sum_congr rfl fun v _ => by rw [hwt v]
  rw [hwL, hwR]
  exact hb

/-- Pointwise orthogonal step estimate inside a single link `X_{s'}`. -/
private theorem swapWalk_step_pointwise (W : WeightedPureComplex α d) {a b : ℕ}
    (hab : a + 1 + b ≤ d) {β : ℝ} {s' : Finset α} (hs' : s' ∈ W.complex.level a)
    (hlink : ∀ h : Finset α → ℝ,
      wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) h = 0 →
      wnormSq (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
          ((W.link a s' hs').swapWalk 1 b h) ≤
        β * wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) h)
    (g : Finset α → ℝ) :
    ∑ x ∈ W.complex.linkLevel s' 1,
        W.condWeight a s' 1 x * W.swapWalk (a + 1) b g (s' ∪ x) ^ 2 ≤
      (1 - β) * W.swapWalk a b g s' ^ 2 +
        β * ∑ t ∈ W.complex.linkLevel s' b, W.condWeight a s' b t * g t ^ 2 := by
  set c := W.swapWalk a b g s'
  set gperp : Finset α → ℝ := fun t => g t - c
  have hm1 : ∑ x ∈ W.complex.linkLevel s' 1, W.condWeight a s' 1 x = 1 :=
    W.sum_condWeight_eq_one (by omega) hs'
  have hmb : ∑ t ∈ W.complex.linkLevel s' b, W.condWeight a s' b t = 1 :=
    W.sum_condWeight_eq_one (by omega) hs'
  have hcm : wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) g = c := rfl
  have hgp_mean : wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) gperp = 0 := by
    simpa only [gperp, hcm] using wmean_sub_wmean hmb g
  have hsgp_mean : wmean (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
      ((W.link a s' hs').swapWalk 1 b gperp) = 0 := by
    have hm := (W.link a s' hs').swapWalk_mean (a := 1) (b := b) (by omega) gperp
    simp only [wmean, W.link_weight_eq hs' (by omega : a + 1 ≤ d),
      W.link_weight_eq hs' (by omega : a + b ≤ d)] at hm
    exact hm.trans hgp_mean
  have hdecomp : ∀ x ∈ W.complex.linkLevel s' 1,
      W.swapWalk (a + 1) b g (s' ∪ x) = c + (W.link a s' hs').swapWalk 1 b gperp x := fun x hx => by
    rw [← W.link_swapWalk_eq (by omega) hs' hx g]
    have hlin := (W.link a s' hs').swapWalk_sub 1 b g (fun _ => c) x
    have hcst := (W.link a s' hs').swapWalk_const (a := 1) (b := b) (by omega) c hx
    linarith [hlin, hcst]
  have hlhs : ∑ x ∈ W.complex.linkLevel s' 1,
        W.condWeight a s' 1 x * W.swapWalk (a + 1) b g (s' ∪ x) ^ 2 =
      c ^ 2 + wnormSq (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
        ((W.link a s' hs').swapWalk 1 b gperp) := by
    rw [← wnormSq_add_const hm1 hsgp_mean c]
    exact sum_congr rfl fun x hx => by rw [hdecomp x hx]
  have hsub : wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) gperp =
      wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) g - c ^ 2 := by
    simpa only [hcm] using wnormSq_sub_wmean hmb g
  have hbd := hlink gperp hgp_mean
  rw [hsub] at hbd
  rw [hlhs]
  change _ ≤ (1 - β) * c ^ 2 + β * wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) g
  linarith

/-- Generic one-step orthogonal shrinkage recurrence along `s' ∈ X(a)` with link bound `β ∈ [0, 1]`:
if `‖S_{1,b}^{(X_{s'})}|_{1⊥}‖² ≤ β`, then `‖S_{a+1, b} g‖² ≤ (1 - β) ‖S_{a, b} g‖² + β ‖g‖²`. -/
private theorem swapWalk_step_recurrence (W : WeightedPureComplex α d) {a b : ℕ}
    (hab : a + 1 + b ≤ d) {β : ℝ} (hβ1 : β ≤ 1)
    (hlink : ∀ s' ∈ W.complex.level a, ∀ hs' : s' ∈ W.complex.level a,
      ∀ h : Finset α → ℝ,
        wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) h = 0 →
        wnormSq (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
            ((W.link a s' hs').swapWalk 1 b h) ≤
          β * wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) h)
    (g : Finset α → ℝ) :
    wnormSq (W.complex.level (a + 1)) (W.weight (a + 1)) (W.swapWalk (a + 1) b g) ≤
      (1 - β) * wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b g) +
        β * wnormSq (W.complex.level b) (W.weight b) g := by
  have hsum := sum_le_sum fun s' (hs' : s' ∈ W.complex.level a) =>
    mul_le_mul_of_nonneg_left
      (W.swapWalk_step_pointwise hab hs' (hlink s' hs' hs') g) (W.weight_nonneg a s')
  have hL : ∑ s' ∈ W.complex.level a, W.weight a s' *
      ∑ x ∈ W.complex.linkLevel s' 1,
        W.condWeight a s' 1 x * W.swapWalk (a + 1) b g (s' ∪ x) ^ 2 =
      wnormSq (W.complex.level (a + 1)) (W.weight (a + 1)) (W.swapWalk (a + 1) b g) :=
    W.sum_chain_rule_union (fun s => W.swapWalk (a + 1) b g s ^ 2)
  have hR : ∑ s' ∈ W.complex.level a, W.weight a s' *
        ((1 - β) * W.swapWalk a b g s' ^ 2 +
          β * ∑ t ∈ W.complex.linkLevel s' b, W.condWeight a s' b t * g t ^ 2) =
      (1 - β) * wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b g) +
        β * wnormSq (W.complex.level b) (W.weight b) g := by
    simp only [mul_add, sum_add_distrib]
    congr 1
    · rw [show wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b g) =
          ∑ s' ∈ W.complex.level a, W.weight a s' * W.swapWalk a b g s' ^ 2 from rfl, mul_sum]
      exact sum_congr rfl fun s' _ => by ring
    · have hm := W.sum_marginal_link (r := a) (t := b) (by omega) (fun t => g t ^ 2)
      rw [show wnormSq (W.complex.level b) (W.weight b) g =
          ∑ t ∈ W.complex.level b, W.weight b t * g t ^ 2 from rfl, ← hm, mul_sum]
      exact sum_congr rfl fun s' _ => by ring
  have _ := hβ1
  calc wnormSq (W.complex.level (a + 1)) (W.weight (a + 1)) (W.swapWalk (a + 1) b g)
      = ∑ s' ∈ W.complex.level a, W.weight a s' * ∑ x ∈ W.complex.linkLevel s' 1,
          W.condWeight a s' 1 x * W.swapWalk (a + 1) b g (s' ∪ x) ^ 2 := hL.symm
    _ ≤ _ := hsum
    _ = _ := hR

/-- Sharp bound `‖S_{a, 1} g‖² ≤ (1 - (1 - λ²)^a) * ‖g‖²` for `g ⊥ 1`. -/
theorem swapWalk_normSq_one_right_sharp :
    ∀ (a : ℕ), 1 ≤ a → ∀ {α : Type*} [DecidableEq α] {d : ℕ} (W : WeightedPureComplex α d)
      {lam : ℝ}, W.IsTwoSidedHDX lam → lam ≤ 1 → a + 1 ≤ d →
      ∀ g : Finset α → ℝ, wmean (W.complex.level 1) (W.weight 1) g = 0 →
        wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a 1 g) ≤
          (1 - (1 - lam ^ 2) ^ a) * wnormSq (W.complex.level 1) (W.weight 1) g := by
  intro a ha
  induction a with
  | zero => omega
  | succ k ih =>
    intro α _ d W lam hW hlam hkd g hg
    by_cases hk : k = 0
    · subst hk
      simpa only [Nat.zero_add, pow_one, sub_sub_cancel] using
        W.swapWalk_one_one_normSq_le hW hkd hg
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [hW.1]
      have hrec := W.swapWalk_step_recurrence (a := k) (b := 1) hkd hlam2
        (fun s' _ hs' h hh => hW.2 k s' hs' (by omega) h hh) g
      have hih := ih hk1 W hW hlam (by omega) g hg
      have h1 : 0 ≤ 1 - lam ^ 2 := sub_nonneg.mpr hlam2
      calc wnormSq (W.complex.level (k + 1)) (W.weight (k + 1)) (W.swapWalk (k + 1) 1 g)
          ≤ (1 - lam ^ 2) * wnormSq (W.complex.level k) (W.weight k) (W.swapWalk k 1 g) +
              lam ^ 2 * wnormSq (W.complex.level 1) (W.weight 1) g := hrec
        _ ≤ (1 - lam ^ 2) * ((1 - (1 - lam ^ 2) ^ k) *
              wnormSq (W.complex.level 1) (W.weight 1) g) +
              lam ^ 2 * wnormSq (W.complex.level 1) (W.weight 1) g := by
            linarith [mul_le_mul_of_nonneg_left hih h1]
        _ = (1 - (1 - lam ^ 2) ^ (k + 1)) *
              wnormSq (W.complex.level 1) (W.weight 1) g := by
            rw [pow_succ']; ring

/-- Helper: sharp bound `‖S_{1, b} f‖² ≤ (1 - (1 - λ²)^b) * ‖f‖²` by adjoint duality. -/
private theorem swapWalk_normSq_one_left_sharp (W : WeightedPureComplex α d) {b : ℕ}
    (hb : 1 ≤ b) (hbd : 1 + b ≤ d) {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ 1)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level b) (W.weight b) f = 0) :
    wnormSq (W.complex.level 1) (W.weight 1) (W.swapWalk 1 b f) ≤
      (1 - (1 - lam ^ 2) ^ b) * wnormSq (W.complex.level b) (W.weight b) f := by
  have h1 : 0 ≤ 1 - lam ^ 2 := by nlinarith [hW.1]
  have hle : (1 - lam ^ 2) ^ b ≤ 1 := pow_le_one₀ h1 (by nlinarith [hW.1])
  have hc : 0 ≤ 1 - (1 - lam ^ 2) ^ b := sub_nonneg.mpr hle
  exact W.swapWalk_normSq_dual (a := b) (b := 1) (by omega) hc
    (fun g hg => swapWalk_normSq_one_right_sharp b hb W hW hlam (by omega) g hg) hf

/-- **Sharp double-inductive swap-walk spectral bound:**
for any two-sided `λ`-HDX with `λ ∈ [0, 1]` and integers `a, b ≥ 1` with `a + b ≤ d`,
every mean-zero `f` on `X(b)` satisfies `‖S_{a,b} f‖² ≤ (1 - (1 - λ²)^(a * b)) * ‖f‖²`. -/
theorem swapWalk_normSq_le_sharp (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ 1)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level b) (W.weight b) f = 0) :
    wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
      (1 - (1 - lam ^ 2) ^ (a * b)) * wnormSq (W.complex.level b) (W.weight b) f := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa only [Nat.zero_add, one_mul] using
        W.swapWalk_normSq_one_left_sharp hb (by omega) hW hlam hf
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      set β := 1 - (1 - lam ^ 2) ^ b
      have hlam1 : 0 ≤ 1 - lam ^ 2 := by nlinarith [hW.1]
      have hpow_nn : 0 ≤ (1 - lam ^ 2) ^ b := pow_nonneg hlam1 b
      have hβ1 : β ≤ 1 := by linarith
      have hrec := W.swapWalk_step_recurrence (a := k) (b := b) hab hβ1
        (fun s' _ hs' h hh => by
          have hwt1 : ∀ σ, (W.link k s' hs').weight 1 σ = W.condWeight k s' 1 σ :=
            fun σ => W.link_weight_eq hs' (by omega)
          have hwtb : ∀ σ, (W.link k s' hs').weight b σ = W.condWeight k s' b σ :=
            fun σ => W.link_weight_eq hs' (by omega)
          have hmean : wmean ((W.link k s' hs').complex.level b)
              ((W.link k s' hs').weight b) h = 0 := by
            change wmean (W.complex.linkLevel s' b) ((W.link k s' hs').weight b) h = 0
            simpa only [wmean, hwtb] using hh
          have hres := swapWalk_normSq_one_left_sharp (W.link k s' hs') hb (by omega)
            (hW.link hs') hlam hmean
          have heqL : wnormSq ((W.link k s' hs').complex.level 1) ((W.link k s' hs').weight 1)
              ((W.link k s' hs').swapWalk 1 b h) =
              wnormSq (W.complex.linkLevel s' 1) (W.condWeight k s' 1)
                ((W.link k s' hs').swapWalk 1 b h) :=
            sum_congr rfl fun σ _ => by rw [hwt1 σ]
          have heqR : wnormSq ((W.link k s' hs').complex.level b) ((W.link k s' hs').weight b) h =
              wnormSq (W.complex.linkLevel s' b) (W.condWeight k s' b) h :=
            sum_congr rfl fun σ _ => by rw [hwtb σ]
          simpa only [heqL, heqR, β] using hres) f
      have hih := ih hk1 (by omega)
      calc wnormSq (W.complex.level (k + 1)) (W.weight (k + 1)) (W.swapWalk (k + 1) b f)
          ≤ (1 - β) * wnormSq (W.complex.level k) (W.weight k) (W.swapWalk k b f) +
              β * wnormSq (W.complex.level b) (W.weight b) f := hrec
        _ ≤ (1 - β) * ((1 - (1 - lam ^ 2) ^ (k * b)) *
              wnormSq (W.complex.level b) (W.weight b) f) +
              β * wnormSq (W.complex.level b) (W.weight b) f := by
            have h1β : 0 ≤ 1 - β := by simp only [β, sub_sub_cancel]; exact hpow_nn
            linarith [mul_le_mul_of_nonneg_left hih h1β]
        _ = (1 - (1 - lam ^ 2) ^ ((k + 1) * b)) *
              wnormSq (W.complex.level b) (W.weight b) f := by
            have hmul : (1 - β) * (1 - lam ^ 2) ^ (k * b) =
                (1 - lam ^ 2) ^ ((k + 1) * b) := by
              have : 1 - β = (1 - lam ^ 2) ^ b := by ring
              rw [this, ← pow_add, add_mul, one_mul, add_comm b (k * b)]
            have hrel : (1 - β) * (1 - (1 - lam ^ 2) ^ (k * b)) + β =
                1 - (1 - β) * (1 - lam ^ 2) ^ (k * b) := by ring
            calc (1 - β) * ((1 - (1 - lam ^ 2) ^ (k * b)) *
                    wnormSq (W.complex.level b) (W.weight b) f) +
                  β * wnormSq (W.complex.level b) (W.weight b) f
                = ((1 - β) * (1 - (1 - lam ^ 2) ^ (k * b)) + β) *
                    wnormSq (W.complex.level b) (W.weight b) f := by ring
              _ = (1 - (1 - lam ^ 2) ^ ((k + 1) * b)) *
                    wnormSq (W.complex.level b) (W.weight b) f := by rw [hrel, hmul]

/-- Bernoulli inequality helper: `1 - (1 - x)^n ≤ n * x` for `x ∈ [0, 1]`. -/
theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have h2 : (1 - x) ^ k ≤ 1 := pow_le_one₀ h1 (by linarith)
    calc 1 - (1 - x) ^ (k + 1)
        = (1 - (1 - x) ^ k) + x * (1 - x) ^ k := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) * x + x * 1 := by linarith [mul_le_mul_of_nonneg_left h2 hx0]
      _ = ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring

/-- **Linear-in-`λ` swap-walk spectral bound for all `λ ≥ 0`:**
`‖S_{a,b} f‖² ≤ a * b * λ² * ‖f‖²` for every mean-zero `f` on `X(b)`. -/
theorem swapWalk_normSq_le (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level b) (W.weight b) f = 0) :
    wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
      (a * b : ℝ) * lam ^ 2 * wnormSq (W.complex.level b) (W.weight b) f := by
  have hfn := wnormSq_nonneg (S := W.complex.level b) (fun t _ => W.weight_nonneg b t) f
  by_cases hlam : lam ≤ 1
  · have hsharp := W.swapWalk_normSq_le_sharp ha hb hab hW hlam hf
    have hbern := one_sub_pow_le_mul (sq_nonneg lam) (by nlinarith [hW.1]) (a * b)
    have hcast : ((a * b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by push_cast; rfl
    rw [hcast] at hbern
    exact hsharp.trans (mul_le_mul_of_nonneg_right hbern hfn)
  · have hl : 1 ≤ lam ^ 2 := by nlinarith
    have hab1 : (1 : ℝ) ≤ (a * b : ℝ) := by
      have ha' : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
      have hb' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
      nlinarith
    have h1 : (1 : ℝ) ≤ (a * b : ℝ) * lam ^ 2 := by nlinarith
    exact (W.swapWalk_normSq_le_self hab f).trans
      (le_mul_of_one_le_left hfn h1)

/-- Bilinear `swapWalk` bound: for `g ⊥ 1` on `X(a)` and any `f` on `X(b)`,
`|⟨g, S_{a,b} f⟩| ≤ √(a * b) * λ * √‖g‖² * √‖f‖²`. -/
theorem swapWalk_abs_wdot_le (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {g f : Finset α → ℝ} (hg : wmean (W.complex.level a) (W.weight a) g = 0) :
    |wdot (W.complex.level a) (W.weight a) g (W.swapWalk a b f)| ≤
      Real.sqrt (a * b) * lam *
        Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) *
        Real.sqrt (wnormSq (W.complex.level b) (W.weight b) f) := by
  rw [W.swapWalk_adjoint a b g f]
  have hcs := abs_wdot_le_sqrt (S := W.complex.level b) (fun t _ => W.weight_nonneg b t)
    (W.swapWalk b a g) f
  have hbnd := W.swapWalk_normSq_le hb ha (by omega) hW hg
  have hgnn : 0 ≤ wnormSq (W.complex.level a) (W.weight a) g :=
    wnormSq_nonneg (fun s _ => W.weight_nonneg a s) g
  have hfnn : 0 ≤ Real.sqrt (wnormSq (W.complex.level b) (W.weight b) f) := Real.sqrt_nonneg _
  have hrt : Real.sqrt (wnormSq (W.complex.level b) (W.weight b) (W.swapWalk b a g)) ≤
      Real.sqrt (a * b) * lam * Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) := by
    have heq : (b * a : ℝ) * lam ^ 2 * wnormSq (W.complex.level a) (W.weight a) g =
        ((a * b : ℝ) * lam ^ 2) * wnormSq (W.complex.level a) (W.weight a) g := by ring
    calc Real.sqrt (wnormSq (W.complex.level b) (W.weight b) (W.swapWalk b a g))
        ≤ Real.sqrt ((a * b : ℝ) * lam ^ 2 * wnormSq (W.complex.level a) (W.weight a) g) := by
          exact Real.sqrt_le_sqrt (heq ▸ hbnd)
      _ = Real.sqrt ((a * b : ℝ) * lam ^ 2) *
            Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (a * b) * lam *
            Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hW.1]
  exact hcs.trans (mul_le_mul_of_nonneg_right hrt hfnn)

/-- Two-level Expander Mixing Lemma for swap walks on two-sided HDXs. -/
theorem swapWalk_expander_mixing (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {A B : Finset (Finset α)} (hA : A ⊆ W.complex.level a) (hB : B ⊆ W.complex.level b) :
    |wdot (W.complex.level a) (W.weight a) (fun s => if s ∈ A then 1 else 0)
        (W.swapWalk a b (fun t => if t ∈ B then 1 else 0)) -
      (∑ s ∈ A, W.weight a s) * (∑ t ∈ B, W.weight b t)| ≤
      Real.sqrt (a * b) * lam *
        Real.sqrt ((∑ s ∈ A, W.weight a s) * (1 - ∑ s ∈ A, W.weight a s)) *
        Real.sqrt ((∑ t ∈ B, W.weight b t) * (1 - ∑ t ∈ B, W.weight b t)) := by
  exact expander_mixing_abstract (W.sum_weight_eq_one (by omega))
    (W.sum_weight_eq_one (by omega)) (W.swapWalk a b)
    (fun f g s _ => W.swapWalk_sub a b f g s)
    (fun c s hs => W.swapWalk_const hab c hs)
    (fun f => W.swapWalk_mean hab f)
    (fun g f hg _ => by
      simpa only [mul_assoc] using W.swapWalk_abs_wdot_le ha hb hab hW hg (f := f))
    hA hB

/-- Convenient one-sided edge-density corollary of the expander mixing lemma for `S_{1, 1}`:
for any `S ⊆ X.level 1` with measure `p = μ_1(S)`,
`Pr_{e ∼ μ_2}[all vertices of e lie in S] ≤ p² + λ * p * (1 - p) ≤ p² + λ * p`. -/
theorem weight_edges_within_le (W : WeightedPureComplex α d) (hd : 2 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) {S : Finset α}
    (hS : ∀ v ∈ S, ({v} : Finset α) ∈ W.complex.level 1) :
    ∑ e ∈ (W.complex.level 2).filter (fun e => e ⊆ S), W.weight 2 e ≤
      (∑ v ∈ S, W.weight 1 {v}) ^ 2 +
        lam * (∑ v ∈ S, W.weight 1 {v}) * (1 - ∑ v ∈ S, W.weight 1 {v}) := by
  set A : Finset (Finset α) := S.image (fun v => ({v} : Finset α))
  have hA : A ⊆ W.complex.level 1 := by
    intro s hs
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    exact hS v hv
  have hp : ∑ s ∈ A, W.weight 1 s = ∑ v ∈ S, W.weight 1 {v} :=
    sum_image fun _ _ _ _ heq => singleton_injective heq
  have hdot : wdot (W.complex.level 1) (W.weight 1) (fun s => if s ∈ A then 1 else 0)
        (W.swapWalk 1 1 (fun t => if t ∈ A then 1 else 0)) =
      ∑ e ∈ (W.complex.level 2).filter (fun e => e ⊆ S), W.weight 2 e := by
    have hch := W.sum_chain_rule (r := 1) (t := 1)
      (fun e => if e ⊆ S then (1 : ℝ) else 0)
    have hL : ∀ τ ∈ W.complex.level 1,
        W.weight 1 τ * ((if τ ∈ A then (1 : ℝ) else 0) *
          ∑ σ ∈ W.complex.linkLevel τ 1, W.condWeight 1 τ 1 σ * (if σ ∈ A then 1 else 0)) =
          W.weight 1 τ * ∑ σ ∈ W.complex.linkLevel τ 1,
            W.condWeight 1 τ 1 σ * (if σ ∪ τ ⊆ S then (1 : ℝ) else 0) := by
      intro τ hτ
      have hτmem : τ ∈ A ↔ τ ⊆ S := by
        obtain ⟨v, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hτ).2
        simp only [A, mem_image, singleton_subset_iff]
        exact ⟨fun ⟨w, hw, heq⟩ => singleton_injective heq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
      rw [mul_sum]
      congr 1
      refine sum_congr rfl fun σ hσ => ?_
      have hσL := W.complex.linkLevel_subset_level τ 1 hσ
      have hσmem : σ ∈ A ↔ σ ⊆ S := by
        obtain ⟨w, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hσL).2
        simp only [A, mem_image, singleton_subset_iff]
        exact ⟨fun ⟨u, hu, heq⟩ => singleton_injective heq ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩
      by_cases h1 : τ ⊆ S <;> by_cases h2 : σ ⊆ S
      · have h12 : σ ∪ τ ⊆ S := union_subset h2 h1
        simp only [hτmem.mpr h1, hσmem.mpr h2, h12, ↓reduceIte, mul_one, one_mul]
      · have h12 : ¬ (σ ∪ τ ⊆ S) := fun h => h2 (subset_union_left.trans h)
        simp only [hτmem.mpr h1, hσmem.not.mpr h2, h12, ↓reduceIte, mul_zero]
      · have h12 : ¬ (σ ∪ τ ⊆ S) := fun h => h1 (subset_union_right.trans h)
        simp only [hτmem.not.mpr h1, h12, ↓reduceIte, mul_zero, zero_mul]
      · have h12 : ¬ (σ ∪ τ ⊆ S) := fun h => h1 (subset_union_right.trans h)
        simp only [hτmem.not.mpr h1, h12, ↓reduceIte, mul_zero, zero_mul]
    rw [show wdot (W.complex.level 1) (W.weight 1) (fun s => if s ∈ A then 1 else 0)
        (W.swapWalk 1 1 (fun t => if t ∈ A then 1 else 0)) =
      ∑ τ ∈ W.complex.level 1, W.weight 1 τ *
        ∑ σ ∈ W.complex.linkLevel τ 1,
          W.condWeight 1 τ 1 σ * (if σ ∪ τ ⊆ S then 1 else 0) from sum_congr rfl hL]
    rw [hch]
    rw [sum_filter]
    refine sum_congr rfl fun e _ => by split_ifs <;> simp
  have hem := W.swapWalk_expander_mixing (a := 1) (b := 1) le_rfl le_rfl hd hW hA hA
  rw [hdot, hp] at hem
  set p := ∑ v ∈ S, W.weight 1 {v}
  have hp0 : 0 ≤ p := sum_nonneg fun v _ => W.weight_nonneg 1 {v}
  have hp1 : p ≤ 1 := by
    rw [← hp, ← W.sum_weight_eq_one (r := 1) (by omega)]
    exact sum_le_sum_of_subset_of_nonneg hA fun s _ _ => W.weight_nonneg 1 s
  have hsq : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
    Real.mul_self_sqrt (mul_nonneg hp0 (sub_nonneg.mpr hp1))
  have hup := (abs_le.mp hem).2
  rw [show ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = 1 by norm_num, Real.sqrt_one, one_mul] at hup
  linarith [hup, show lam * Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) =
    lam * p * (1 - p) by rw [mul_assoc, hsq]; ring]

section UpDownOperators

/-- The inclusion averaging (up) operator `U_{a → m}` sending `g` on `X(a)` to
`(U_{a→m} g)(s) = C(m, a)⁻¹ ∑_{u ∈ s.powersetCard a} g(u)` on `X(m)`. -/
noncomputable def upOp (W : WeightedPureComplex α d) (a m : ℕ)
    (g : Finset α → ℝ) (s : Finset α) : ℝ :=
  if _ : s ∈ W.complex.level m then
    (m.choose a : ℝ)⁻¹ * ∑ u ∈ s.powersetCard a, g u
  else 0

/-- The conditional expectation (down) operator `D_{m → a}` sending `f` on `X(m)` to
`(D_{m→a} f)(u) = (C(m, a) * μ_a(u))⁻¹ ∑_{s ∈ X(m), u ⊆ s} μ_m(s) * f(s)` on `X(a)`. -/
noncomputable def downOp (W : WeightedPureComplex α d) (m a : ℕ)
    (f : Finset α → ℝ) (u : Finset α) : ℝ :=
  if _ : u ∈ W.complex.level a then
    ((m.choose a : ℝ) * W.weight a u)⁻¹ *
      ∑ s ∈ (W.complex.level m).filter (fun s => u ⊆ s), W.weight m s * f s
  else 0

/-- Action of `upOp` on constant functions (`s ∈ X(m)`). -/
theorem upOp_const (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m)
    (c : ℝ) {s : Finset α} (hs : s ∈ W.complex.level m) :
    W.upOp a m (fun _ => c) s = c := by
  simp only [upOp, hs, ↓reduceDIte, sum_const, card_powersetCard,
    (PureComplex.mem_level.mp hs).2, nsmul_eq_mul]
  have hnz : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ham).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

/-- Action of `downOp` on constant functions (`u ∈ X(a)`). -/
theorem downOp_const (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m) (hmd : m ≤ d)
    (c : ℝ) {u : Finset α} (hu : u ∈ W.complex.level a) :
    W.downOp m a (fun _ => c) u = c := by
  simp only [downOp, hu, ↓reduceDIte]
  rw [← sum_mul, W.sum_weight_superset ham hmd hu]
  have hnz : (m.choose a : ℝ) * W.weight a u ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos ham).ne') (W.weight_pos hu).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

/-- Linearity of `downOp` under subtraction. -/
theorem downOp_sub (W : WeightedPureComplex α d) (m a : ℕ) (f g : Finset α → ℝ)
    (u : Finset α) :
    W.downOp m a (fun s => f s - g s) u = W.downOp m a f u - W.downOp m a g u := by
  by_cases hu : u ∈ W.complex.level a
  · simp only [downOp, hu, ↓reduceDIte, mul_sub, sum_sub_distrib]
  · simp only [downOp, hu, ↓reduceDIte, sub_self]

/-- Mutual adjointness of `upOp` and `downOp`: `⟨U_{a→m} g, f⟩_m = ⟨g, D_{m→a} f⟩_a`. -/
theorem upOp_adjoint_downOp (W : WeightedPureComplex α d) {a m : ℕ}
    (g f : Finset α → ℝ) :
    wdot (W.complex.level m) (W.weight m) (W.upOp a m g) f =
      wdot (W.complex.level a) (W.weight a) g (W.downOp m a f) := by
  have hL : wdot (W.complex.level m) (W.weight m) (W.upOp a m g) f =
      (m.choose a : ℝ)⁻¹ * ∑ s ∈ W.complex.level m, ∑ u ∈ W.complex.level a,
        if u ⊆ s then W.weight m s * (g u * f s) else 0 := by
    unfold wdot
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    simp only [upOp, hs, ↓reduceDIte, ← sum_filter,
      W.complex.level_filter_subset_eq_powersetCard hs, mul_sum, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  have hR : wdot (W.complex.level a) (W.weight a) g (W.downOp m a f) =
      (m.choose a : ℝ)⁻¹ * ∑ u ∈ W.complex.level a, ∑ s ∈ W.complex.level m,
        if u ⊆ s then W.weight m s * (g u * f s) else 0 := by
    unfold wdot
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hnz : W.weight a u ≠ 0 := (W.weight_pos hu).ne'
    simp only [downOp, hu, ↓reduceDIte, sum_filter, mul_sum, mul_inv]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> [field_simp; simp]
  rw [hL, hR, sum_comm]

/-- `upOp` preserves weighted mean (`a ≤ m ≤ d`). -/
theorem upOp_mean (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m) (hmd : m ≤ d)
    (g : Finset α → ℝ) :
    wmean (W.complex.level m) (W.weight m) (W.upOp a m g) =
      wmean (W.complex.level a) (W.weight a) g := by
  have ha := W.upOp_adjoint_downOp (a := a) (m := m) g (fun _ => 1)
  rw [wdot_comm, wdot_one_left] at ha
  rw [ha]
  exact sum_congr rfl fun u hu => by rw [W.downOp_const ham hmd 1 hu, mul_one]

/-- `downOp` preserves weighted mean (`a ≤ m`). -/
theorem downOp_mean (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m)
    (f : Finset α → ℝ) :
    wmean (W.complex.level a) (W.weight a) (W.downOp m a f) =
      wmean (W.complex.level m) (W.weight m) f := by
  have ha := W.upOp_adjoint_downOp (a := a) (m := m) (fun _ => 1) f
  rw [wdot_one_left] at ha
  rw [← ha]
  exact sum_congr rfl fun s hs => by rw [W.upOp_const ham 1 hs, one_mul]

/-- Number of `a`-subsets `v` of an `m`-set `s` meeting a fixed `a`-subset `u` is at most
`a * C(m - 1, a - 1)`. -/
private theorem card_overlapping_subsets_le {s u : Finset α} {a : ℕ}
    (ha : 1 ≤ a) (hus : u ⊆ s) (huc : u.card = a) :
    ((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card ≤
      a * (s.card - 1).choose (a - 1) := by
  have h1 : ∀ v ∈ s.powersetCard a,
      (if ¬ Disjoint u v then (1 : ℕ) else 0) ≤
        ∑ x ∈ u, if x ∈ v then 1 else 0 := by
    intro v _
    by_cases hd : Disjoint u v
    · simp only [hd, not_true_eq_false, ↓reduceIte, Nat.zero_le]
    · simp only [hd, not_false_eq_true, ↓reduceIte]
      obtain ⟨x, hxu, hxv⟩ := not_disjoint_iff.mp hd
      have hs := Finset.single_le_sum (f := fun y => if y ∈ v then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hxu
      simpa only [hxv, ↓reduceIte] using hs
  calc ((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card
      = ∑ v ∈ s.powersetCard a, if ¬ Disjoint u v then 1 else 0 := by
        rw [Finset.card_filter]
    _ ≤ ∑ v ∈ s.powersetCard a, ∑ x ∈ u, if x ∈ v then 1 else 0 := sum_le_sum h1
    _ = ∑ x ∈ u, ((s.powersetCard a).filter (fun v => x ∈ v)).card := by
        rw [sum_comm]; exact sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    _ = ∑ _x ∈ u, (s.card - 1).choose (a - 1) := by
        refine sum_congr rfl fun x hx => ?_
        have hxs : ({x} : Finset α) ⊆ s := singleton_subset_iff.mpr (hus hx)
        have hf : (s.powersetCard a).filter (fun v => x ∈ v) =
            (s.powersetCard a).filter (fun v => ({x} : Finset α) ⊆ v) := by
          ext v; simp only [mem_filter, singleton_subset_iff]
        rw [hf, card_powersetCard_filter_subset hxs (by rw [card_singleton]; exact ha),
          card_singleton]
    _ = a * (s.card - 1).choose (a - 1) := by rw [sum_const, huc, smul_eq_mul]

/-- Disjoint-pair binomial coefficient ratio: for `2 * a ≤ m`,
`C(m, 2a) * C(2a, a) = C(m, a) * C(m - a, a)`. -/
private theorem choose_disjoint_pair_real {a m : ℕ} (h2a : 2 * a ≤ m) :
    (m.choose (2 * a) : ℝ) * ((2 * a).choose a : ℝ) =
      (m.choose a : ℝ) * ((m - a).choose a : ℝ) := by
  have h := choose_split_real (d := m) (r := a) (t := a) (by omega)
  rw [show a + a = 2 * a by omega] at h
  exact h.symm

/-- Rewrite the disjoint-pair inner sum over a single `m`-face `s` into a link-level sum. -/
private theorem upOp_disjoint_face_eq (W : WeightedPureComplex α d) {a m : ℕ} (ψ : Finset α → ℝ)
    {s : Finset α} (hs : s ∈ W.complex.level m) :
    W.weight m s * ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if Disjoint u v then ψ u * ψ v else 0) =
      ∑ u ∈ W.complex.level a, ∑ v ∈ W.complex.linkLevel u a,
        if u ∪ v ⊆ s then W.weight m s * (ψ u * ψ v) else 0 := by
  have hsX := (PureComplex.mem_level.mp hs).1
  have hpow : (W.complex.level a).filter (fun t => t ⊆ s) = s.powersetCard a := by
    ext t; simp only [mem_filter, PureComplex.mem_level, mem_powersetCard]
    exact ⟨fun ⟨⟨_, hc⟩, ht⟩ => ⟨ht, hc⟩,
      fun ⟨ht, hc⟩ => ⟨⟨W.complex.down_closed hsX ht, hc⟩, ht⟩⟩
  rw [← hpow, sum_filter, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hus : u ⊆ s
  · simp only [hus, ↓reduceIte, mul_sum]
    have hsubL : (s.powersetCard a).filter (fun v => Disjoint u v) =
        (W.complex.linkLevel u a).filter (fun v => u ∪ v ⊆ s) := by
      ext v; simp only [mem_filter, PureComplex.mem_linkLevel, mem_powersetCard, union_subset_iff]
      exact ⟨fun ⟨⟨hvs, hvc⟩, hd⟩ =>
          ⟨⟨W.complex.down_closed hsX hvs, hd.symm,
            W.complex.down_closed hsX (union_subset hvs hus), hvc⟩, hus, hvs⟩,
        fun ⟨⟨_, hd, _, hvc⟩, _, hvs⟩ => ⟨⟨hvs, hvc⟩, hd.symm⟩⟩
    rw [← sum_filter, hpow, ← mul_sum, ← sum_filter, hsubL, mul_sum]
  · simp only [hus, ↓reduceIte, mul_zero]
    exact (sum_eq_zero fun v _ => by
      have hne : ¬ (u ∪ v ⊆ s) := fun h => hus (subset_union_left.trans h)
      simp only [hne, ↓reduceIte]).symm

/-- Disjoint-pair quadratic sum equals `p₀ * ⟨ψ, S_{a,a} ψ⟩` (`p₀ = C(m-a,a) / C(m,a)`). -/
private theorem upOp_disjoint_sum_eq (W : WeightedPureComplex α d) {a m : ℕ}
    (h2a : 2 * a ≤ m) (hmd : m ≤ d) (ψ : Finset α → ℝ) :
    (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if Disjoint u v then ψ u * ψ v else 0) =
      ((m - a).choose a : ℝ) / (m.choose a : ℝ) *
        wdot (W.complex.level a) (W.weight a) ψ (W.swapWalk a a ψ) := by
  rw [sum_congr rfl (fun s hs => W.upOp_disjoint_face_eq ψ hs), sum_comm]
  have hswap : ∀ u ∈ W.complex.level a,
      ∑ s ∈ W.complex.level m, ∑ v ∈ W.complex.linkLevel u a,
          (if u ∪ v ⊆ s then W.weight m s * (ψ u * ψ v) else 0) =
        ∑ v ∈ W.complex.linkLevel u a,
          ((m.choose (2 * a) : ℝ) * W.weight (2 * a) (u ∪ v)) * (ψ u * ψ v) := by
    intro u hu; rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    have hvm := PureComplex.mem_linkLevel.mp hv
    have huv : u ∪ v ∈ W.complex.level (2 * a) := PureComplex.mem_level.mpr
      ⟨by rw [union_comm]; exact hvm.2.2.1,
        by rw [card_union_of_disjoint hvm.2.1.symm, (PureComplex.mem_level.mp hu).2, hvm.2.2.2]
           omega⟩
    rw [← sum_filter, ← sum_mul, W.sum_weight_superset h2a hmd huv]
  rw [sum_congr rfl hswap, mul_sum]; unfold wdot swapWalk; rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hwt := W.weight_mul_condWeight hu hv
  rw [show a + a = 2 * a by omega, union_comm v u] at hwt
  have hch_ma : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch_2a : ((2 * a).choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hbin := choose_disjoint_pair_real h2a
  have hmul : (m.choose a : ℝ)⁻¹ ^ 2 * ((m.choose (2 * a) : ℝ) * W.weight (2 * a) (u ∪ v)) =
      ((m - a).choose a : ℝ) / (m.choose a : ℝ) * (W.weight a u * W.condWeight a u a v) := by
    rw [hwt]; field_simp
    calc (m.choose (2 * a) : ℝ) * W.weight (2 * a) (u ∪ v) * ((2 * a).choose a : ℝ)
        = W.weight (2 * a) (u ∪ v) * ((m.choose a : ℝ) * ((m - a).choose a : ℝ)) := by
            rw [← hbin]; ring
      _ = _ := by ring
  calc _ = ((m.choose a : ℝ)⁻¹ ^ 2 * ((m.choose (2 * a) : ℝ) * W.weight (2 * a) (u ∪ v))) *
          (ψ u * ψ v) := by ring
    _ = _ := by rw [hmul]; ring

/-- Pointwise AM-GM bound on overlapping `a`-subsets inside a single `m`-face `s`. -/
private theorem upOp_overlap_face_le {a m : ℕ} (ha : 1 ≤ a) (ψ : Finset α → ℝ)
    {s : Finset α} (hs : s.card = m) :
    ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ u * ψ v else 0) ≤
      ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) * ∑ u ∈ s.powersetCard a, ψ u ^ 2 := by
  have h1 : ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ u * ψ v else 0) ≤
      ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then (ψ u ^ 2 + ψ v ^ 2) / 2 else 0) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => by
      by_cases hd : Disjoint u v
      · simp only [hd, not_true_eq_false, ↓reduceIte, le_refl]
      · simp only [hd, not_false_eq_true, ↓reduceIte]; linarith [sq_nonneg (ψ u - ψ v)]
  have ha_split : ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then (ψ u ^ 2 + ψ v ^ 2) / 2 else 0) =
      (∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        if ¬ Disjoint u v then ψ u ^ 2 / 2 else 0) +
      (∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        if ¬ Disjoint u v then ψ v ^ 2 / 2 else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by split_ifs <;> ring
  have hcomm : ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ v ^ 2 / 2 else 0) =
      ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ u ^ 2 / 2 else 0) := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
      simp only [disjoint_comm]
  have hsym : ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then (ψ u ^ 2 + ψ v ^ 2) / 2 else 0) =
      ∑ u ∈ s.powersetCard a, ψ u ^ 2 *
        ((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card := by
    rw [ha_split, hcomm, ← two_mul, mul_sum]
    exact sum_congr rfl fun u _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  refine h1.trans (hsym ▸ ?_)
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hum := mem_powersetCard.mp hu
  have hcard : (((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card : ℝ) ≤
      (a : ℝ) * ((m - 1).choose (a - 1) : ℝ) := by
    have := card_overlapping_subsets_le ha hum.1 hum.2
    rw [hs] at this; exact_mod_cast this
  rw [mul_comm (ψ u ^ 2)]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-- Overlapping-pair AM-GM upper bound for `upOp`: contributes at most `(a² / m) * ‖ψ‖²`. -/
private theorem upOp_overlap_sum_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (ψ : Finset α → ℝ) :
    (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if ¬ Disjoint u v then ψ u * ψ v else 0) ≤
      ((a : ℝ) ^ 2 / m) * wnormSq (W.complex.level a) (W.weight a) ψ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (ha.trans ham)
  have hch : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ham).ne'
  have hratio : (a : ℝ) * ((m - 1).choose (a - 1) : ℝ) / (m.choose a : ℝ) = (a : ℝ) ^ 2 / m := by
    have hnat : a * m.choose a = m * (m - 1).choose (a - 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (a - 1)
      simpa only [Nat.sub_add_cancel (ha.trans ham), Nat.sub_add_cancel ha, mul_comm] using h.symm
    have hreal : (a : ℝ) * (m.choose a : ℝ) = (m : ℝ) * ((m - 1).choose (a - 1) : ℝ) := by
      exact_mod_cast hnat
    field_simp; nlinarith [hreal]
  have hsum_step : ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ψ u ^ 2 =
      (m.choose a : ℝ) * wnormSq (W.complex.level a) (W.weight a) ψ := by
    have hmul : (m.choose a : ℝ)⁻¹ * ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ψ u ^ 2 =
        wnormSq (W.complex.level a) (W.weight a) ψ := by
      rw [mul_sum]
      exact (sum_congr rfl fun s hs => by simp only [upOp, hs, ↓reduceDIte]; ring).trans
        (W.upOp_mean ham hmd (fun u => ψ u ^ 2))
    rw [← hmul, ← mul_assoc, mul_inv_cancel₀ hch, one_mul]
  have htot := sum_le_sum fun s (hs : s ∈ W.complex.level m) =>
    mul_le_mul_of_nonneg_left
      (upOp_overlap_face_le ha ψ (PureComplex.mem_level.mp hs).2) (W.weight_nonneg m s)
  have hfact : ∑ s ∈ W.complex.level m, W.weight m s *
        (((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) * ∑ u ∈ s.powersetCard a, ψ u ^ 2) =
      ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) *
        ((m.choose a : ℝ) * wnormSq (W.complex.level a) (W.weight a) ψ) := by
    rw [← hsum_step, mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hstep := mul_le_mul_of_nonneg_left (htot.trans_eq hfact) (sq_nonneg ((m.choose a : ℝ)⁻¹))
  have heq : (m.choose a : ℝ)⁻¹ ^ 2 *
        ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ) *
          ((m.choose a : ℝ) * wnormSq (W.complex.level a) (W.weight a) ψ)) =
      ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ) / (m.choose a : ℝ)) *
        wnormSq (W.complex.level a) (W.weight a) ψ := by field_simp
  rwa [heq, hratio] at hstep

/-- Split `‖U_{a→m} ψ‖²` into disjoint-pair and overlapping-pair sums. -/
private theorem upOp_normSq_split (W : WeightedPureComplex α d) {a m : ℕ} (ψ : Finset α → ℝ) :
    wnormSq (W.complex.level m) (W.weight m) (W.upOp a m ψ) =
      (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
            (if Disjoint u v then ψ u * ψ v else 0) +
      (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
            (if ¬ Disjoint u v then ψ u * ψ v else 0) := by
  rw [← mul_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsq : (∑ u ∈ s.powersetCard a, ψ u) ^ 2 =
      ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a, ψ u * ψ v := by
    rw [sq, sum_mul_sum]
  have hcomb : (∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        if Disjoint u v then ψ u * ψ v else 0) +
      (∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        if ¬ Disjoint u v then ψ u * ψ v else 0) =
      ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a, ψ u * ψ v := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by
      by_cases hd : Disjoint u v <;> simp only [hd, ↓reduceIte, not_true_eq_false,
        not_false_eq_true, add_zero, zero_add]
  simp only [upOp, hs, ↓reduceDIte, mul_pow, hsq]
  rw [← mul_add, hcomb]; ring

/-- **Up-operator spectral norm bound:**
for `1 ≤ a ≤ m ≤ d` with `2 * a ≤ d`, every mean-zero `ψ` on `X(a)` satisfies
`‖U_{a→m} ψ‖² ≤ (a² / m + a * λ) * ‖ψ‖²`. -/
theorem upOp_normSq_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (h2a : 2 * a ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {ψ : Finset α → ℝ} (hψ : wmean (W.complex.level a) (W.weight a) ψ = 0) :
    wnormSq (W.complex.level m) (W.weight m) (W.upOp a m ψ) ≤
      ((a : ℝ) ^ 2 / m + a * lam) * wnormSq (W.complex.level a) (W.weight a) ψ := by
  have hexpand := W.upOp_normSq_split (a := a) (m := m) ψ
  have hnn := wnormSq_nonneg (S := W.complex.level a) (fun u _ => W.weight_nonneg a u) ψ
  have hov := W.upOp_overlap_sum_le ha ham hmd ψ
  have hdisj : (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if Disjoint u v then ψ u * ψ v else 0) ≤
      (a : ℝ) * lam * wnormSq (W.complex.level a) (W.weight a) ψ := by
    by_cases hm2 : 2 * a ≤ m
    · rw [W.upOp_disjoint_sum_eq hm2 hmd ψ]
      have hdot := W.swapWalk_abs_wdot_le ha ha (by omega : a + a ≤ d) hW hψ (f := ψ)
      have hdot_le : wdot (W.complex.level a) (W.weight a) ψ (W.swapWalk a a ψ) ≤
          (a : ℝ) * lam * wnormSq (W.complex.level a) (W.weight a) ψ := by
        have h1 := (abs_le.mp hdot).2
        rw [show Real.sqrt ((a : ℝ) * (a : ℝ)) = a by
          rw [← sq, Real.sqrt_sq (Nat.cast_nonneg a)]] at h1
        calc _ ≤ _ := h1
          _ = (a : ℝ) * lam * (Real.sqrt (wnormSq (W.complex.level a) (W.weight a) ψ) *
                Real.sqrt (wnormSq (W.complex.level a) (W.weight a) ψ)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnn]
      have hp0_le : ((m - a).choose a : ℝ) / (m.choose a : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.choose_pos ham))]
        exact_mod_cast Nat.choose_le_choose a (Nat.sub_le m a)
      exact (mul_le_mul_of_nonneg_left hdot_le (by positivity)).trans
        (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hW.1) hnn) hp0_le)
    · have h0 : ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
            (if Disjoint u v then ψ u * ψ v else 0) = 0 :=
        sum_eq_zero fun s hs => mul_eq_zero_of_right _ (sum_eq_zero fun u hu =>
          sum_eq_zero fun v hv => by
            have hnd : ¬ Disjoint u v := fun hd => by
              have hc := card_le_card (union_subset (mem_powersetCard.mp hu).1
                (mem_powersetCard.mp hv).1)
              rw [card_union_of_disjoint hd, (mem_powersetCard.mp hu).2,
                (mem_powersetCard.mp hv).2, (PureComplex.mem_level.mp hs).2] at hc; omega
            simp only [hnd, ↓reduceIte])
      rw [h0, mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hW.1) hnn
  linarith [hexpand, hdisj, hov]

/-- **Down-operator spectral norm bound:** by adjoint duality
`D_{m→a} = U_{a→m}*`, every mean-zero `f` on `X(m)` satisfies
`‖D_{m→a} f‖² ≤ (a² / m + a * λ) * ‖f‖²`. -/
theorem downOp_normSq_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (h2a : 2 * a ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level m) (W.weight m) f = 0) :
    wnormSq (W.complex.level a) (W.weight a) (W.downOp m a f) ≤
      ((a : ℝ) ^ 2 / m + a * lam) * wnormSq (W.complex.level m) (W.weight m) f := by
  set g := W.downOp m a f
  have hc : 0 ≤ (a : ℝ) ^ 2 / m + a * lam :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg a) hW.1)
  have hgm : wmean (W.complex.level a) (W.weight a) g = 0 := by
    rw [W.downOp_mean ham f, hf]
  exact W.normSq_le_of_adjoint_bound hc
    (by rw [← wdot_self, wdot_comm (f := f), ← W.upOp_adjoint_downOp])
    (W.upOp_normSq_le ha ham hmd h2a hW hgm)

/-- **Inclusion-sampling variance bound:**
for any subset `A ⊆ X(m)` with measure `p = μ_m(A)`,
`Var_{u ∼ μ_a}((D_{m→a} 1_A)(u)) ≤ (a² / m + a * λ) * p * (1 - p) ≤ (a² / m + a * λ) * p`. -/
theorem downOp_variance_indicator_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (h2a : 2 * a ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {A : Finset (Finset α)} (hA : A ⊆ W.complex.level m) :
    let p := ∑ s ∈ A, W.weight m s
    let fA : Finset α → ℝ := fun s => if s ∈ A then 1 else 0
    wnormSq (W.complex.level a) (W.weight a) (fun u => W.downOp m a fA u - p) ≤
      ((a : ℝ) ^ 2 / m + a * lam) * (p * (1 - p)) := by
  intro p fA
  have hsum_m := W.sum_weight_eq_one hmd
  have hmA : wmean (W.complex.level m) (W.weight m) fA = p := by
    unfold wmean
    have : ∀ s ∈ W.complex.level m, W.weight m s * fA s =
        if s ∈ A then W.weight m s else 0 := fun s _ => by
      dsimp only [fA]; split_ifs <;> simp
    rw [sum_congr rfl this, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA]
  set f0 : Finset α → ℝ := fun s => fA s - p
  have hf0_mean : wmean (W.complex.level m) (W.weight m) f0 = 0 := by
    have h := wmean_sub_wmean hsum_m fA; rwa [hmA] at h
  have heq : ∀ u ∈ W.complex.level a, W.downOp m a fA u - p = W.downOp m a f0 u := fun u hu => by
    rw [show f0 = fun s => fA s - p from rfl, W.downOp_sub m a fA (fun _ => p) u,
      W.downOp_const ham hmd p hu]
  have hL : wnormSq (W.complex.level a) (W.weight a) (fun u => W.downOp m a fA u - p) =
      wnormSq (W.complex.level a) (W.weight a) (W.downOp m a f0) :=
    sum_congr rfl fun u hu => by dsimp only; rw [heq u hu]
  rw [hL]
  have hb := W.downOp_normSq_le ha ham hmd h2a hW hf0_mean
  rwa [wnormSq_indicator_sub_mean hA hsum_m] at hb

end UpDownOperators

end WeightedPureComplex

end Cslib.HighDimExpander
