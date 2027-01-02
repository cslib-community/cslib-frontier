/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.LargeSpectrum
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.SubmoduleFinrank
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Freiman Modeling, Order-8 Subspace Pullback, and QPFR Coset Extraction over `𝔽₂^ι`

This module provides the finite-field modeling and subspace-extraction toolkit bridging dense
`𝔽₂^m` Bogolyubov-Ruzsa results to small-doubling sets and quasi-polynomial Freiman-Ruzsa (QPFR)
corollaries over `ι → ZMod 2`:

1. **Characteristic-2 sumset identities** (`add_self_zmod2`, `neg_eq_self_zmod2`,
   `finset_sub_eq_add_zmod2`, `zero_mem_two_mul_nsmul`, `two_mul_nsmul_subset_of_le`,
   `vadd_add_vadd_zmod2`, `one_le_doubling_const`): basic `ZMod 2` finset arithmetic and
   doubling-constant lower bounds.
2. **Ruzsa / Green-Ruzsa minimal linear Freiman `t`-modeling** (`LinearFreimanModel`,
   `exists_minimal_linear_freiman_model`): extending the projection argument of Green and Ruzsa
   (`arXiv:math/0505198v2`, Proposition 6.1, PDF p. 12, which explicitly treats order `2`) to
   arbitrary order `t : ℕ` (Lovett 2015, Claim 3.2, pp. 6-7), produces for every nonempty
   `A ⊆ ι → ZMod 2` a minimal dimension `m ≤ |ι|` and a `ZMod 2`-linear map
   `φ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)` injective on `t • A` with
   `((2 * t) • A).image φ = Finset.univ`, together with Plünnecke-Ruzsa modeling density
   `K ^ (-2 * t) * 2 ^ m ≤ |φ(A)|`.
3. **Order-8 local-to-global subspace pullback** (`subspace_pullback_of_linear_freiman_8_model`):
   as a Lean refinement tightening Lovett 2015 Section 3.2 from `t = 12` to `t = 8` without
   translating `0 ∈ A` first (matching the order-8 reduction in Sanders 2012 Appendix A,
   `arXiv:1011.0107v2` p. 25 / `Analysis & PDE` 5(3) p. 651, which extends the order-2 projection
   argument of Green and Ruzsa `arXiv:math/0505198v2`, Proposition 6.1, PDF p. 12), any subspace
   `W ≤ κ → ZMod 2` contained in `4 • φ(A)` pulls back along any linear map `φ` injective on
   `8 • A` to an isomorphic subspace `V ≤ ι → ZMod 2` contained in `4 • A`.
4. **Subspace shrinking and QPFR coset-cover / small-span extraction**
   (`exists_subspace_le_card_le`, `CosetCoverAndSmallSpan`,
   `exists_coset_cover_and_small_span_of_subspace_in_four_nsmul`): shrinks any subspace `V ⊆ 4 • A`
   to a sub-subspace `V' ≤ V` of size `min |V| (|A| / 2) ≤ |V'| ≤ |A|`, resolving the
   `|Span(A₀)| ≤ |A|` versus `|V| > |A|` gap between Lovett 2015 Theorem 1.3 (p. 3) and
   Section 3.1 (p. 6), and extracts both a translate cover `A ⊆ T + V'` and a large subset
   `A₀ ⊆ A` with `|Span(s + A₀)| ≤ |A|`.

## Main definitions

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.LinearFreimanModel`: named-field witness for a
  minimal linear Freiman `t`-model of `A ⊆ ι → ZMod 2`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.CosetCoverAndSmallSpan`: named-field witness
  bundling a shrunk subspace `V'` (`|V'| ≤ |A|`), coset cover `T ⊆ A`, and large subset `A₀ ⊆ A`
  with shift `s` satisfying `|Span(s + A₀)| ≤ |A|`.

## Main results

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.exists_minimal_linear_freiman_model`: existence of
  a minimal linear Freiman `t`-model over `𝔽₂^ι`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.subspace_pullback_of_linear_freiman_8_model`:
  order-8 local-to-global subspace pullback from `4 • φ(A)` to `4 • A`.
* `exists_coset_cover_and_small_span_of_subspace_in_four_nsmul`: extracts a coset cover and
  shifted small-span subset from any large subspace in `4 • A`.

## References

* [T. Sanders, *On the Bogolyubov-Ruzsa lemma*, Analysis & PDE 5(3):627-655 (2012), Appendix A,
  pp. 651-652 (`arXiv:1011.0107v2`, pp. 25-26)][Sanders2012]
* [S. Lovett, *An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem*, Theory of
  Computing, Graduate Surveys 6:1-14 (2015), Theorem 1.3 and Sections 3.1-3.2 / Claim 3.2,
  pp. 3, 6-7][Lovett2015]
* B. Green and I. Z. Ruzsa, *Freiman's theorem in an arbitrary abelian group*, J. Lond. Math. Soc.
  75(1):163-175 (2007), `arXiv:math/0505198v2`, Proposition 6.1, PDF p. 12 (explicitly treating
  order `2`; projection argument extended here to arbitrary order `t`).
* I. Z. Ruzsa, *Generalized arithmetical progressions and sumsets*, Acta Math. Hungar.
  65(4):379-388 (1994).
* Directly reuses `LargeSpectrum.lean`, `SubmoduleFinrank.lean`, and
  `CslibFrontier.Foundations.Data.ZMod.Two` (Samuel Schlesinger) and Mathlib's `PluenneckeRuzsa`,
  `RuzsaCovering`, and `Pointwise.Finset.Basic`, with additive-combinatorics context from
  `BalogSzemerediGowers.lean` (Edward Lockhart) and `ZModSpace.lean` (Christian Reitwiessner and
  Samuel Schlesinger).
-/

public section

namespace Cslib.Combinatorics.Additive.BogolyubovRuzsa

open Finset Module
open scoped Pointwise

/-! ### Characteristic-2 sumset identities and Plünnecke-Ruzsa bounds -/

section CharTwoSumsets

variable {ι : Type*}

/-- Every vector in `ι → ZMod 2` is self-inverse under addition. -/
@[simp, scoped grind =]
theorem add_self_zmod2 (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

/-- Negation is the identity on `ι → ZMod 2`. -/
@[simp, scoped grind =]
theorem neg_eq_self_zmod2 (x : ι → ZMod 2) : -x = x :=
  funext fun i => CharTwo.neg_eq (x i)

/-- Subtraction agrees with addition on `ι → ZMod 2`. -/
@[scoped grind =]
theorem sub_eq_add_zmod2 (x y : ι → ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_zmod2]

/-- Pointwise difference and sumset agree on `Finset (ι → ZMod 2)`. -/
theorem finset_sub_eq_add_zmod2 [DecidableEq (ι → ZMod 2)] (A B : Finset (ι → ZMod 2)) :
    A - B = A + B := by
  ext x
  simp only [Finset.mem_sub, Finset.mem_add, sub_eq_add_zmod2]

/-- Adding two equal translates cancels the shift in characteristic 2:
`(s +ᵥ A) + (s +ᵥ B) = A + B`. -/
theorem vadd_add_vadd_zmod2 [DecidableEq (ι → ZMod 2)] (s : ι → ZMod 2)
    (A B : Finset (ι → ZMod 2)) :
    (s +ᵥ A) + (s +ᵥ B) = A + B := by
  ext x
  simp only [Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
  refine ⟨?_, fun ⟨a, ha, b, hb, h⟩ => ⟨s + a, ⟨a, ha, rfl⟩, s + b, ⟨b, hb, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a, ha, b, hb, ?_⟩
    calc a + b = (s + s) + (a + b) := by rw [add_self_zmod2, zero_add]
      _ = (s + a) + (s + b) := by abel
  · calc (s + a) + (s + b) = (s + s) + (a + b) := by abel
      _ = x := by rw [add_self_zmod2, zero_add, h]

/-- In characteristic 2, `0` lies in every even-order sumset `(2 * t) • A` of a nonempty set `A`.
-/
theorem zero_mem_two_mul_nsmul [DecidableEq (ι → ZMod 2)] {A : Finset (ι → ZMod 2)}
    (hA : A.Nonempty) (t : ℕ) : (0 : ι → ZMod 2) ∈ (2 * t) • A := by
  obtain ⟨a₀, ha₀⟩ := hA
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, add_nsmul, two_nsmul]
    have h02 : (0 : ι → ZMod 2) ∈ A + A :=
      Finset.mem_add.mpr ⟨a₀, ha₀, a₀, ha₀, add_self_zmod2 a₀⟩
    simpa only [add_zero] using Finset.add_mem_add ih h02

/-- Monotonicity of even-order sumsets `(2 * r) • A ⊆ (2 * s) • A` for `r ≤ s` and nonempty `A`.
-/
theorem two_mul_nsmul_subset_of_le [DecidableEq (ι → ZMod 2)] {A : Finset (ι → ZMod 2)}
    (hA : A.Nonempty) {r s : ℕ} (hrs : r ≤ s) :
    (2 * r) • A ⊆ (2 * s) • A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [mul_add, add_nsmul]
  intro x hx
  simpa only [add_zero] using Finset.add_mem_add hx (zero_mem_two_mul_nsmul hA k)

/-- For any subspace `V ≤ ι → ZMod 2`, `subspaceFinset V - subspaceFinset V = subspaceFinset V`. -/
@[simp, scoped grind =]
theorem subspaceFinset_sub_self [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    subspaceFinset V - subspaceFinset V = subspaceFinset V := by
  ext x
  simp only [Finset.mem_sub, mem_subspaceFinset, sub_eq_add_zmod2]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => h ▸ V.add_mem ha hb,
    fun hx => ⟨x, hx, 0, V.zero_mem, add_zero x⟩⟩

/-- If a subspace `V ≤ ι → ZMod 2` is contained in `k • A` for some `1 ≤ k`, then `A` is
nonempty. -/
private theorem nonempty_of_subspaceFinset_subset_nsmul [Fintype ι] [DecidableEq ι]
    {A : Finset (ι → ZMod 2)} {V : Submodule (ZMod 2) (ι → ZMod 2)} {k : ℕ} (hk : 1 ≤ k)
    (hV : subspaceFinset V ⊆ k • A) :
    A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exfalso
    cases k with
    | zero => omega
    | succ k' =>
      have h0 : (0 : ι → ZMod 2) ∈ (k' + 1) • (∅ : Finset (ι → ZMod 2)) :=
        hV (mem_subspaceFinset.mpr V.zero_mem)
      simp [succ_nsmul] at h0
  · exact hA

/-- Real-valued Plünnecke-Ruzsa sumset bound: if `|A + A| ≤ K * |A|` with `A` nonempty, then
`|m • A| ≤ K ^ m * |A|`. -/
private theorem card_nsmul_le_of_card_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (m : ℕ) :
    ((m • A).card : ℝ) ≤ K ^ m * (A.card : ℝ) := by
  have hsub : m • A - 0 • A = m • A := by simp
  have hq : (((m • A - 0 • A).card : ℚ≥0) : ℝ) ≤
      (((((A + A).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (m + 0) * (A.card : ℚ≥0) : ℚ≥0) : ℝ) := by
    exact_mod_cast Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A m 0
  rw [hsub, add_zero] at hq
  simp only [NNRat.cast_pow, NNRat.cast_div, NNRat.cast_mul, NNRat.cast_natCast] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr hA.card_pos)).mpr hK) _)
    (Nat.cast_nonneg _))

/-- Any nonempty finite set `A` with `|A + A| ≤ K * |A|` has doubling constant `1 ≤ K`. -/
theorem one_le_doubling_const {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    1 ≤ K := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hle : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injective A fun _ _ h => add_right_cancel h).symm.trans_le
      (Finset.card_le_card fun x hx =>
        match Finset.mem_image.mp hx with
        | ⟨a, ha, h⟩ => h ▸ Finset.add_mem_add ha ha₀)
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩)
  nlinarith only [hle, hK, hpos]

end CharTwoSumsets

/-! ### Minimal linear Freiman `t`-modeling over `𝔽₂^ι` -/

section LinearFreimanModeling

variable {ι : Type*} [Fintype ι]

/-- Named-field witness for a minimal linear Freiman `t`-model of `A ⊆ ι → ZMod 2`
([Lovett][Lovett2015], Claim 3.2, pp. 6-7): a minimal target dimension `dim ≤ |ι|` and
`ZMod 2`-linear map `hom : (ι → ZMod 2) →ₗ[ZMod 2] (Fin dim → ZMod 2)` that is injective on
`t • A` and maps `(2 * t) • A` onto `Finset.univ`. -/
structure LinearFreimanModel (A : Finset (ι → ZMod 2)) (t : ℕ) where
  /-- Target dimension `m` of the ambient model `Fin m → ZMod 2`. -/
  dim : ℕ
  /-- The target dimension is at most `|ι|`. -/
  dim_le : dim ≤ Fintype.card ι
  /-- The `ZMod 2`-linear modeling homomorphism. -/
  hom : (ι → ZMod 2) →ₗ[ZMod 2] (Fin dim → ZMod 2)
  /-- Injectivity of `hom` on `t • A`. -/
  injOn_nsmul : Set.InjOn hom ((t • A : Finset (ι → ZMod 2)) : Set (ι → ZMod 2))
  /-- Surjectivity of `hom` on `(2 * t) • A` onto the full target space `Finset.univ`. -/
  image_two_mul_nsmul : ((2 * t) • A).image hom = Finset.univ
  /-- Minimality of `dim`: no linear map into a strictly smaller space is injective on `t • A`. -/
  minimal : ∀ m' < dim, ∀ ψ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2),
    ¬ Set.InjOn ψ ((t • A : Finset (ι → ZMod 2)) : Set (ι → ZMod 2))

/-- The ambient target space of a minimal linear Freiman `t`-model has cardinality at most
`|(2 * t) • A|`. -/
theorem LinearFreimanModel.card_pow_le {A : Finset (ι → ZMod 2)} {t : ℕ}
    (M : LinearFreimanModel A t) :
    2 ^ M.dim ≤ ((2 * t) • A).card := by
  have hcard : 2 ^ M.dim = (Finset.univ : Finset (Fin M.dim → ZMod 2)).card := by
    simp [ZMod.card]
  rw [hcard, ← M.image_two_mul_nsmul]
  exact Finset.card_image_le

/-- If an additive homomorphism is injective on `t • A`, then it is injective on `s • A` for every
`s ≤ t`. -/
theorem injOn_nsmul_of_le {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {A : Finset G} {φ : G →+ H} {s t : ℕ} (hst : s ≤ t)
    (hφ : Set.InjOn φ ((t • A : Finset G) : Set G)) :
    Set.InjOn φ ((s • A : Finset G) : Set G) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · cases s with
    | zero =>
      intro x hx y hy _
      rw [Finset.mem_coe, zero_nsmul, Finset.mem_zero] at hx hy
      exact hx.trans hy.symm
    | succ s =>
      intro x hx
      simp [succ_nsmul] at hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    intro x hx y hy hxy
    have hpad (u : G) (hu : u ∈ s • A) : u + k • a₀ ∈ (s + k) • A := by
      rw [add_nsmul]
      exact Finset.add_mem_add hu (Finset.nsmul_mem_nsmul ha₀)
    have heq : φ (x + k • a₀) = φ (y + k • a₀) := by rw [map_add, map_add, hxy]
    exact add_right_cancel (hφ (Finset.mem_coe.mpr (hpad x (Finset.mem_coe.mp hx)))
      (Finset.mem_coe.mpr (hpad y (Finset.mem_coe.mp hy))) heq)

/-- For `1 ≤ t`, a linear Freiman `t`-model preserves `A.card`. -/
theorem LinearFreimanModel.card_image {A : Finset (ι → ZMod 2)}
    {t : ℕ} (ht : 1 ≤ t) (M : LinearFreimanModel A t) :
    (A.image M.hom).card = A.card := by
  have hinj : Set.InjOn M.hom.toAddMonoidHom (A : Set (ι → ZMod 2)) := by
    simpa only [one_nsmul] using injOn_nsmul_of_le (φ := M.hom.toAddMonoidHom) ht M.injOn_nsmul
  exact Finset.card_image_of_injOn fun x hx y hy hxy => hinj hx hy hxy

/-- Density lower bound in the minimal linear Freiman `t`-model under doubling `|A + A| ≤ K * |A|`:
`K ^ (-(2 * t)) * 2 ^ M.dim ≤ |A.image M.hom|`. -/
theorem LinearFreimanModel.density_ge_of_doubling {A : Finset (ι → ZMod 2)}
    {t : ℕ} (ht : 1 ≤ t) {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ))
    (M : LinearFreimanModel A t) :
    K ^ (-((2 * t : ℕ) : ℤ)) * (2 : ℝ) ^ M.dim ≤ ((A.image M.hom).card : ℝ) := by
  have hA : A.Nonempty := by
    by_contra hA
    have hne : ((2 * t) • A).Nonempty :=
      Finset.image_nonempty.mp (M.image_two_mul_nsmul.symm ▸ Finset.univ_nonempty)
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.nsmul_empty (by omega : 2 * t ≠ 0)] at hne
    exact Finset.not_nonempty_empty hne
  have hK1 : 1 ≤ K := one_le_doubling_const hA hK
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have h2m : (2 : ℝ) ^ M.dim ≤ K ^ (2 * t) * (A.card : ℝ) := by
    have hnat : (2 : ℝ) ^ M.dim ≤ (((2 * t) • A).card : ℝ) := by exact_mod_cast M.card_pow_le
    exact hnat.trans (card_nsmul_le_of_card_add_le hA hK (2 * t))
  rw [M.card_image ht, zpow_neg, zpow_natCast]
  calc (K ^ (2 * t))⁻¹ * (2 : ℝ) ^ M.dim
      ≤ (K ^ (2 * t))⁻¹ * (K ^ (2 * t) * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2m (by positivity)
    _ = (A.card : ℝ) := inv_mul_cancel_left₀ (pow_ne_zero _ hKpos.ne') _

/-- Explicit coordinate projection `(Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)` whose
kernel is `{0, v}` for a given nonzero vector `v` with `v i₀ = 1`. -/
private def projOutVec {m : ℕ} (v : Fin (m + 1) → ZMod 2) (i₀ : Fin (m + 1)) :
    (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun x j := x (i₀.succAbove j) + x i₀ * v (i₀.succAbove j)
  map_add' x y := funext fun j => by
    simp only [Pi.add_apply]
    ring
  map_smul' c x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The kernel of `projOutVec v i₀` (when `v i₀ = 1`) is `{0, v}`. -/
private theorem projOutVec_eq_zero_iff {m : ℕ} {v : Fin (m + 1) → ZMod 2} {i₀ : Fin (m + 1)}
    (hi₀ : v i₀ = 1) {x : Fin (m + 1) → ZMod 2} :
    projOutVec v i₀ x = 0 ↔ x = 0 ∨ x = v := by
  constructor
  · intro hx
    have hcoord (i : Fin (m + 1)) : x i = x i₀ * v i := by
      by_cases hi : i = i₀
      · rw [hi, hi₀, mul_one]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have hj := congrFun hx j
        simp only [projOutVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
        rw [← zero_add (x i₀ * v (i₀.succAbove j)), ← hj, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
    rcases ZMod.eq_zero_or_one (x i₀) with h0 | h1
    · left
      funext i
      rw [hcoord i, h0, zero_mul]
      rfl
    · right
      funext i
      rw [hcoord i, h1, one_mul]
  · rintro (rfl | rfl)
    · exact map_zero _
    · funext j
      simp only [projOutVec, LinearMap.coe_mk, AddHom.coe_mk, hi₀, one_mul, Pi.zero_apply]
      exact CharTwo.add_self_eq_zero _

/-- **Ruzsa / Green-Ruzsa minimal linear Freiman `t`-modeling over `𝔽₂^ι`**
(extending the projection argument of Green and Ruzsa 2007, `arXiv:math/0505198v2`, Proposition 6.1,
PDF p. 12, which explicitly treats order `2`, to arbitrary order `t`; [Lovett][Lovett2015],
Claim 3.2, pp. 6-7): for every nonempty `A ⊆ ι → ZMod 2` and `t : ℕ`, there exists a minimal
`m ≤ |ι|` and a `ZMod 2`-linear map `φ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)` injective on
`t • A` with `((2 * t) • A).image φ = Finset.univ`. -/
theorem exists_minimal_linear_freiman_model {A : Finset (ι → ZMod 2)} (hA : A.Nonempty) (t : ℕ) :
    Nonempty (LinearFreimanModel A t) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ φ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
      Set.InjOn φ ((t • A : Finset (ι → ZMod 2)) : Set (ι → ZMod 2))
  have hcard_ex : P (Fintype.card ι) := by
    let e := Fintype.equivFin ι
    let φ₀ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin (Fintype.card ι) → ZMod 2) :=
      ⟨⟨fun x j => x (e.symm j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine ⟨φ₀, fun x _ y _ hxy => funext fun i => ?_⟩
    have hi : x (e.symm (e i)) = y (e.symm (e i)) := congrFun hxy (e i)
    simpa only [Equiv.symm_apply_apply] using hi
  have hex : ∃ m, P m := ⟨Fintype.card ι, hcard_ex⟩
  have hm_le : Nat.find hex ≤ Fintype.card ι := Nat.find_min' hex hcard_ex
  have hm_spec : P (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ m' < Nat.find hex, ∀ ψ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin m' → ZMod 2),
      ¬ Set.InjOn ψ ((t • A : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) :=
    fun m' hm' ψ hψ => Nat.find_min hex hm' ⟨ψ, hψ⟩
  generalize Nat.find hex = m at hm_le hm_spec hmin
  obtain ⟨φ, hφ⟩ := hm_spec
  have hsurj : ((2 * t) • A).image φ = Finset.univ := by
    by_contra hne
    have hss : ((2 * t) • A).image φ ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    obtain ⟨v, -, hv⟩ := Finset.exists_of_ssubset hss
    have hv0 : v ≠ 0 := by
      intro h0
      subst h0
      exact hv (Finset.mem_image.mpr ⟨0, zero_mem_two_mul_nsmul hA t, map_zero φ⟩)
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hv0
    have hi₀ : v i₀ = 1 := ZMod.eq_one_of_ne_zero hi₀_ne
    cases m with
    | zero => exact Fin.elim0 i₀
    | succ m' =>
      let ψ := (projOutVec v i₀).comp φ
      refine hmin m' (Nat.lt_succ_self m') ψ fun x hx y hy hxy => ?_
      have hker : projOutVec v i₀ (φ (x + y)) = 0 := by
        have hsub : projOutVec v i₀ (φ x - φ y) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hxy
        rwa [sub_eq_add_zmod2, ← map_add] at hsub
      rcases (projOutVec_eq_zero_iff hi₀).mp hker with h0 | hv_eq
      · have heq : φ x = φ y := by
          rw [map_add] at h0
          calc φ x = (φ x + φ y) + φ y := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = φ y := by rw [h0, zero_add]
        exact hφ hx hy heq
      · exfalso
        have hxy2t : x + y ∈ (2 * t) • A := by
          rw [two_mul, add_nsmul]
          exact Finset.add_mem_add (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy)
        exact hv (Finset.mem_image.mpr ⟨x + y, hxy2t, hv_eq⟩)
  exact ⟨⟨m, hm_le, φ, hφ, hsurj, hmin⟩⟩

end LinearFreimanModeling

/-! ### Order-8 local-to-global subspace pullback -/

section SubspacePullback

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Order-8 local-to-global subspace pullback** (Lean refinement matching the order-8 reduction in
[Sanders][Sanders2012], Appendix A, `arXiv:1011.0107v2` p. 25 / `Analysis & PDE` 5(3) p. 651, which
extends the order-2 projection argument of Green and Ruzsa 2007, `arXiv:math/0505198v2`,
Proposition 6.1, PDF p. 12; tightening [Lovett][Lovett2015], Section 3.2 from `t = 12` to `t = 8`
without translating `0 ∈ A` first): if `φ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)` is injective on
`8 • A` and `W ≤ κ → ZMod 2` satisfies `subspaceFinset W ⊆ 4 • (A.image φ)`, then
`V = {x ∈ 4 • A | φ x ∈ W}` is a `ZMod 2`-subspace of `ι → ZMod 2` with `subspaceFinset V ⊆ 4 • A`
and `finrank V = finrank W`. -/
theorem subspace_pullback_of_linear_freiman_8_model {A : Finset (ι → ZMod 2)}
    (φ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (hφ : Set.InjOn φ ((8 • A : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)))
    (W : Submodule (ZMod 2) (κ → ZMod 2))
    (hW : subspaceFinset W ⊆ 4 • (A.image φ)) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2),
      subspaceFinset V ⊆ 4 • A ∧ Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W := by
  have hA : A.Nonempty :=
    Finset.image_nonempty.mp (nonempty_of_subspaceFinset_subset_nsmul (by omega : 1 ≤ 4) hW)
  have h04 : (0 : ι → ZMod 2) ∈ 4 • A := zero_mem_two_mul_nsmul hA 2
  have h48 : (4 : ℕ) • A ⊆ 8 • A := two_mul_nsmul_subset_of_le hA (by omega : 2 ≤ 4)
  have himg4 : (4 • A).image φ = 4 • (A.image φ) := Finset.image_nsmul φ A 4
  have h0W : φ 0 ∈ W := (map_zero φ).symm ▸ W.zero_mem
  let V : Submodule (ZMod 2) (ι → ZMod 2) :=
    { carrier := {x | x ∈ 4 • A ∧ φ x ∈ W}
      zero_mem' := ⟨h04, h0W⟩
      add_mem' := fun {x y} hx hy => by
        have hφxy : φ (x + y) ∈ subspaceFinset W :=
          mem_subspaceFinset.mpr ((map_add φ x y).symm ▸ W.add_mem hx.2 hy.2)
        have hmem_img : φ (x + y) ∈ (4 • A).image φ := himg4 ▸ hW hφxy
        obtain ⟨z, hz4, hz_eq⟩ := Finset.mem_image.mp hmem_img
        have hxy8 : x + y ∈ 8 • A := by
          rw [show (8 : ℕ) = 4 + 4 by rfl, add_nsmul]
          exact Finset.add_mem_add hx.1 hy.1
        have heq : x + y = z :=
          hφ (Finset.mem_coe.mpr hxy8) (Finset.mem_coe.mpr (h48 hz4)) hz_eq.symm
        exact ⟨heq ▸ hz4, mem_subspaceFinset.mp hφxy⟩
      smul_mem' := fun c x hx => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · rw [zero_smul]
          exact ⟨h04, h0W⟩
        · rwa [one_smul] }
  have hmap : V.map φ = W := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro w hw
      have hmem_img : w ∈ (4 • A).image φ := himg4 ▸ hW (mem_subspaceFinset.mpr hw)
      obtain ⟨x, hx4, rfl⟩ := Finset.mem_image.mp hmem_img
      exact ⟨x, ⟨hx4, hw⟩, rfl⟩
  have hinjV : Set.InjOn φ (V : Set (ι → ZMod 2)) := fun x hx y hy hxy =>
    hφ (Finset.mem_coe.mpr (h48 hx.1)) (Finset.mem_coe.mpr (h48 hy.1)) hxy
  have hker : V ⊓ LinearMap.ker φ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact hinjV hx.1 V.zero_mem (by rw [LinearMap.mem_ker.mp hx.2, map_zero])
  have hfin : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict V)
    rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hker, finrank_bot,
      add_zero] at hrn
    exact hrn.symm
  exact ⟨V, fun x hx => (mem_subspaceFinset.mp hx).1, hfin⟩

end SubspacePullback

/-! ### Subspace shrinking and QPFR coset-cover / small-span extraction -/

section SubspaceShrinkingAndCosetCover

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact subspace shrinking**: for any subspace `V ≤ ι → ZMod 2` and `1 ≤ N`, there exists a
sub-subspace `V' ≤ V` with `|V'| ≤ N` and `min |V| (N / 2) ≤ |V'|`. -/
theorem exists_subspace_le_card_le (V : Submodule (ZMod 2) (ι → ZMod 2)) {N : ℕ} (hN : 1 ≤ N) :
    ∃ V' : Submodule (ZMod 2) (ι → ZMod 2),
      V' ≤ V ∧ (subspaceFinset V').card ≤ N ∧
      min ((subspaceFinset V).card : ℝ) ((N : ℝ) / 2) ≤ ((subspaceFinset V').card : ℝ) := by
  by_cases hle : (subspaceFinset V).card ≤ N
  · exact ⟨V, le_rfl, hle, min_le_left _ _⟩
  · push Not at hle
    let d' : ℕ := Nat.log 2 N
    have hpow_le : 2 ^ d' ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : N < 2 ^ (d' + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have hd'_le : d' ≤ Module.finrank (ZMod 2) V := by
      have hpow_lt : 2 ^ d' < 2 ^ Module.finrank (ZMod 2) V := by
        rw [← card_subspaceFinset]
        exact hpow_le.trans_lt hle
      exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt).le
    obtain ⟨V', hV'le, hV'fin⟩ := Cslib.ForMathlib.Submodule.exists_submodule_le_finrank_eq hd'_le
    refine ⟨V', hV'le, (card_subspaceFinset V' ▸ hV'fin ▸ hpow_le), (min_le_right _ _).trans ?_⟩
    rw [card_subspaceFinset, hV'fin]
    have h2 : (N : ℝ) < 2 * (2 : ℝ) ^ d' := by
      have : (N : ℝ) < ((2 ^ (d' + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_pow
      simpa only [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith

/-- Named-field witness for QPFR coset covering and shifted small-span subset extraction from a
large subspace inside `4 • A` (resolving the `|V| ≤ |A|` gap between Lovett 2015 Theorem 1.3 and
Section 3.1). -/
structure CosetCoverAndSmallSpan (A : Finset (ι → ZMod 2)) (M : ℝ) where
  /-- Shrunk subspace `V'` of cardinality at most `|A|`. -/
  subspace : Submodule (ZMod 2) (ι → ZMod 2)
  /-- Translate set `T ⊆ A` covering `A` by cosets of `subspace`. -/
  translates : Finset (ι → ZMod 2)
  /-- Large subset `A₀ ⊆ A` lying in a single coset of `subspace`. -/
  subset : Finset (ι → ZMod 2)
  /-- Coset shift `s` placing `s +ᵥ subset` inside `subspace`. -/
  shift : ι → ZMod 2
  /-- Cardinality bound `|subspace| ≤ |A|`. -/
  subspace_card_le : (subspaceFinset subspace).card ≤ A.card
  /-- Translate containment `translates ⊆ A`. -/
  translates_subset : translates ⊆ A
  /-- Coset cover `A ⊆ translates + subspaceFinset subspace`. -/
  cover : A ⊆ translates + subspaceFinset subspace
  /-- Bound on number of translates `|translates| ≤ M`. -/
  translates_card_le : (translates.card : ℝ) ≤ M
  /-- Subset containment `subset ⊆ A`. -/
  subset_le : subset ⊆ A
  /-- Large-subset cardinality bound `|A| / M ≤ |subset|`. -/
  subset_card_ge : (A.card : ℝ) / M ≤ (subset.card : ℝ)
  /-- Exact shifted-span bound `|Span(shift +ᵥ subset)| ≤ |A|`. -/
  span_shift_card_le :
    (subspaceFinset
      (Submodule.span (ZMod 2) ((shift +ᵥ subset : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)))).card
        ≤ A.card

/-- **Coset covering and exact shifted small-span extraction from a large subspace in `4 • A`**
(fixing the `|V| > |A|` gap between [Lovett][Lovett2015] Theorem 1.3, p. 3, and Section 3.1,
p. 6; shifting by `s` in `|Span(s +ᵥ A₀)| ≤ |A|` also resolves the `0 ∉ A` singleton obstruction,
where `A = {e₀}` has `|Span(A)| = 2 > 1 = |A|`): given `A ⊆ ι → ZMod 2` with
`|A + A| ≤ K * |A|` and a subspace `V ≤ ι → ZMod 2` with `subspaceFinset V ⊆ 4 • A` and
`c * |A| ≤ |V|` (`c > 0`), shrinks `V` to `V' ≤ V` with `|V'| ≤ |A|`, covers `A` by at most
`M = K ^ 5 / min c (1 / 2)` translates of `V'`, and extracts a subset `A₀ ⊆ A` of size at least
`|A| / M` and shift `s` with `|Span(s +ᵥ A₀)| ≤ |A|`. -/
theorem exists_coset_cover_and_small_span_of_subspace_in_four_nsmul
    {A : Finset (ι → ZMod 2)} {K c : ℝ}
    (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) (hc : 0 < c)
    (V : Submodule (ZMod 2) (ι → ZMod 2))
    (hV_sub : subspaceFinset V ⊆ 4 • A)
    (hV_card : c * (A.card : ℝ) ≤ ((subspaceFinset V).card : ℝ)) :
    Nonempty (CosetCoverAndSmallSpan A (K ^ 5 / min c (1 / 2))) := by
  have hA : A.Nonempty := nonempty_of_subspaceFinset_subset_nsmul (by omega : 1 ≤ 4) hV_sub
  have hK1 : 1 ≤ K := one_le_doubling_const hA hK
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hmin_pos : 0 < min c (1 / 2 : ℝ) := lt_min hc (by norm_num)
  obtain ⟨V', hV'le, hV'card_le, hV'card_ge⟩ := exists_subspace_le_card_le V hA.card_pos
  have hV'_lb : min c (1 / 2 : ℝ) * (A.card : ℝ) ≤ ((subspaceFinset V').card : ℝ) :=
    (le_min (hV_card.trans' (mul_le_mul_of_nonneg_right (min_le_left _ _) hA_pos.le))
      (by linarith [mul_le_mul_of_nonneg_right (min_le_right c (1 / 2 : ℝ)) hA_pos.le])).trans
      hV'card_ge
  set M : ℝ := K ^ 5 / min c (1 / 2 : ℝ)
  have hAV'_card : ((A + subspaceFinset V').card : ℝ) ≤ M * ((subspaceFinset V').card : ℝ) := by
    have hsub5 : A + subspaceFinset V' ⊆ 5 • A := by
      rw [show (5 : ℕ) = 1 + 4 by rfl, add_nsmul, one_nsmul]
      exact Finset.add_subset_add_left ((subspaceFinset_mono hV'le).trans hV_sub)
    have h5 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub5)).trans
      (card_nsmul_le_of_card_add_le hA hK 5)
    have hMA : K ^ 5 * (A.card : ℝ) ≤ M * ((subspaceFinset V').card : ℝ) := by
      rw [show M = K ^ 5 / min c (1 / 2 : ℝ) by rfl, div_mul_eq_mul_div,
        le_div_iff₀ hmin_pos]
      nlinarith [pow_nonneg (zero_lt_one.trans_le hK1).le 5]
    exact h5.trans hMA
  obtain ⟨T, hTA, hT_card, hT_cov⟩ :=
    Finset.ruzsa_covering_add (subspaceFinset_nonempty V') hAV'_card
  rw [subspaceFinset_sub_self] at hT_cov
  have hT_ne : T.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨t, ht, -, -, -⟩ := Finset.mem_add.mp (hT_cov ha₀)
    exact ⟨t, ht⟩
  have hsum_ge : (A.card : ℝ) ≤ ∑ t ∈ T, ((A ∩ (t +ᵥ subspaceFinset V')).card : ℝ) := by
    have hbi : A ⊆ T.biUnion fun t => A ∩ (t +ᵥ subspaceFinset V') := fun a ha => by
      obtain ⟨t, ht, v, hv, rfl⟩ := Finset.mem_add.mp (hT_cov ha)
      exact Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_inter.mpr ⟨ha, Finset.mem_vadd_finset.mpr ⟨v, hv, rfl⟩⟩⟩
    exact_mod_cast (Finset.card_le_card hbi).trans Finset.card_biUnion_le
  obtain ⟨s, hsT, hs_card⟩ : ∃ s ∈ T, (A.card : ℝ) / (T.card : ℝ) ≤
      ((A ∩ (s +ᵥ subspaceFinset V')).card : ℝ) := by
    by_contra h
    push Not at h
    have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
    have hlt := Finset.sum_lt_sum_of_nonempty hT_ne h
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne'] at hlt
    linarith
  let A₀ : Finset (ι → ZMod 2) := A ∩ (s +ᵥ subspaceFinset V')
  have hA₀_ge : (A.card : ℝ) / M ≤ (A₀.card : ℝ) :=
    (div_le_div_of_nonneg_left hA_pos.le (Nat.cast_pos.mpr hT_ne.card_pos) hT_card).trans hs_card
  have hspan_le : Submodule.span (ZMod 2)
      ((s +ᵥ A₀ : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) ≤ V' := by
    refine Submodule.span_le.mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp ha).2
    simpa only [vadd_eq_add, ← add_assoc, add_self_zmod2, zero_add] using
      SetLike.mem_coe.mpr (mem_subspaceFinset.mp hv)
  exact ⟨⟨V', T, A₀, s, hV'card_le, hTA, hT_cov, hT_card, Finset.inter_subset_left, hA₀_ge,
    (Finset.card_le_card (subspaceFinset_mono hspan_le)).trans hV'card_le⟩⟩

end SubspaceShrinkingAndCosetCover

/-! ### Non-vacuity and boundary witnesses -/

-- Boundary witness (`n = 0`): on `Fin 0 → ZMod 2`, the minimal linear Freiman model has `dim = 0`.
private example :
    ∃ M : LinearFreimanModel (Finset.univ : Finset (Fin 0 → ZMod 2)) 8, M.dim = 0 := by
  obtain ⟨M⟩ := exists_minimal_linear_freiman_model
    (A := (Finset.univ : Finset (Fin 0 → ZMod 2))) Finset.univ_nonempty 8
  exact ⟨M, Nat.eq_zero_of_le_zero (by simpa using M.dim_le)⟩

-- Concrete compression witness: `A = {0, e₀} ⊆ Fin 3 → ZMod 2` has a minimal 8-model with
-- `dim ≤ 1`.
private example :
    let e₀ : Fin 3 → ZMod 2 := Pi.single 0 1
    ∃ M : LinearFreimanModel ({0, e₀} : Finset (Fin 3 → ZMod 2)) 8, M.dim ≤ 1 := by
  intro e₀
  obtain ⟨M⟩ := exists_minimal_linear_freiman_model
    (A := ({0, e₀} : Finset (Fin 3 → ZMod 2))) (Finset.insert_nonempty 0 {e₀}) 8
  have hsub : (16 : ℕ) • ({0, e₀} : Finset (Fin 3 → ZMod 2)) ⊆ {0, e₀} := by
    have hstep : ∀ k : ℕ, k • ({0, e₀} : Finset (Fin 3 → ZMod 2)) ⊆ {0, e₀} := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [zero_nsmul, Finset.mem_zero] at hx
        simp [hx]
      | succ k ih =>
        intro x hx
        rw [succ_nsmul] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
        have ha' := ih ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb ⊢
        rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl
        · left; simp
        · right; simp
        · right; simp
        · left; exact add_self_zmod2 e₀
    exact hstep 16
  have hpow : 2 ^ M.dim ≤ 2 ^ 1 := by
    calc 2 ^ M.dim ≤ ((16 : ℕ) • ({0, e₀} : Finset (Fin 3 → ZMod 2))).card := M.card_pow_le
      _ ≤ ({0, e₀} : Finset (Fin 3 → ZMod 2)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  exact ⟨M, (Nat.pow_le_pow_iff_right one_lt_two).mp hpow⟩

-- Subspace-shrinking witness: shrinking `⊤` (`|⊤| = 4`) to size `≤ 2` yields a subspace of size
-- `2` on `Fin 2 → ZMod 2`.
private example :
    ∃ V' : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      (subspaceFinset V').card ≤ 2 ∧ (1 : ℝ) ≤ ((subspaceFinset V').card : ℝ) := by
  obtain ⟨V', -, hle, hge⟩ := exists_subspace_le_card_le
    (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (N := 2) (by omega)
  have htop : ((subspaceFinset (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))).card : ℝ) = 4 := by
    simp [card_subspaceFinset]
  rw [htop] at hge
  refine ⟨V', hle, ?_⟩
  have hmin : (1 : ℝ) ≤ min (4 : ℝ) ((2 : ℝ) / 2) := by norm_num
  exact hmin.trans hge

end Cslib.Combinatorics.Additive.BogolyubovRuzsa
