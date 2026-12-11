/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# One-Cut and Two-Cut Coherence Width, Homogeneous ABPs, and Product Rank

This module develops one-cut (restricted strength / polynomial slice rank) and two-cut coherence
decompositions of homogeneous multivariate polynomials, their endpoint-subspace characterizations,
the lower bound on homogeneous algebraic branching program (ABP) width, and the quadratic
equivalence with three-factor product rank. These definitions and bounds are original
to this formalization, modeling homogeneous ABP width via two-cut coherence and
three-factor product rank over two internal ABP layers with `0 < k ≤ ℓ < d`.

## Main definitions

* `Cslib.Circuits.Arithmetic.HasOneCutWidth`,
  `Cslib.Circuits.Arithmetic.oneCutComplexity`: degree-`k` restricted strength
  (polynomial slice rank at `k = 1`), taking values in `ℕ∞` (`⊤` when infeasible).
* `Cslib.Circuits.Arithmetic.HasTwoCutWidth`,
  `Cslib.Circuits.Arithmetic.twoCutComplexity`: two-cut coherence width across
  degree cuts `(k, ℓ)`, taking values in `ℕ∞` (`⊤` when infeasible).
* `Cslib.Circuits.Arithmetic.oneCutEndpointSpan`,
  `Cslib.Circuits.Arithmetic.twoCutEndpointSpan`: endpoint-subspace spans
  `P · R_{d - k}` and `P · R_{ℓ - k} · Q`.
* `Cslib.Circuits.Arithmetic.HomogeneousABP`,
  `Cslib.Circuits.Arithmetic.minABPWidth`: layered single-source/single-sink
  homogeneous algebraic branching programs and their minimum internal width in `ℕ∞`.
* `Cslib.Circuits.Arithmetic.HasThreeFactorWidth`,
  `Cslib.Circuits.Arithmetic.threeFactorProductRank`: three-factor product rank in `ℕ∞`
  for a degree profile `(k, ℓ - k, d - ℓ)`.

## Main results

* `Cslib.Circuits.Arithmetic.oneCutComplexity_eq_min_finrank_subspace` &
  `Cslib.Circuits.Arithmetic.twoCutComplexity_eq_min_max_finrank_subspace`:
  endpoint-subspace characterizations of one-cut and two-cut width.
* `Cslib.Circuits.Arithmetic.max_oneCutComplexity_le_twoCutComplexity`:
  local lower bound `max(C_k(f), C_ℓ(f)) ≤ C_{k,ℓ}(f)`.
* `Cslib.Circuits.Arithmetic.twoCutComplexity_le_minABPWidth`:
  two-cut width lower-bounds minimum homogeneous ABP width.
* `Cslib.Circuits.Arithmetic.twoCutComplexity_le_threeFactorProductRank_le_sq`:
  quadratic comparison `C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2` with three-factor product rank.
-/

public section

noncomputable section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open scoped BigOperators

/-! ### Core one-cut and two-cut coherence definitions -/

section CoreDefs

variable {σ F : Type*} [CommSemiring F]

/-- Existence of a degree-`(k, d - k)` one-cut decomposition of `f` of width `r` with `k ≤ d`. -/
def HasOneCutWidth (k d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  k ≤ d ∧
    ∃ (p q : Fin r → MvPolynomial σ F),
      (∀ i, (p i).IsHomogeneous k) ∧
      (∀ i, (q i).IsHomogeneous (d - k)) ∧
      f = ∑ i, p i * q i

/-- Characterization of `HasOneCutWidth`. -/
theorem hasOneCutWidth_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    HasOneCutWidth k d f r ↔
      k ≤ d ∧
        ∃ (p q : Fin r → MvPolynomial σ F),
          (∀ i, (p i).IsHomogeneous k) ∧
          (∀ i, (q i).IsHomogeneous (d - k)) ∧
          f = ∑ i, p i * q i :=
  Iff.rfl

/-- Any polynomial admitting a degree-`(k, d - k)` one-cut decomposition is homogeneous of
degree `d`. -/
theorem HasOneCutWidth.isHomogeneous {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) : f.IsHomogeneous d := by
  obtain ⟨hk, p, q, hp, hq, rfl⟩ := h
  refine IsHomogeneous.sum _ _ d fun i _ ↦ ?_
  simpa [Nat.add_sub_cancel' hk] using (hp i).mul (hq i)

/-- The degree-`k` restricted strength `C_k(f)` (at `k = 1`, polynomial slice rank), defined in
`ℕ∞` as the least width `r` of a representation `f = ∑_{i=1}^r p_i q_i` with `k ≤ d`,
`p_i ∈ R_k`, and `q_i ∈ R_{d - k}`, or `⊤` if none exists. -/
def oneCutComplexity (k d : ℕ) (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasOneCutWidth k d f r), (r : ℕ∞)

/-- Existence of a degree-`(k, l - k, d - l)` two-cut representation of `f` of width `r` with
`k ≤ l ≤ d`. -/
def HasTwoCutWidth (k l d : ℕ) (f : MvPolynomial σ F) (r : ℕ) : Prop :=
  k ≤ l ∧ l ≤ d ∧
    ∃ (p : Fin r → MvPolynomial σ F)
      (m : Fin r → Fin r → MvPolynomial σ F)
      (q : Fin r → MvPolynomial σ F),
      (∀ i, (p i).IsHomogeneous k) ∧
      (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
      (∀ j, (q j).IsHomogeneous (d - l)) ∧
      f = ∑ i, ∑ j, p i * m i j * q j

/-- Characterization of `HasTwoCutWidth`. -/
theorem hasTwoCutWidth_iff {k l d r : ℕ} {f : MvPolynomial σ F} :
    HasTwoCutWidth k l d f r ↔
      k ≤ l ∧ l ≤ d ∧
        ∃ (p : Fin r → MvPolynomial σ F)
          (m : Fin r → Fin r → MvPolynomial σ F)
          (q : Fin r → MvPolynomial σ F),
          (∀ i, (p i).IsHomogeneous k) ∧
          (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
          (∀ j, (q j).IsHomogeneous (d - l)) ∧
          f = ∑ i, ∑ j, p i * m i j * q j :=
  Iff.rfl

/-- Any polynomial admitting a degree-`(k, l - k, d - l)` two-cut representation is homogeneous of
degree `d`. -/
theorem HasTwoCutWidth.isHomogeneous {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) : f.IsHomogeneous d := by
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, rfl⟩ := h
  refine IsHomogeneous.sum _ _ d fun i _ ↦ IsHomogeneous.sum _ _ d fun j _ ↦ ?_
  have hdeg : k + (l - k) + (d - l) = d := by omega
  rw [← hdeg]
  exact ((hp i).mul (hm i j)).mul (hq j)

/-- The two-cut coherence complexity `C_{k,ℓ}(f)` in `ℕ∞`, defined as the least `r` for which
`k ≤ ℓ ≤ d` and `f = ∑_{i,j=1}^r p_i m_{ij} q_j` with `p_i ∈ R_k`, `m_{ij} ∈ R_{ℓ - k}`, and
`q_j ∈ R_{d - ℓ}`, or `⊤` if none exists. -/
def twoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasTwoCutWidth k l d f r), (r : ℕ∞)

/-- Every homogeneous polynomial of degree `d` admits a one-cut decomposition at any cut
`k ≤ d`. -/
private lemma exists_hasOneCutWidth {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    ∃ r, HasOneCutWidth k d f r := by
  classical
  let e := f.support.equivFin
  have hsplit : ∀ m ∈ f.support,
      ∃ m₁ m₂ : σ →₀ ℕ, m₁ + m₂ = m ∧ m₁.degree = k ∧ m₂.degree = d - k := by
    intro m hm
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hm).symm
    obtain ⟨m₁, hm₁le, hd1⟩ := Finsupp.exists_le_degree_eq m k (hdeg.symm ▸ hk)
    obtain ⟨m₂, hm12⟩ := le_iff_exists_add.mp hm₁le
    have hd2 : m₂.degree = d - k := by
      have := congrArg Finsupp.degree hm12
      rw [map_add, hd1, hdeg] at this
      omega
    exact ⟨m₁, m₂, hm12.symm, hd1, hd2⟩
  let p : Fin f.support.card → MvPolynomial σ F := fun i ↦
    monomial (hsplit (e.symm i).val (e.symm i).property).choose (f.coeff (e.symm i).val)
  let q : Fin f.support.card → MvPolynomial σ F := fun i ↦
    monomial (hsplit (e.symm i).val (e.symm i).property).choose_spec.choose 1
  refine ⟨f.support.card, hk, p, q, ?_, ?_, ?_⟩
  · intro i
    exact isHomogeneous_monomial (f.coeff (e.symm i).val)
      (hsplit (e.symm i).val (e.symm i).property).choose_spec.choose_spec.2.1
  · intro i
    exact isHomogeneous_monomial (1 : F)
      (hsplit (e.symm i).val (e.symm i).property).choose_spec.choose_spec.2.2
  · calc
      f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
      _ = ∑ m : f.support, monomial m.val (f.coeff m.val) := (Finset.sum_attach _ _).symm
      _ = ∑ i : Fin f.support.card, monomial (e.symm i).val (f.coeff (e.symm i).val) :=
        (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin f.support.card, p i * q i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [p, q, monomial_mul_monomial, mul_one]
        rw [(hsplit (e.symm i).val (e.symm i).property).choose_spec.choose_spec.1]

/-- Every homogeneous polynomial of degree `d` admits a two-cut representation at cuts
`k ≤ l ≤ d`. -/
private lemma exists_hasTwoCutWidth {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    ∃ r, HasTwoCutWidth k l d f r := by
  classical
  obtain ⟨r, _, p, q', hp, hq', rfl⟩ := exists_hasOneCutWidth hf (hkl.trans hld)
  have hex : ∀ i : Fin r, ∃ s, HasOneCutWidth (l - k) (d - k) (q' i) s := fun i ↦
    exists_hasOneCutWidth (hq' i) (by omega)
  choose s _ a b ha hb' hq'_eq using hex
  have hb : ∀ i j, (b i j).IsHomogeneous (d - l) := fun i j ↦ by
    have hdeg : d - k - (l - k) = d - l := by omega
    rw [← hdeg]
    exact hb' i j
  let R := ∑ i : Fin r, s i
  let e : (Σ i : Fin r, Fin (s i)) ≃ Fin R := Fintype.equivFinOfCardEq (by simp [R])
  let P : Fin R → MvPolynomial σ F := fun t ↦ p (e.symm t).1
  let M : Fin R → Fin R → MvPolynomial σ F := fun t₁ t₂ ↦
    if t₁ = t₂ then a (e.symm t₁).1 (e.symm t₁).2 else 0
  let Q : Fin R → MvPolynomial σ F := fun t ↦ b (e.symm t).1 (e.symm t).2
  refine ⟨R, hkl, hld, P, M, Q, ?_, ?_, ?_, ?_⟩
  · intro t; exact hp _
  · intro t₁ t₂
    simp only [M]
    split_ifs
    · exact ha _ _
    · exact isHomogeneous_zero _ _ _
  · intro t; exact hb _ _
  · calc
      ∑ i : Fin r, p i * q' i
        = ∑ i : Fin r, ∑ j : Fin (s i), p i * a i j * b i j := by
          sum_ring [hq'_eq]
      _ = ∑ x : (Σ i : Fin r, Fin (s i)), p x.1 * a x.1 x.2 * b x.1 x.2 :=
          (Fintype.sum_sigma (fun x : (Σ i : Fin r, Fin (s i)) ↦
            p x.1 * a x.1 x.2 * b x.1 x.2)).symm
      _ = ∑ t : Fin R, P t * M t t * Q t := by
          refine (Fintype.sum_equiv e.symm _ _ fun t ↦ ?_).symm
          simp [P, M, Q]
      _ = ∑ t₁ : Fin R, ∑ t₂ : Fin R, P t₁ * M t₁ t₂ * Q t₂ := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.sum_eq_single t₁]
          · intro t₂ _ hne
            simp [M, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ t₁) h

/-- Monotonicity of `HasOneCutWidth` in the width parameter `r`. -/
theorem HasOneCutWidth.mono {k d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r₁) (hle : r₁ ≤ r₂) :
    HasOneCutWidth k d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hk, p, q, hp, hq, rfl⟩ := h
  refine ⟨hk, Fin.append p (fun _ ↦ 0), Fin.append q (fun _ ↦ 0), ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hp a
    · simpa using isHomogeneous_zero σ F k
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hq a
    · simpa using isHomogeneous_zero σ F (d - k)
  · rw [Fin.sum_univ_add]
    simp

/-- Monotonicity of `HasTwoCutWidth` in the width parameter `r`. -/
theorem HasTwoCutWidth.mono {k l d r₁ r₂ : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r₁) (hle : r₁ ≤ r₂) :
    HasTwoCutWidth k l d f r₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, rfl⟩ := h
  let p' : Fin (r₁ + c) → MvPolynomial σ F := Fin.append p (fun _ ↦ 0)
  let q' : Fin (r₁ + c) → MvPolynomial σ F := Fin.append q (fun _ ↦ 0)
  let m' : Fin (r₁ + c) → Fin (r₁ + c) → MvPolynomial σ F := fun i j ↦
    Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ m a b) (fun _ ↦ 0) j) (fun _ ↦ 0) i
  refine ⟨hkl, hld, p', m', q', ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [p'] using hp a
    · simpa [p'] using isHomogeneous_zero σ F k
  · intro i j
    refine Fin.addCases (fun a ↦ ?_) (fun _ ↦ ?_) i
    · refine Fin.addCases (fun b ↦ ?_) (fun _ ↦ ?_) j
      · simpa [m'] using hm a b
      · simpa [m'] using isHomogeneous_zero σ F (l - k)
    · simpa [m'] using isHomogeneous_zero σ F (l - k)
  · intro j
    refine Fin.addCases (fun b ↦ ?_) (fun _ ↦ ?_) j
    · simpa [q'] using hq b
    · simpa [q'] using isHomogeneous_zero σ F (d - l)
  · rw [Fin.sum_univ_add]
    have hzero : ∑ i : Fin c, ∑ j : Fin (r₁ + c),
        p' (Fin.natAdd r₁ i) * m' (Fin.natAdd r₁ i) j * q' j = 0 := by
      simp [p', m']
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp [p', m', q']

/-- `HasOneCutWidth k d f r` implies `oneCutComplexity k d f ≤ r`. -/
theorem oneCutComplexity_le {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) : oneCutComplexity k d f ≤ r :=
  iInf₂_le r h

/-- `n ≤ oneCutComplexity k d f` holds iff every one-cut decomposition of `f` has width at least
`n`. -/
theorem le_oneCutComplexity_iff {k d : ℕ} {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ oneCutComplexity k d f ↔ ∀ r, HasOneCutWidth k d f r → n ≤ r :=
  le_iInf₂_iff

/-- Characterization of `oneCutComplexity k d f ≤ r` for finite `r`. -/
theorem oneCutComplexity_le_iff {k d r : ℕ} {f : MvPolynomial σ F} :
    oneCutComplexity k d f ≤ r ↔ HasOneCutWidth k d f r := by
  constructor
  · intro h
    rw [oneCutComplexity, ENat.iInf_le_natCast_iff] at h
    obtain ⟨s, hs⟩ := h
    rw [ENat.iInf_le_natCast_iff] at hs
    obtain ⟨hw, hle⟩ := hs
    exact hw.mono (ENat.natCast_le_natCast.mp hle)
  · exact oneCutComplexity_le

/-- `oneCutComplexity k d f` is finite iff `k ≤ d` and `f` is homogeneous of degree `d`. -/
theorem oneCutComplexity_ne_top_iff {k d : ℕ} {f : MvPolynomial σ F} :
    oneCutComplexity k d f ≠ ⊤ ↔ k ≤ d ∧ f.IsHomogeneous d := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
    have hw : HasOneCutWidth k d f r := oneCutComplexity_le_iff.mp hr.symm.le
    exact ⟨hw.1, hw.isHomogeneous⟩
  · rintro ⟨hk, hf⟩
    obtain ⟨r, hr⟩ := exists_hasOneCutWidth hf hk
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) (oneCutComplexity_le hr)

/-- A homogeneous polynomial attains its `oneCutComplexity` at a finite width when `k ≤ d`. -/
theorem exists_hasOneCutWidth_eq_oneCutComplexity {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    ∃ r : ℕ, HasOneCutWidth k d f r ∧ (r : ℕ∞) = oneCutComplexity k d f := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (oneCutComplexity_ne_top_iff.mpr ⟨hk, hf⟩)
  exact ⟨r, oneCutComplexity_le_iff.mp hr.symm.le, hr⟩

/-- `HasTwoCutWidth k l d f r` implies `twoCutComplexity k l d f ≤ r`. -/
theorem twoCutComplexity_le {k l d r : ℕ} {f : MvPolynomial σ F}
    (h : HasTwoCutWidth k l d f r) : twoCutComplexity k l d f ≤ r :=
  iInf₂_le r h

/-- `n ≤ twoCutComplexity k l d f` holds iff every two-cut representation of `f` has width at
least `n`. -/
theorem le_twoCutComplexity_iff {k l d : ℕ} {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ twoCutComplexity k l d f ↔ ∀ r, HasTwoCutWidth k l d f r → n ≤ r :=
  le_iInf₂_iff

/-- Characterization of `twoCutComplexity k l d f ≤ r` for finite `r`. -/
theorem twoCutComplexity_le_iff {k l d r : ℕ} {f : MvPolynomial σ F} :
    twoCutComplexity k l d f ≤ r ↔ HasTwoCutWidth k l d f r := by
  constructor
  · intro h
    rw [twoCutComplexity, ENat.iInf_le_natCast_iff] at h
    obtain ⟨s, hs⟩ := h
    rw [ENat.iInf_le_natCast_iff] at hs
    obtain ⟨hw, hle⟩ := hs
    exact hw.mono (ENat.natCast_le_natCast.mp hle)
  · exact twoCutComplexity_le

/-- `twoCutComplexity k l d f` is finite iff `k ≤ l ≤ d` and `f` is homogeneous of degree `d`. -/
theorem twoCutComplexity_ne_top_iff {k l d : ℕ} {f : MvPolynomial σ F} :
    twoCutComplexity k l d f ≠ ⊤ ↔ k ≤ l ∧ l ≤ d ∧ f.IsHomogeneous d := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
    have hw : HasTwoCutWidth k l d f r := twoCutComplexity_le_iff.mp hr.symm.le
    exact ⟨hw.1, hw.2.1, hw.isHomogeneous⟩
  · rintro ⟨hkl, hld, hf⟩
    obtain ⟨r, hr⟩ := exists_hasTwoCutWidth hf hkl hld
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) (twoCutComplexity_le hr)

/-- A homogeneous polynomial attains its `twoCutComplexity` at a finite width when `k ≤ l ≤ d`. -/
theorem exists_hasTwoCutWidth_eq_twoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    ∃ r : ℕ, HasTwoCutWidth k l d f r ∧ (r : ℕ∞) = twoCutComplexity k l d f := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (twoCutComplexity_ne_top_iff.mpr ⟨hkl, hld, hf⟩)
  exact ⟨r, twoCutComplexity_le_iff.mp hr.symm.le, hr⟩

/-- The zero polynomial has one-cut complexity `0` at every valid cut `k ≤ d`. -/
@[simp]
theorem oneCutComplexity_zero {k d : ℕ} (hk : k ≤ d) :
    oneCutComplexity k d (0 : MvPolynomial σ F) = 0 :=
  le_antisymm (oneCutComplexity_le
    ⟨hk, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩) zero_le

/-- The zero polynomial has two-cut complexity `0` at every valid cut `k ≤ l ≤ d`. -/
@[simp]
theorem twoCutComplexity_zero {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d (0 : MvPolynomial σ F) = 0 :=
  le_antisymm (twoCutComplexity_le
    ⟨hkl, hld, Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩) zero_le

/-- Subadditivity of `HasOneCutWidth`. -/
theorem HasOneCutWidth.add {k d r₁ r₂ : ℕ} {f g : MvPolynomial σ F}
    (hf : HasOneCutWidth k d f r₁) (hg : HasOneCutWidth k d g r₂) :
    HasOneCutWidth k d (f + g) (r₁ + r₂) := by
  obtain ⟨hk, p₁, q₁, hp₁, hq₁, rfl⟩ := hf
  obtain ⟨_, p₂, q₂, hp₂, hq₂, rfl⟩ := hg
  refine ⟨hk, Fin.append p₁ p₂, Fin.append q₁ q₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hp₁ a
    · simpa using hp₂ b
  · intro i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hq₁ a
    · simpa using hq₂ b
  · rw [Fin.sum_univ_add]
    simp

/-- A single product `p * q` with `k ≤ d`, `p ∈ R_k`, and `q ∈ R_{d - k}` has one-cut width `1`. -/
theorem hasOneCutWidth_mul {k d : ℕ} {p q : MvPolynomial σ F} (hk : k ≤ d)
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous (d - k)) : HasOneCutWidth k d (p * q) 1 :=
  ⟨hk, fun _ ↦ p, fun _ ↦ q, fun _ ↦ hp, fun _ ↦ hq, by simp⟩

/-- `HasOneCutWidth` is closed under finite sums, with the widths adding up. -/
theorem HasOneCutWidth.sum {ι : Type*} {k d : ℕ} (s : Finset ι) {f : ι → MvPolynomial σ F}
    {r : ι → ℕ} (hk : k ≤ d) (h : ∀ i ∈ s, HasOneCutWidth k d (f i) (r i)) :
    HasOneCutWidth k d (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨hk, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (s.mem_insert_self a)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Negation preserves `HasOneCutWidth`. -/
theorem HasOneCutWidth.neg {R : Type*} [CommRing R] {k d r : ℕ} {f : MvPolynomial σ R}
    (hf : HasOneCutWidth k d f r) : HasOneCutWidth k d (-f) r := by
  obtain ⟨hk, p, q, hp, hq, rfl⟩ := hf
  exact ⟨hk, fun i ↦ -p i, q, fun i ↦ (hp i).neg, hq, by simp⟩

/-- Subadditivity of `HasOneCutWidth` for differences. -/
theorem HasOneCutWidth.sub {R : Type*} [CommRing R] {k d r₁ r₂ : ℕ} {f g : MvPolynomial σ R}
    (hf : HasOneCutWidth k d f r₁) (hg : HasOneCutWidth k d g r₂) :
    HasOneCutWidth k d (f - g) (r₁ + r₂) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Subadditivity of `oneCutComplexity`. -/
theorem oneCutComplexity_add_le (k d : ℕ) (f g : MvPolynomial σ F) :
    oneCutComplexity k d (f + g) ≤ oneCutComplexity k d f + oneCutComplexity k d g := by
  cases hf : oneCutComplexity k d f with
  | top => simp
  | coe r₁ =>
    cases hg : oneCutComplexity k d g with
    | top => simp
    | coe r₂ =>
      have h₁ : HasOneCutWidth k d f r₁ := oneCutComplexity_le_iff.mp hf.le
      have h₂ : HasOneCutWidth k d g r₂ := oneCutComplexity_le_iff.mp hg.le
      exact_mod_cast oneCutComplexity_le (h₁.add h₂)

/-- Symmetry of one-cut width: `HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r` when
`k ≤ d`. -/
theorem hasOneCutWidth_symm {k d r : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    HasOneCutWidth k d f r ↔ HasOneCutWidth (d - k) d f r := by
  constructor <;> rintro ⟨_, p, q, hp, hq, rfl⟩
  · refine ⟨Nat.sub_le d k, q, p, hq, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
    rw [Nat.sub_sub_self hk]
    exact hp i
  · refine ⟨hk, q, p, fun i ↦ ?_, hp, Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
    rw [Nat.sub_sub_self hk] at hq
    exact hq i

/-- Symmetry of one-cut complexity: `C_k(f) = C_{d - k}(f)` when `k ≤ d`. -/
theorem oneCutComplexity_symm {k d : ℕ} {f : MvPolynomial σ F} (hk : k ≤ d) :
    oneCutComplexity k d f = oneCutComplexity (d - k) d f := by
  simp only [oneCutComplexity, hasOneCutWidth_symm hk]

/-- For any finite variable set `σ`, every degree-`d` form (`1 ≤ d`) has slice rank at most
`Fintype.card σ`. -/
private lemma hasOneCutWidth_one_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    HasOneCutWidth 1 d f (Fintype.card σ) := by
  classical
  by_cases hne : IsEmpty σ
  · have hf0 : f = 0 := by
      have h0 : f.IsHomogeneous 0 := isHomogeneous_of_isEmpty σ F f
      by_contra hfn
      have := hf.inj_right h0 hfn
      omega
    subst hf0
    have hcard : Fintype.card σ = 0 := Fintype.card_eq_zero
    rw [hcard]
    exact ⟨hd, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  · rw [not_isEmpty_iff] at hne
    have hpick : ∀ m ∈ f.support, ∃ i : σ, 1 ≤ m i := by
      intro m hm
      have hdeg : m.degree = d := by
        rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hm).symm
      have hne_m : m.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [Finsupp.degree_apply, h, Finset.sum_empty] at hdeg
        omega
      obtain ⟨i, hi⟩ := hne_m
      exact ⟨i, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)⟩
    let pick : (σ →₀ ℕ) → σ := fun m ↦
      if hm : m ∈ f.support then (hpick m hm).choose else Classical.arbitrary σ
    let e := Fintype.equivFin σ
    let p : Fin (Fintype.card σ) → MvPolynomial σ F := fun idx ↦ X (e.symm idx)
    let q : Fin (Fintype.card σ) → MvPolynomial σ F := fun idx ↦
      ∑ m ∈ f.support.filter (fun m ↦ pick m = e.symm idx),
        monomial (m - Finsupp.single (e.symm idx) 1) (f.coeff m)
    have hsingle_le : ∀ {idx : Fin (Fintype.card σ)} {m : σ →₀ ℕ},
        m ∈ f.support.filter (fun m ↦ pick m = e.symm idx) →
          Finsupp.single (e.symm idx) 1 ≤ m := by
      intro idx m hm
      obtain ⟨hmf, hpm⟩ := Finset.mem_filter.mp hm
      refine Finsupp.single_le_iff.mpr ?_
      rw [← hpm]
      simp only [pick, hmf, ↓reduceDIte]
      exact (hpick m hmf).choose_spec
    refine ⟨hd, p, q, ?_, ?_, ?_⟩
    · intro idx; exact isHomogeneous_X F (e.symm idx)
    · intro idx
      refine IsHomogeneous.sum _ _ (d - 1) fun m hm ↦ ?_
      obtain ⟨hmf, _⟩ := Finset.mem_filter.mp hm
      have hadd := tsub_add_cancel_of_le (hsingle_le hm)
      have hdeg : (m - Finsupp.single (e.symm idx) 1).degree = d - 1 := by
        have htot : ((m - Finsupp.single (e.symm idx) 1) + Finsupp.single (e.symm idx) 1).degree =
            (m - Finsupp.single (e.symm idx) 1).degree + (Finsupp.single (e.symm idx) 1).degree :=
          map_add Finsupp.degree _ _
        have hdeg_m : m.degree = d := by
          rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hmf).symm
        rw [hadd, hdeg_m, Finsupp.degree_single] at htot
        omega
      exact isHomogeneous_monomial (f.coeff m) hdeg
    · calc
        f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
        _ = ∑ i : σ, ∑ m ∈ f.support.filter (fun m ↦ pick m = i), monomial m (f.coeff m) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (fun _ _ ↦ Finset.mem_univ _)]
        _ = ∑ idx : Fin (Fintype.card σ),
              ∑ m ∈ f.support.filter (fun m ↦ pick m = e.symm idx), monomial m (f.coeff m) :=
            (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
        _ = ∑ idx : Fin (Fintype.card σ), p idx * q idx := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp only [p, q, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hsingle_le hm)]

/-- Slice rank of any degree-`d` form (`1 ≤ d`) in finitely many variables is at most
`Fintype.card σ`. -/
theorem oneCutComplexity_one_le_card [Fintype σ] {d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    oneCutComplexity 1 d f ≤ Fintype.card σ :=
  oneCutComplexity_le (hasOneCutWidth_one_card hf hd)

private lemma sum_fin_pad {M : Type*} [AddCommMonoid M] {r R : ℕ} (h : r ≤ R)
    (g : Fin r → M) :
    ∑ i : Fin R, (if hi : i.val < r then g ⟨i.val, hi⟩ else 0) = ∑ i : Fin r, g i := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin r,
      (if hi : (Fin.castAdd c i).val < r then g ⟨(Fin.castAdd c i).val, hi⟩ else 0) =
      ∑ i : Fin r, g i := Finset.sum_congr rfl fun i _ ↦ by simp
  have h2 : ∑ j : Fin c,
      (if hj : (Fin.natAdd r j).val < r then g ⟨(Fin.natAdd r j).val, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h1, h2, add_zero]

/-- Any rectangular three-block factorization of left width `rL` and right width `rR` yields a
square two-cut representation of width `max rL rR` when `k ≤ l ≤ d`. -/
theorem hasTwoCutWidth_of_rect {k l d rL rR : ℕ} (hkl : k ≤ l) (hld : l ≤ d)
    (p : Fin rL → MvPolynomial σ F)
    (m : Fin rL → Fin rR → MvPolynomial σ F)
    (q : Fin rR → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous k)
    (hm : ∀ i j, (m i j).IsHomogeneous (l - k))
    (hq : ∀ j, (q j).IsHomogeneous (d - l)) :
    HasTwoCutWidth k l d (∑ i, ∑ j, p i * m i j * q j) (max rL rR) := by
  rw [hasTwoCutWidth_iff]
  set R := max rL rR
  let p' : Fin R → MvPolynomial σ F := fun i ↦ if hi : i.val < rL then p ⟨i.val, hi⟩ else 0
  let q' : Fin R → MvPolynomial σ F := fun j ↦ if hj : j.val < rR then q ⟨j.val, hj⟩ else 0
  let m' : Fin R → Fin R → MvPolynomial σ F := fun i j ↦
    if hi : i.val < rL then if hj : j.val < rR then m ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  refine ⟨hkl, hld, p', m', q', ?_, ?_, ?_, ?_⟩
  · intro i; simp only [p']; split_ifs; exacts [hp _, isHomogeneous_zero σ F k]
  · intro i j
    simp only [m']
    split_ifs
    · exact hm _ _
    · exact isHomogeneous_zero σ F (l - k)
    · exact isHomogeneous_zero σ F (l - k)
  · intro j; simp only [q']; split_ifs; exacts [hq _, isHomogeneous_zero σ F (d - l)]
  · symm
    have hinner : ∀ i : Fin R,
        ∑ j : Fin R, p' i * m' i j * q' j =
          if hi : i.val < rL then ∑ j : Fin rR, p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ j * q j else 0 := by
      intro i
      by_cases hi : i.val < rL
      · simp only [hi, ↓reduceDIte]
        have hterm : ∀ j : Fin R, p' i * m' i j * q' j =
            if hj : j.val < rR then p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ ⟨j.val, hj⟩ *
              q ⟨j.val, hj⟩ else 0 := by
          intro j
          simp only [p', m', q', hi, ↓reduceDIte]
          split_ifs <;> simp
        simp_rw [hterm]
        exact sum_fin_pad (le_max_right rL rR) (fun j ↦ p ⟨i.val, hi⟩ * m ⟨i.val, hi⟩ j * q j)
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [p', hi]
    simp_rw [hinner]
    exact sum_fin_pad (le_max_left rL rR) (fun i ↦ ∑ j : Fin rR, p i * m i j * q j)

/-- Local lower bound: `max(C_k(f), C_ℓ(f)) ≤ C_{k,ℓ}(f)`. -/
theorem max_oneCutComplexity_le_twoCutComplexity (k l d : ℕ) (f : MvPolynomial σ F) :
    max (oneCutComplexity k d f) (oneCutComplexity l d f) ≤ twoCutComplexity k l d f := by
  refine le_twoCutComplexity_iff.mpr fun r hw ↦ ?_
  rw [hasTwoCutWidth_iff] at hw
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, hfeq⟩ := hw
  refine max_le ?_ ?_
  · refine oneCutComplexity_le
      (hasOneCutWidth_iff.mpr ⟨hkl.trans hld, p, fun i ↦ ∑ j, m i j * q j, hp, ?_, ?_⟩)
    · intro i
      refine IsHomogeneous.sum _ _ (d - k) fun j _ ↦ ?_
      have hdeg : l - k + (d - l) = d - k := by omega
      rw [← hdeg]
      exact (hm i j).mul (hq j)
    · refine hfeq.trans (by sum_ring)
  · refine oneCutComplexity_le
      (hasOneCutWidth_iff.mpr ⟨hld, fun j ↦ ∑ i, p i * m i j, q, ?_, hq, ?_⟩)
    · intro j
      refine IsHomogeneous.sum _ _ l fun i _ ↦ ?_
      have hdeg : k + (l - k) = l := by omega
      rw [← hdeg]
      exact (hp i).mul (hm i j)
    · refine hfeq.trans (by sum_ring)

end CoreDefs

/-! ### Endpoint-subspace characterization -/

section EndpointSubspace

section SpanDefs

variable {σ F : Type*} [CommSemiring F]

/-- The subspace `P · R_{d - k}` spanned by products `p * q` with `p ∈ P` and `q ∈ R_{d - k}`. -/
def oneCutEndpointSpan (k d : ℕ) (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    {x : MvPolynomial σ F |
      ∃ p ∈ P, ∃ q : MvPolynomial.homogeneousSubmodule σ F (d - k), x = p.val * q.val}

/-- Semantic span characterization of `oneCutEndpointSpan`. -/
theorem oneCutEndpointSpan_eq_span (k d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)) :
    oneCutEndpointSpan k d P =
      Submodule.span F
        {x : MvPolynomial σ F |
          ∃ p ∈ P, ∃ q : MvPolynomial.homogeneousSubmodule σ F (d - k), x = p.val * q.val} := by
  rfl

/-- The subspace `P · R_{l - k} · Q` spanned by three-factor products `p * m * q` with
`p ∈ P`, `m ∈ R_{l - k}`, and `q ∈ Q`. -/
def twoCutEndpointSpan (k l d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
    (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    {x : MvPolynomial σ F |
      ∃ p ∈ P, ∃ m : MvPolynomial.homogeneousSubmodule σ F (l - k),
        ∃ q ∈ Q, x = p.val * m.val * q.val}

/-- Semantic span characterization of `twoCutEndpointSpan`. -/
theorem twoCutEndpointSpan_eq_span (k l d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
    (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    twoCutEndpointSpan k l d P Q =
      Submodule.span F
        {x : MvPolynomial σ F |
          ∃ p ∈ P, ∃ m : MvPolynomial.homogeneousSubmodule σ F (l - k),
            ∃ q ∈ Q, x = p.val * m.val * q.val} := by
  rfl

end SpanDefs

variable {σ F : Type*} [Field F]

/-- Expansion in a basis: if `f ∈ P · R_{d - k}` and `b` is a basis of `P`, then
`f = ∑ i, b i * q i` for some `q i ∈ R_{d - k}`. -/
theorem exists_sum_basis_mul_of_mem_oneCutEndpointSpan {ι : Type*} [Fintype ι] {k d : ℕ}
    {P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)} (b : Module.Basis ι F P)
    {f : MvPolynomial σ F} (hf : f ∈ oneCutEndpointSpan k d P) :
    ∃ q : ι → MvPolynomial σ F, (∀ i, (q i).IsHomogeneous (d - k)) ∧
      f = ∑ i, (b i : homogeneousSubmodule σ F k).val * q i := by
  refine Submodule.span_induction (p := fun x _ ↦ ∃ q : ι → MvPolynomial σ F,
      (∀ i, (q i).IsHomogeneous (d - k)) ∧ x = ∑ i, (b i : homogeneousSubmodule σ F k).val * q i)
    ?_ ?_ ?_ ?_ hf
  · rintro x ⟨p, hp, q, rfl⟩
    let c := b.repr ⟨p, hp⟩
    refine ⟨fun i ↦ c i • q.val,
      fun i ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact q.property.C_mul (c i), ?_⟩
    have hp_val : p.val = ∑ i, c i • (b i : homogeneousSubmodule σ F k).val := by
      have hp_eq : (⟨p, hp⟩ : P) = ∑ i, c i • b i := (b.sum_repr ⟨p, hp⟩).symm
      simpa [map_sum] using congrArg (fun z : P ↦ z.val.val) hp_eq
    rw [hp_val, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, mul_smul_comm]
  · exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F (d - k), by simp⟩
  · rintro x y _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
    exact ⟨fun i ↦ q₁ i + q₂ i, fun i ↦ (hq₁ i).add (hq₂ i),
      by simp [mul_add, Finset.sum_add_distrib]⟩
  · rintro a x _ ⟨q, hq, rfl⟩
    refine ⟨fun i ↦ a • q i,
      fun i ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact (hq i).C_mul a, ?_⟩
    simp [Finset.smul_sum]

/-- Every width-`r` one-cut decomposition of `f` yields a finite-dimensional subspace `P ≤ R_k`
of dimension at most `r` with `f ∈ P · R_{d - k}` (without assuming `[Finite σ]`). -/
theorem HasOneCutWidth.exists_subspace {k d r : ℕ} {f : MvPolynomial σ F}
    (h : HasOneCutWidth k d f r) :
    ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
      Module.Finite F P ∧ Module.finrank F P ≤ r ∧ f ∈ oneCutEndpointSpan k d P := by
  classical
  obtain ⟨_, p, q, hp, hq, rfl⟩ := h
  let P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
    Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
  refine ⟨P, Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _)), ?_, ?_⟩
  · exact (finrank_span_le_card _).trans (by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp))
  · refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
    exact ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨q i, hq i⟩, rfl⟩

/-- Existence of a one-cut decomposition of width `r` at a valid cut `k ≤ d` is equivalent to
membership in `P · R_{d - k}` for some subspace `P ≤ R_k` of dimension at most `r`. -/
theorem hasOneCutWidth_iff_exists_subspace [Finite σ] {k d r : ℕ} {f : MvPolynomial σ F}
    (hk : k ≤ d) :
    HasOneCutWidth k d f r ↔
      ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
        Module.finrank F P ≤ r ∧ f ∈ oneCutEndpointSpan k d P := by
  constructor
  · intro h
    obtain ⟨P, _, hdim, hf⟩ := h.exists_subspace
    exact ⟨P, hdim, hf⟩
  · rintro ⟨P, hdim, hf⟩
    have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F k)
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F P)
    let b := Module.finBasis F P
    obtain ⟨q, hq, rfl⟩ := exists_sum_basis_mul_of_mem_oneCutEndpointSpan b hf
    exact HasOneCutWidth.mono ⟨hk, _, q, fun i ↦ (b i).val.property, hq, rfl⟩ hdim

/-- `C_k(f)` equals the minimum dimension (in `ℕ∞`) of a subspace `P ≤ R_k` with
`f ∈ P · R_{d - k}` when `k ≤ d`. -/
theorem oneCutComplexity_eq_min_finrank_subspace [Finite σ] {k d : ℕ} {f : MvPolynomial σ F}
    (hk : k ≤ d) :
    oneCutComplexity k d f =
      ⨅ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (_ : f ∈ oneCutEndpointSpan k d P), (Module.finrank F P : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf₂ fun P hP ↦ ?_
    exact oneCutComplexity_le ((hasOneCutWidth_iff_exists_subspace hk).mpr ⟨P, le_rfl, hP⟩)
  · refine le_iInf₂ fun r hr ↦ ?_
    obtain ⟨P, hdim, hP⟩ := (hasOneCutWidth_iff_exists_subspace hk).mp hr
    exact iInf₂_le_of_le P hP (by exact_mod_cast hdim)

/-- Existence of a two-cut representation of width `r` at valid cuts `k ≤ l ≤ d` is equivalent to
membership in `P · R_{l - k} · Q` for subspaces `P ≤ R_k` and `Q ≤ R_{d - l}` of dimension at
most `r`. -/
theorem hasTwoCutWidth_iff_exists_subspaces [Finite σ] {k l d r : ℕ} {f : MvPolynomial σ F}
    (hkl : k ≤ l) (hld : l ≤ d) :
    HasTwoCutWidth k l d f r ↔
      ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
        max (Module.finrank F P) (Module.finrank F Q) ≤ r ∧
        f ∈ twoCutEndpointSpan k l d P Q := by
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F k)
  have := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ F (d - l))
  constructor
  · intro h
    rw [hasTwoCutWidth_iff] at h
    rcases h with ⟨_, _, p, m, q, hp, hm, hq, rfl⟩
    let P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
      Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
    let Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l)) :=
      Submodule.span F (Set.range fun j : Fin r ↦ (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l)))
    refine ⟨P, Q, max_le ?_ ?_, ?_⟩
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_
      exact ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨m i j, hm i j⟩,
        ⟨q j, hq j⟩, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  · rintro ⟨P, Q, hdim, hf⟩
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Finite.of_injective Q.subtype Subtype.val_injective
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F P)
    have := Module.Free.of_basis (Module.Basis.ofVectorSpace F Q)
    let bP := Module.finBasis F P
    let bQ := Module.finBasis F Q
    set rP := Module.finrank F P
    set rQ := Module.finrank F Q
    have hrect : ∃ m : Fin rP → Fin rQ → MvPolynomial σ F,
        (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
        f = ∑ i, ∑ j, (bP i : homogeneousSubmodule σ F k).val * m i j *
          (bQ j : homogeneousSubmodule σ F (d - l)).val := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro x ⟨p, hp, m₀, q, hq, rfl⟩
        let cP := bP.repr ⟨p, hp⟩
        let cQ := bQ.repr ⟨q, hq⟩
        refine ⟨fun i j ↦ (cP i * cQ j) • m₀.val,
          fun i j ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact m₀.property.C_mul _, ?_⟩
        have hp_val : p.val = ∑ i, cP i • (bP i : homogeneousSubmodule σ F k).val := by
          have h1 : (⟨p, hp⟩ : P) = ∑ i, cP i • bP i := (bP.sum_repr ⟨p, hp⟩).symm
          have h2 := congrArg ((homogeneousSubmodule σ F k).subtype.comp P.subtype) h1
          simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul]
            using h2
        have hq_val : q.val = ∑ j, cQ j • (bQ j : homogeneousSubmodule σ F (d - l)).val := by
          have h1 : (⟨q, hq⟩ : Q) = ∑ j, cQ j • bQ j := (bQ.sum_repr ⟨q, hq⟩).symm
          have h2 := congrArg ((homogeneousSubmodule σ F (d - l)).subtype.comp Q.subtype) h1
          simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul]
            using h2
        sum_ring [hp_val, hq_val, Algebra.smul_def, map_mul]
      · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ isHomogeneous_zero σ F (l - k), by simp⟩
      · rintro x y _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        refine ⟨fun i j ↦ m₁ i j + m₂ i j, fun i j ↦ (hm₁ i j).add (hm₂ i j), ?_⟩
        sum_ring
      · rintro a x _ ⟨m₁, hm₁, rfl⟩
        refine ⟨fun i j ↦ a • m₁ i j,
          fun i j ↦ by dsimp only; rw [← MvPolynomial.C_mul']; exact (hm₁ i j).C_mul a, ?_⟩
        sum_ring [Algebra.smul_def]
    obtain ⟨m, hm, rfl⟩ := hrect
    exact (hasTwoCutWidth_of_rect hkl hld
      (fun i ↦ (bP i : homogeneousSubmodule σ F k).val) m
      (fun j ↦ (bQ j : homogeneousSubmodule σ F (d - l)).val)
      (fun i ↦ (bP i).val.property) hm (fun j ↦ (bQ j).val.property)).mono hdim

/-- `C_{k,ℓ}(f)` equals the minimum (in `ℕ∞`) of `max(dim P, dim Q)` over subspaces `P ≤ R_k` and
`Q ≤ R_{d - ℓ}` with `f ∈ P · R_{ℓ - k} · Q` when `k ≤ ℓ ≤ d`. -/
theorem twoCutComplexity_eq_min_max_finrank_subspace [Finite σ] {k l d : ℕ}
    {f : MvPolynomial σ F} (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f =
      ⨅ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l)))
        (_ : f ∈ twoCutEndpointSpan k l d P Q),
        (max (Module.finrank F P) (Module.finrank F Q) : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf fun P ↦ le_iInf₂ fun Q hPQ ↦ ?_
    exact twoCutComplexity_le
      ((hasTwoCutWidth_iff_exists_subspaces hkl hld).mpr ⟨P, Q, le_rfl, hPQ⟩)
  · refine le_iInf₂ fun r hr ↦ ?_
    obtain ⟨P, Q, hdim, hPQ⟩ := (hasTwoCutWidth_iff_exists_subspaces hkl hld).mp hr
    exact (iInf_le _ P).trans (iInf₂_le_of_le Q hPQ
      (max_le (ENat.natCast_le_natCast.mpr ((le_max_left _ _).trans hdim))
        (ENat.natCast_le_natCast.mpr ((le_max_right _ _).trans hdim))))

end EndpointSubspace

/-! ### Homogeneous ABPs and three-factor product rank -/

section ABPAndProductRank

/-- A homogeneous layered single-source/single-sink algebraic branching program (ABP) of degree
`d` over variables `σ` and semiring `F`. -/
structure HomogeneousABP (F : Type*) [CommSemiring F] (σ : Type*) (d : ℕ) where
  /-- Number of vertices in layer `k`. -/
  width : ℕ → ℕ
  /-- Single source at layer `0`. -/
  width_zero : width 0 = 1
  /-- Single sink at layer `d`. -/
  width_deg : width d = 1
  /-- Linear edge weights from layer `k` to layer `k + 1`. -/
  weight : (k : ℕ) → σ → Matrix (Fin (width k)) (Fin (width (k + 1))) F

namespace HomogeneousABP

variable {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ} (A : HomogeneousABP F σ d)

/-- The homogeneous linear form labelling the edge from layer `k` vertex `i` to layer `k + 1`
vertex `j`. -/
def edge (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) : MvPolynomial σ F :=
  ∑ x : σ, C (A.weight k x i j) * X x

/-- Expansion of `HomogeneousABP.edge` into a linear combination of variables. -/
theorem edge_eq (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    A.edge k i j = ∑ x : σ, C (A.weight k x i j) * X x := by
  rfl

/-- Every edge label of a homogeneous ABP is homogeneous of degree `1`. -/
theorem isHomogeneous_edge (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    (A.edge k i j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun x _ ↦ isHomogeneous_C_mul_X _ x

/-- Sum over all length-`m` paths from vertex `i` of layer `a` to vertex `j` of layer `a + m`. -/
def pathPoly (a : ℕ) : (m : ℕ) → Fin (A.width a) → Fin (A.width (a + m)) → MvPolynomial σ F
  | 0, i, j => if i = j then 1 else 0
  | m + 1, i, j => ∑ u : Fin (A.width (a + m)), pathPoly a m i u * A.edge (a + m) u j

/-- Length-zero paths evaluate to the Kronecker delta on layer `a`. -/
@[simp]
theorem pathPoly_zero (a : ℕ) (i j : Fin (A.width a)) :
    A.pathPoly a 0 i j = if i = j then 1 else 0 := by
  rfl

/-- Recurrence for `pathPoly` across one additional layer. -/
theorem pathPoly_succ (a m : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + (m + 1)))) :
    A.pathPoly a (m + 1) i j =
      ∑ u : Fin (A.width (a + m)), A.pathPoly a m i u * A.edge (a + m) u j := by
  rfl

/-- `pathPoly a m i j` is homogeneous of degree `m`. -/
theorem isHomogeneous_pathPoly (a m : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + m))) :
    (A.pathPoly a m i j).IsHomogeneous m := by
  induction m with
  | zero =>
    simp only [pathPoly_zero]
    split_ifs
    · exact isHomogeneous_one σ F
    · exact isHomogeneous_zero σ F 0
  | succ m ih =>
    simp only [pathPoly_succ]
    refine IsHomogeneous.sum _ _ (m + 1) fun u _ ↦ (ih u).mul (A.isHomogeneous_edge (a + m) u j)

private lemma pathPoly_congr {a a' m m' : ℕ} (ha : a = a') (hm : m = m')
    (i : Fin (A.width a)) (j : Fin (A.width (a + m))) :
    A.pathPoly a m i j =
      A.pathPoly a' m' (Fin.cast (congrArg A.width ha) i)
        (Fin.cast (congrArg A.width (by omega)) j) := by
  subst ha; subst hm; rfl

/-- Path concatenation across an intermediate layer. -/
theorem pathPoly_add (a m n : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + (m + n)))) :
    A.pathPoly a (m + n) i j =
      ∑ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
          A.pathPoly (a + m) n u (Fin.cast (congrArg A.width (Nat.add_assoc a m n).symm) j) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, pathPoly_zero]
    symm
    let j' : Fin (A.width (a + m)) :=
      Fin.cast (congrArg A.width (Nat.add_assoc a m 0).symm) j
    have hj : Fin.cast (congrArg A.width (Nat.add_assoc a m 0).symm) j = j' := rfl
    rw [Finset.sum_eq_single j']
    · simp only [hj, ↓reduceIte, mul_one]; rfl
    · intro u _ hu; rw [hj]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    simp only [Nat.add_succ, pathPoly_succ]
    have h1 : ∀ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
            ∑ v : Fin (A.width (a + m + n)),
              A.pathPoly (a + m) n u v *
                A.edge (a + m + n) v
                  (Fin.cast (congrArg A.width (by omega : a + (m + n) + 1 = a + m + n + 1)) j) =
          ∑ v : Fin (A.width (a + m + n)),
            (A.pathPoly a m i u * A.pathPoly (a + m) n u v) *
              A.edge (a + m + n) v
                (Fin.cast (congrArg A.width (by omega : a + (m + n) + 1 = a + m + n + 1)) j) := by
      intro u
      sum_ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have heq : a + (m + n) = a + m + n := (Nat.add_assoc a m n).symm
    refine Fintype.sum_equiv (finCongr (congrArg A.width heq)) _ _ fun v ↦ ?_
    change A.pathPoly a (m + n) i v * A.edge (a + (m + n)) v j = _
    rw [ih v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine congrArg₂ (· * ·)
      (congrArg₂ (· * ·) rfl (congrArg (A.pathPoly (a + m) n u) (Fin.ext rfl))) ?_
    have hed : ∀ {p q : ℕ} (hpq : p = q) (x : Fin (A.width p)) (y : Fin (A.width (p + 1))),
        A.edge p x y = A.edge q (Fin.cast (congrArg A.width hpq) x)
          (Fin.cast (congrArg A.width (by omega)) y) := by
      intro p q hpq x y; subst hpq; rfl
    simpa using hed heq v j

/-- The polynomial computed by a homogeneous ABP. -/
def polynomial : MvPolynomial σ F :=
  ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
    A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j)

/-- Expansion of `HomogeneousABP.polynomial` as a sum over source-to-sink paths. -/
theorem polynomial_eq :
    A.polynomial =
      ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
        A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) := by
  rfl

/-- The computed polynomial is homogeneous of degree `d`. -/
theorem isHomogeneous_polynomial : A.polynomial.IsHomogeneous d :=
  IsHomogeneous.sum _ _ d fun i _ ↦
    IsHomogeneous.sum _ _ d fun _ _ ↦ A.isHomogeneous_pathPoly 0 d i _

/-- Internal layer width `max_{1 ≤ k ≤ d - 1} width k` of a homogeneous ABP. -/
def internalWidth : ℕ :=
  (Finset.Ioo 0 d).sup A.width

omit [Fintype σ] in
/-- Expansion of `HomogeneousABP.internalWidth` as the supremum of internal layer widths. -/
theorem internalWidth_eq : A.internalWidth = (Finset.Ioo 0 d).sup A.width := by
  rfl

omit [Fintype σ] in
/-- Every internal layer width `k` (`0 < k < d`) is bounded by `A.internalWidth`. -/
theorem width_le_internalWidth {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    A.width k ≤ A.internalWidth :=
  Finset.le_sup (f := A.width) (Finset.mem_Ioo.mpr ⟨hk0, hkd⟩)

end HomogeneousABP

/-- Minimum internal width (in `ℕ∞`) of a homogeneous degree-`d` ABP computing `f`, or `⊤` if no
homogeneous degree-`d` ABP computes `f`. -/
def minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ] (d : ℕ)
    (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (A : HomogeneousABP F σ d) (_ : A.polynomial = f), (A.internalWidth : ℕ∞)

/-- Any homogeneous degree-`d` ABP computing `f` upper-bounds `minABPWidth d f`. -/
theorem minABPWidth_le {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} (A : HomogeneousABP F σ d) (hA : A.polynomial = f) :
    minABPWidth d f ≤ A.internalWidth :=
  iInf₂_le A hA

/-- `n ≤ minABPWidth d f` holds iff every homogeneous degree-`d` ABP computing `f` has internal
width at least `n`. -/
theorem le_minABPWidth_iff {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ minABPWidth d f ↔ ∀ A : HomogeneousABP F σ d, A.polynomial = f → n ≤ A.internalWidth :=
  le_iInf₂_iff

/-- `minABPWidth d f` is finite iff some homogeneous degree-`d` ABP computes `f`. -/
theorem minABPWidth_ne_top_iff {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} :
    minABPWidth d f ≠ ⊤ ↔ ∃ A : HomogeneousABP F σ d, A.polynomial = f := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.mp h
    have hle : minABPWidth d f ≤ w := hw.symm.le
    rw [minABPWidth, ENat.iInf_le_natCast_iff] at hle
    obtain ⟨A, hA⟩ := hle
    rw [ENat.iInf_le_natCast_iff] at hA
    exact ⟨A, hA.1⟩
  · rintro ⟨A, hA⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top A.internalWidth) (minABPWidth_le A hA)

/-- Every homogeneous ABP `A` of degree `d` satisfies
`C_{k,ℓ}(A.polynomial) ≤ max (A.width k) (A.width ℓ)` for `k ≤ ℓ ≤ d`. -/
theorem twoCutComplexity_le_max_abp_layer_widths {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d) (A : HomogeneousABP F σ d) :
    twoCutComplexity k l d A.polynomial ≤ (max (A.width k) (A.width l) : ℕ) := by
  have hk_add : k + (l - k) = l := by omega
  have hl_add : l + (d - l) = d := by omega
  let p : Fin (A.width k) → MvPolynomial σ F := fun u ↦
    ∑ i : Fin (A.width 0), A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u)
  let m : Fin (A.width k) → Fin (A.width l) → MvPolynomial σ F := fun u v ↦
    A.pathPoly k (l - k) u (Fin.cast (congrArg A.width hk_add.symm) v)
  let q : Fin (A.width l) → MvPolynomial σ F := fun v ↦
    ∑ j : Fin (A.width d), A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j)
  have hp : ∀ u, (p u).IsHomogeneous k := fun u ↦
    IsHomogeneous.sum _ _ k fun i _ ↦ A.isHomogeneous_pathPoly 0 k i _
  have hm : ∀ u v, (m u v).IsHomogeneous (l - k) := fun u v ↦
    A.isHomogeneous_pathPoly k (l - k) u _
  have hq : ∀ v, (q v).IsHomogeneous (d - l) := fun v ↦
    IsHomogeneous.sum _ _ (d - l) fun j _ ↦ A.isHomogeneous_pathPoly l (d - l) v _
  have hpoly : A.polynomial = ∑ u, ∑ v, p u * m u v * q v := by
    have hsplit : ∀ (i : Fin (A.width 0)) (j : Fin (A.width d)),
        A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) =
          ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) *
              A.pathPoly k (l - k) u (Fin.cast (congrArg A.width hk_add.symm) v) *
              A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j) := by
      intro i j
      have h1 : d = k + ((l - k) + (d - l)) := by omega
      have hstep1 := A.pathPoly_add 0 k ((l - k) + (d - l)) i
        (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j)
      have hlhs : A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) =
          A.pathPoly 0 (k + ((l - k) + (d - l))) i
            (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j) := by
        simpa using A.pathPoly_congr rfl h1 i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j)
      rw [hlhs, hstep1]
      have h2 : ∀ u : Fin (A.width (0 + k)),
          A.pathPoly (0 + k) ((l - k) + (d - l)) u
              (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j) =
            ∑ v : Fin (A.width (0 + k + (l - k))),
              A.pathPoly (0 + k) (l - k) u v *
                A.pathPoly (0 + k + (l - k)) (d - l) v
                  (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k) + (d - l))) j) := by
        intro u
        exact A.pathPoly_add (0 + k) (l - k) (d - l) u
          (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j)
      refine (Fintype.sum_equiv (finCongr (congrArg A.width (Nat.zero_add k))) _ _ fun u ↦ ?_)
      have h2' := h2 u
      have hcast_eq :
          Fin.cast (congrArg A.width (Nat.add_assoc 0 k (l - k + (d - l))).symm)
            (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j) =
          Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j := by
        ext; rfl
      rw [hcast_eq, h2', Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr (congrArg A.width (by omega : 0 + k + (l - k) = l)))
        _ _ fun v ↦ ?_
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · exact congrArg (A.pathPoly 0 k i) (Fin.ext rfl)
      · simpa using A.pathPoly_congr (Nat.zero_add k) rfl u v
      · simpa using A.pathPoly_congr (by omega : 0 + k + (l - k) = l) rfl v
          (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k) + (d - l))) j)
    rw [HomogeneousABP.polynomial_eq]
    simp_rw [hsplit]
    sum_ring [p, q]
  rw [hpoly]
  exact twoCutComplexity_le (hasTwoCutWidth_of_rect hkl hld p m q hp hm hq)

/-- Two-cut coherence width lower-bounds minimum homogeneous ABP width when `0 < k ≤ ℓ < d`. -/
theorem twoCutComplexity_le_minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hk0 : 0 < k) (hkl : k ≤ l) (hld : l < d) (f : MvPolynomial σ F) :
    twoCutComplexity k l d f ≤ minABPWidth d f := by
  refine le_minABPWidth_iff.mpr fun A hA ↦ ?_
  subst hA
  refine (twoCutComplexity_le_max_abp_layer_widths hkl hld.le A).trans ?_
  exact_mod_cast max_le (A.width_le_internalWidth hk0 (hkl.trans_lt hld))
    (A.width_le_internalWidth (hk0.trans_le hkl) hld)

/-- Existence of a three-factor product decomposition `f = ∑_{i=1}^s p_i m_i q_i` of degree
profile `(k, l - k, d - l)` with `k ≤ l ≤ d`. -/
def HasThreeFactorWidth {σ F : Type*} [CommSemiring F] (k l d : ℕ) (f : MvPolynomial σ F)
    (s : ℕ) : Prop :=
  k ≤ l ∧ l ≤ d ∧
    ∃ (p m q : Fin s → MvPolynomial σ F),
      (∀ i, (p i).IsHomogeneous k) ∧
      (∀ i, (m i).IsHomogeneous (l - k)) ∧
      (∀ i, (q i).IsHomogeneous (d - l)) ∧
      f = ∑ i, p i * m i * q i

/-- Characterization of `HasThreeFactorWidth`. -/
theorem hasThreeFactorWidth_iff {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} :
    HasThreeFactorWidth k l d f s ↔
      k ≤ l ∧ l ≤ d ∧
        ∃ (p m q : Fin s → MvPolynomial σ F),
          (∀ i, (p i).IsHomogeneous k) ∧
          (∀ i, (m i).IsHomogeneous (l - k)) ∧
          (∀ i, (q i).IsHomogeneous (d - l)) ∧
          f = ∑ i, p i * m i * q i :=
  Iff.rfl

/-- The three-factor product rank in `ℕ∞` for degree profile `(k, l - k, d - l)`, or `⊤` if no
three-factor decomposition exists. -/
def threeFactorProductRank {σ F : Type*} [CommSemiring F] (k l d : ℕ)
    (f : MvPolynomial σ F) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : HasThreeFactorWidth k l d f s), (s : ℕ∞)

/-- `HasThreeFactorWidth k l d f s` implies `threeFactorProductRank k l d f ≤ s`. -/
theorem threeFactorProductRank_le {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} (h : HasThreeFactorWidth k l d f s) :
    threeFactorProductRank k l d f ≤ s :=
  iInf₂_le s h

/-- `n ≤ threeFactorProductRank k l d f` holds iff every three-factor decomposition of `f` has
width at least `n`. -/
theorem le_threeFactorProductRank_iff {σ F : Type*} [CommSemiring F] {k l d : ℕ}
    {f : MvPolynomial σ F} {n : ℕ∞} :
    n ≤ threeFactorProductRank k l d f ↔ ∀ s, HasThreeFactorWidth k l d f s → n ≤ s :=
  le_iInf₂_iff

/-- A three-factor product decomposition of width `s` is a two-cut representation of width `s`
with diagonal middle matrix. -/
theorem HasThreeFactorWidth.hasTwoCutWidth {σ F : Type*} [CommSemiring F] {k l d s : ℕ}
    {f : MvPolynomial σ F} (h : HasThreeFactorWidth k l d f s) : HasTwoCutWidth k l d f s := by
  classical
  obtain ⟨hkl, hld, p, m, q, hp, hm, hq, rfl⟩ := h
  refine ⟨hkl, hld, p, fun i j ↦ if i = j then m i else 0, q, hp, fun i j ↦ ?_, hq, by simp⟩
  dsimp only
  split_ifs
  exacts [hm i, isHomogeneous_zero σ F (l - k)]

/-- If `f = ∑ j, G j * Q j` where `k ≤ l ≤ d`, `G j` has a `(k, l - k)` one-cut decomposition of
width `r j`, and `Q j ∈ R_{d - l}`, then `f` has a three-factor decomposition of width
`∑ j, r j`. -/
theorem HasThreeFactorWidth.sum_mul {σ F ι : Type*} [CommSemiring F] [Fintype ι] {k l d : ℕ}
    (hkl : k ≤ l) (hld : l ≤ d)
    {G Q : ι → MvPolynomial σ F} {r : ι → ℕ} (hG : ∀ j, HasOneCutWidth k l (G j) (r j))
    (hQ : ∀ j, (Q j).IsHomogeneous (d - l)) :
    HasThreeFactorWidth k l d (∑ j, G j * Q j) (∑ j, r j) := by
  simp only [hasOneCutWidth_iff] at hG
  choose _ p m hp hm hGeq using hG
  let e : Fin (∑ j, r j) ≃ Σ j, Fin (r j) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨hkl, hld, fun x ↦ p (e x).1 (e x).2, fun x ↦ m (e x).1 (e x).2, fun x ↦ Q (e x).1,
    fun _ ↦ hp _ _, fun _ ↦ hm _ _, fun _ ↦ hQ _, ?_⟩
  rw [Fintype.sum_equiv e _ (fun x ↦ p x.1 x.2 * m x.1 x.2 * Q x.1) fun _ ↦ rfl,
    Fintype.sum_sigma]
  simp [hGeq, Finset.sum_mul]

/-- Quadratic comparison between two-cut width and three-factor product rank:
`C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2`. -/
theorem twoCutComplexity_le_threeFactorProductRank_le_sq {σ F : Type*} [CommSemiring F]
    (k l d : ℕ) (f : MvPolynomial σ F) :
    twoCutComplexity k l d f ≤ threeFactorProductRank k l d f ∧
      threeFactorProductRank k l d f ≤ (twoCutComplexity k l d f) ^ 2 := by
  classical
  refine ⟨le_threeFactorProductRank_iff.mpr fun s hs ↦ twoCutComplexity_le hs.hasTwoCutWidth, ?_⟩
  cases hr : twoCutComplexity k l d f with
  | top =>
    simp [sq]
  | coe r =>
    have h : HasTwoCutWidth k l d f r := twoCutComplexity_le_iff.mp hr.le
    rw [hasTwoCutWidth_iff] at h
    obtain ⟨hkl, hld, p, m, q, hp, hm, hq, hfeq⟩ := h
    let e : Fin r × Fin r ≃ Fin (r ^ 2) := Fintype.equivFinOfCardEq (by simp [pow_two])
    have hsq : HasThreeFactorWidth k l d f (r ^ 2) := by
      refine ⟨hkl, hld, fun t ↦ p (e.symm t).1, fun t ↦ m (e.symm t).1 (e.symm t).2,
        fun t ↦ q (e.symm t).2, fun t ↦ hp _, fun t ↦ hm _ _, fun t ↦ hq _, ?_⟩
      rw [hfeq]
      calc
        ∑ i : Fin r, ∑ j : Fin r, p i * m i j * q j
          = ∑ x : Fin r × Fin r, p x.1 * m x.1 x.2 * q x.2 :=
            (Fintype.sum_prod_type (fun x : Fin r × Fin r ↦ p x.1 * m x.1 x.2 * q x.2)).symm
        _ = ∑ t : Fin (r ^ 2), p (e.symm t).1 * m (e.symm t).1 (e.symm t).2 * q (e.symm t).2 :=
            (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
    exact_mod_cast threeFactorProductRank_le hsq

/-- `threeFactorProductRank k l d f` is finite iff `k ≤ l ≤ d` and `f` is homogeneous of
degree `d`. -/
theorem threeFactorProductRank_ne_top_iff {σ F : Type*} [CommSemiring F]
    {k l d : ℕ} {f : MvPolynomial σ F} :
    threeFactorProductRank k l d f ≠ ⊤ ↔ k ≤ l ∧ l ≤ d ∧ f.IsHomogeneous d := by
  obtain ⟨h1, h2⟩ := twoCutComplexity_le_threeFactorProductRank_le_sq k l d f
  rw [← twoCutComplexity_ne_top_iff]
  constructor
  · exact fun h ↦ ne_top_of_le_ne_top h h1
  · intro h
    refine ne_top_of_le_ne_top ?_ h2
    rw [sq]
    exact WithTop.mul_ne_top h h

end ABPAndProductRank

end Cslib.Circuits.Arithmetic
