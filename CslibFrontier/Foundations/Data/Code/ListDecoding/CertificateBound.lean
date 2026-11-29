/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate and Affine-Subspace List-Size Bounds for Linear Codes

This module develops general combinatorial and probabilistic list-size upper bounds for linear codes
whose decoding balls are contained in low-dimensional affine subspaces, together with an affine
flag-partition lemma for finite point sets in vector spaces.

Given a linear code `C ≤ (ι → β)` over a field `F` with relative minimum distance at least `δ ≤ 1`,
a received word `y : ι → β`, and an affine subspace `A ⊆ C` of dimension at most `r` containing all
codewords within relative Hamming distance strictly less than `δ - ε` from `y`:

* Sampling `r` coordinates uniformly at random and stopping at the shortest prefix forming a
  certificate (`minimalCertPrefix`) produces a minimal certificate of length at most `r` for each
  nearby codeword `f` with probability at least `ε ^ r` (`certificate_subprob_of_finrank_le`,
  `certificate_pmf_of_finrank_le`).
* Since distinct codewords have disjoint minimal-certificate events, the list size is bounded by
  `(1 / ε) ^ r` (`finset_card_le_of_affineSubspace_finrank_le`,
  `encard_inter_openHammingBall_le_of_finrank_le`, `ncard_inter_openHammingBall_le_of_finrank_le`),
  yielding combinatorial list-decodability `Cslib.Code.IsListDecodable` for every radius
  `ρ < δ - ε` (`isListDecodable_of_forall_affineSubspace_finrank_le`).
* For a one-dimensional affine line `A ⊆ C` and any positive integer `t`, double-counting coordinate
  agreements bounds the number of codewords in `A` at relative Hamming distance strictly less than
  `(t / (t + 1)) * δ` by at most `t` (`encard_affine_line_inter_openHammingBall_le`,
  `isListDecodable_affine_line`).
* Every finite set `S` of at least two vectors in an `r`-dimensional affine span admits a partition
  into `r + 1` nonempty subsets such that any cross-section of representatives whose pairwise
  differences lie in a linear subspace `M` has cardinality at most `dim M + 1`
  (`exists_affine_flag_partition`).

## Main definitions

* `Cslib.Code.openHammingBall`: open fractional Hamming ball around a received word.
* `Cslib.Code.restrictedAffineSubspace`, `Cslib.Code.restrictedAtCoord`: affine subspaces obtained
  by fixing coordinates to match a received word.
* `Cslib.Code.IsCertificateFor`, `Cslib.Code.IsCertificate`, `Cslib.Code.IsMinimalCertificate`:
  coordinate certificates and minimal certificates relative to an affine subspace and received word.
* `Cslib.Code.minimalCertPrefix`: shortest certificate prefix extracted from a coordinate tuple.

## Main results

* `Cslib.Code.certificate_subprob_of_finrank_le`, `Cslib.Code.certificate_pmf_of_finrank_le`:
  sub-probability and probability distributions on minimal certificates with mass at least `ε ^ r`
  per nearby codeword.
* `Cslib.Code.finset_card_le_of_affineSubspace_finrank_le`,
  `Cslib.Code.encard_inter_openHammingBall_le_of_finrank_le`,
  `Cslib.Code.ncard_inter_openHammingBall_le_of_finrank_le`,
  `Cslib.Code.isListDecodable_of_forall_affineSubspace_finrank_le`: `(1 / ε) ^ r` list-size bounds
  for linear codes with low-dimensional affine list containment.
* `Cslib.Code.encard_affine_line_inter_openHammingBall_le`,
  `Cslib.Code.isListDecodable_affine_line`:
  tight list-size bound `t` on one-dimensional affine subspaces at radius `(t / (t + 1)) * δ`.
* `Cslib.Code.exists_affine_flag_partition`: affine flag partition with cross-section independence.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Cslib.Code

/-! ### 1. Open fractional Hamming balls and coordinate-restricted affine subspaces -/

section BasicDefs

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

/-- The open fractional Hamming ball around `y : ι → β` of relative radius `ρ`:
all words `f : ι → β` with `hammingDist f y < ρ * |ι|`. -/
def openHammingBall (y : ι → β) (ρ : ℝ) : Set (ι → β) :=
  {f : ι → β | (hammingDist f y : ℝ) < ρ * (Fintype.card ι : ℝ)}

/-- Membership characterization for `openHammingBall`. -/
theorem mem_openHammingBall {y f : ι → β} {ρ : ℝ} :
    f ∈ openHammingBall y ρ ↔ (hammingDist f y : ℝ) < ρ * (Fintype.card ι : ℝ) :=
  Iff.rfl

/-- Monotonicity of `openHammingBall` in the radius. -/
theorem openHammingBall_mono {y : ι → β} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    openHammingBall y ρ₁ ⊆ openHammingBall y ρ₂ := fun _ hf ↦
  lt_of_lt_of_le hf (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))

/-- If `f ∈ openHammingBall y ρ`, then `f` agrees with `y` on strictly more than
`(1 - ρ) * |ι|` coordinates. -/
theorem card_agree_gt_of_mem_openHammingBall {y f : ι → β} {ρ : ℝ}
    (hf : f ∈ openHammingBall y ρ) :
    (1 - ρ) * (Fintype.card ι : ℝ) <
      ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) := by
  have hpart :
      (Finset.univ.filter fun i : ι ↦ f i = y i).card + hammingDist f y = Fintype.card ι := by
    simpa [hammingDist] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i : ι ↦ f i = y i)
  have hpartR :
      ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) + (hammingDist f y : ℝ) =
        (Fintype.card ι : ℝ) := by
    exact_mod_cast hpart
  have hlt := mem_openHammingBall.mp hf
  linarith

end BasicDefs

section RestrictedAffine

variable {F ι β : Type*} [Field F] [AddCommGroup β] [Module F β]

/-- The affine subspace `A|_S = {f ∈ A | ∀ i ∈ S, f i = y i}` obtained by constraining an affine
subspace `A` to agree with `y` on all coordinates in `S`. -/
def restrictedAffineSubspace (A : AffineSubspace F (ι → β)) (y : ι → β) (S : Set ι) :
    AffineSubspace F (ι → β) :=
  A ⊓ AffineSubspace.mk' y (⨅ i ∈ S, LinearMap.ker (LinearMap.proj (R := F) i))

/-- Membership characterization for `restrictedAffineSubspace`. -/
@[simp]
theorem mem_restrictedAffineSubspace {A : AffineSubspace F (ι → β)} {y : ι → β} {S : Set ι}
    {f : ι → β} :
    f ∈ restrictedAffineSubspace A y S ↔ f ∈ A ∧ ∀ i ∈ S, f i = y i := by
  simp only [restrictedAffineSubspace, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk',
    vsub_eq_sub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply,
    sub_eq_zero]

/-- Restricting on the empty set leaves `A` unchanged. -/
theorem restrictedAffineSubspace_empty (A : AffineSubspace F (ι → β)) (y : ι → β) :
    (restrictedAffineSubspace A y ∅ : Set (ι → β)) = (A : Set (ι → β)) := by
  ext f
  simp

/-- The single-coordinate restriction `A_i = {f ∈ A | f i = y i}`. -/
def restrictedAtCoord (A : AffineSubspace F (ι → β)) (y : ι → β) (i : ι) :
    AffineSubspace F (ι → β) :=
  restrictedAffineSubspace A y {i}

/-- Membership characterization for `restrictedAtCoord`. -/
@[simp]
theorem mem_restrictedAtCoord {A : AffineSubspace F (ι → β)} {y : ι → β} {i : ι} {f : ι → β} :
    f ∈ restrictedAtCoord A y i ↔ f ∈ A ∧ f i = y i := by
  simp [restrictedAtCoord]

/-- Direction bound for a single-coordinate restriction:
`(restrictedAtCoord A y i).direction ≤ A.direction ⊓ ker (eval i)`. -/
theorem direction_restrictedAtCoord_le (A : AffineSubspace F (ι → β)) (y : ι → β) (i : ι) :
    (restrictedAtCoord A y i).direction ≤
      A.direction ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ι ↦ β) i) := by
  rcases Set.eq_empty_or_nonempty (restrictedAtCoord A y i : Set (ι → β)) with hempty | ⟨f₀, hf₀⟩
  · have hbot : restrictedAtCoord A y i = ⊥ := by
      ext f
      simp [← SetLike.mem_coe, hempty]
    rw [hbot, AffineSubspace.direction_bot]
    exact bot_le
  · intro v hv
    have hf₀A : f₀ ∈ A := (mem_restrictedAtCoord.mp hf₀).1
    have hf₀i : f₀ i = y i := (mem_restrictedAtCoord.mp hf₀).2
    have hv' : v +ᵥ f₀ ∈ restrictedAtCoord A y i :=
      AffineSubspace.vadd_mem_of_mem_direction hv hf₀
    have hvA : v +ᵥ f₀ ∈ A := (mem_restrictedAtCoord.mp hv').1
    have hvi : (v +ᵥ f₀) i = y i := (mem_restrictedAtCoord.mp hv').2
    refine ⟨by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hvA hf₀A, ?_⟩
    change v i = 0
    simp only [vadd_eq_add, Pi.add_apply] at hvi
    have hadd : v i + y i = y i := hf₀i ▸ hvi
    exact add_eq_right.mp hadd

/-- A list of coordinates `c : List ι` is a **certificate for `f`** in `A` with respect to `y`
if constraining `A` to agree with `y` on `c` isolates the singleton `{f}`. -/
def IsCertificateFor (A : AffineSubspace F (ι → β)) (y f : ι → β) (c : List ι) : Prop :=
  (restrictedAffineSubspace A y {i | i ∈ c} : Set (ι → β)) = {f}

/-- Unfolding equivalence for `IsCertificateFor`. -/
theorem isCertificateFor_iff {A : AffineSubspace F (ι → β)} {y f : ι → β} {c : List ι} :
    IsCertificateFor A y f c ↔
      (restrictedAffineSubspace A y {i | i ∈ c} : Set (ι → β)) = {f} :=
  Iff.rfl

/-- If `c` is a certificate for `f`, then `f ∈ A` and `f` agrees with `y` on every coordinate
in `c`. -/
theorem IsCertificateFor.mem_and_agree {A : AffineSubspace F (ι → β)} {y f : ι → β} {c : List ι}
    (h : IsCertificateFor A y f c) :
    f ∈ A ∧ ∀ i ∈ c, f i = y i := by
  have hmem : f ∈ (restrictedAffineSubspace A y {i | i ∈ c} : Set (ι → β)) := by
    rw [isCertificateFor_iff.mp h]
    exact Set.mem_singleton f
  exact mem_restrictedAffineSubspace.mp hmem

/-- A certificate uniquely determines its certified codeword. -/
theorem IsCertificateFor.unique {A : AffineSubspace F (ι → β)} {y f₁ f₂ : ι → β} {c : List ι}
    (h₁ : IsCertificateFor A y f₁ c) (h₂ : IsCertificateFor A y f₂ c) :
    f₁ = f₂ :=
  Set.singleton_eq_singleton_iff.mp ((isCertificateFor_iff.mp h₁).symm.trans
    (isCertificateFor_iff.mp h₂))

/-- A list `c : List ι` is a **certificate** for `(A, y)` if it is a certificate for some
`f : ι → β`. -/
def IsCertificate (A : AffineSubspace F (ι → β)) (y : ι → β) (c : List ι) : Prop :=
  ∃ f : ι → β, IsCertificateFor A y f c

/-- Unfolding equivalence for `IsCertificate`. -/
theorem isCertificate_iff {A : AffineSubspace F (ι → β)} {y : ι → β} {c : List ι} :
    IsCertificate A y c ↔ ∃ f : ι → β, IsCertificateFor A y f c :=
  Iff.rfl

/-- A list `c : List ι` is a **minimal certificate** for `(A, y)` if it is a certificate and no
strict prefix `c.take a` (`a < c.length`) is a certificate. -/
def IsMinimalCertificate (A : AffineSubspace F (ι → β)) (y : ι → β) (c : List ι) : Prop :=
  IsCertificate A y c ∧ ∀ a < c.length, ¬ IsCertificate A y (c.take a)

/-- Unfolding equivalence for `IsMinimalCertificate`. -/
theorem isMinimalCertificate_iff {A : AffineSubspace F (ι → β)} {y : ι → β} {c : List ι} :
    IsMinimalCertificate A y c ↔
      IsCertificate A y c ∧ ∀ a < c.length, ¬ IsCertificate A y (c.take a) :=
  Iff.rfl

/-- Given a tuple `seq : Fin r → ι` of coordinates, selects `some ((List.ofFn seq).take a₀)` where
`a₀ ≤ r` is the smallest prefix length forming a certificate for `(A, y)`, or `none` if no prefix
is a certificate. -/
def minimalCertPrefix (A : AffineSubspace F (ι → β)) (y : ι → β) {r : ℕ}
    (seq : Fin r → ι) : Option (List ι) := by
  classical
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun a ↦
    IsCertificate A y ((List.ofFn seq).take a)
  exact if h : S.Nonempty then some ((List.ofFn seq).take (S.min' h)) else none

private theorem minimalCertPrefix_eq_some_spec {A : AffineSubspace F (ι → β)} {y : ι → β} {r : ℕ}
    {seq : Fin r → ι} {c : List ι} (h : minimalCertPrefix A y seq = some c) :
    IsMinimalCertificate A y c ∧ c.length ≤ r := by
  classical
  unfold minimalCertPrefix at h
  dsimp only at h
  split at h
  · rename_i hne
    injection h with hc
    subst hc
    set S : Finset ℕ := (Finset.range (r + 1)).filter fun a ↦
      IsCertificate A y ((List.ofFn seq).take a)
    set a₀ : ℕ := S.min' hne
    have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hne
    have ha₀_range : a₀ ∈ Finset.range (r + 1) := (Finset.mem_filter.mp ha₀_mem).1
    have ha₀_le : a₀ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₀_range)
    have ha₀_cert : IsCertificate A y ((List.ofFn seq).take a₀) := (Finset.mem_filter.mp ha₀_mem).2
    have hlen : ((List.ofFn seq).take a₀).length = a₀ := by
      rw [List.length_take, List.length_ofFn]
      exact min_eq_left ha₀_le
    refine ⟨isMinimalCertificate_iff.mpr ⟨ha₀_cert, ?_⟩, by omega⟩
    intro a' ha' hcert'
    rw [hlen] at ha'
    rw [List.take_take, min_eq_left ha'.le] at hcert'
    have ha'_mem : a' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcert'⟩
    have hmin_le : a₀ ≤ a' := Finset.min'_le S a' ha'_mem
    omega
  · cases h

private theorem minimalCertPrefix_of_prefix_certFor {A : AffineSubspace F (ι → β)} {y f : ι → β}
    {r a : ℕ} {seq : Fin r → ι} (ha : a ≤ r)
    (hcert : IsCertificateFor A y f ((List.ofFn seq).take a)) :
    ∃ c : List ι, minimalCertPrefix A y seq = some c ∧
      IsMinimalCertificate A y c ∧ IsCertificateFor A y f c ∧ c.length ≤ r := by
  classical
  set S : Finset ℕ := (Finset.range (r + 1)).filter fun b ↦
    IsCertificate A y ((List.ofFn seq).take b)
  have ha_mem : a ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),
      isCertificate_iff.mpr ⟨f, hcert⟩⟩
  have hne : S.Nonempty := ⟨a, ha_mem⟩
  set a₀ : ℕ := S.min' hne
  let c : List ι := (List.ofFn seq).take a₀
  have hmin : minimalCertPrefix A y seq = some c := by
    unfold minimalCertPrefix
    dsimp only
    split
    · rfl
    · rename_i hnot
      exact False.elim (hnot hne)
  have ⟨hmin_cert, hlen⟩ := minimalCertPrefix_eq_some_spec hmin
  obtain ⟨f', hf'⟩ := isCertificate_iff.mp (isMinimalCertificate_iff.mp hmin_cert).1
  have ha₀_le_a : a₀ ≤ a := Finset.min'_le S a ha_mem
  have hf_mem : f ∈ (restrictedAffineSubspace A y {i | i ∈ c} : Set (ι → β)) := by
    obtain ⟨hfA, hf_agree⟩ := hcert.mem_and_agree
    rw [SetLike.mem_coe, mem_restrictedAffineSubspace]
    refine ⟨hfA, fun i hi ↦ hf_agree i ?_⟩
    have hc_eq : c = ((List.ofFn seq).take a).take a₀ := by
      dsimp only [c]
      rw [List.take_take, min_eq_left ha₀_le_a]
    rw [hc_eq] at hi
    exact List.mem_of_mem_take hi
  rw [isCertificateFor_iff.mp hf'] at hf_mem
  have hfeq : f = f' := Set.mem_singleton_iff.mp hf_mem
  subst hfeq
  exact ⟨c, hmin, hmin_cert, hf', hlen⟩

private theorem restrictedAffineSubspace_cons (A : AffineSubspace F (ι → β)) (y : ι → β)
    (i : ι) (l : List ι) :
    restrictedAffineSubspace A y {j | j ∈ i :: l} =
      restrictedAffineSubspace (restrictedAtCoord A y i) y {j | j ∈ l} := by
  ext g
  simp only [mem_restrictedAffineSubspace, mem_restrictedAtCoord, Set.mem_ofPred_eq,
    List.mem_cons, forall_eq_or_imp]
  tauto

private def goodCertTuples [Fintype ι] (A : AffineSubspace F (ι → β)) (y f : ι → β) (r : ℕ) :
    Finset (Fin r → ι) := by
  classical
  exact Finset.univ.filter fun seq : Fin r → ι ↦
    ∃ a ≤ r, IsCertificateFor A y f ((List.ofFn seq).take a)

private theorem disjoint_goodCertTuples [Fintype ι] {A : AffineSubspace F (ι → β)}
    {y f₁ f₂ : ι → β} {r : ℕ} (hne : f₁ ≠ f₂) :
    Disjoint (goodCertTuples A y f₁ r) (goodCertTuples A y f₂ r) := by
  classical
  rw [Finset.disjoint_left]
  intro seq h1 h2
  rw [goodCertTuples, Finset.mem_filter] at h1 h2
  obtain ⟨a₁, ha₁, hcert₁⟩ := h1.2
  obtain ⟨a₂, ha₂, hcert₂⟩ := h2.2
  obtain ⟨c₁, hmin₁, _, hc₁, _⟩ := minimalCertPrefix_of_prefix_certFor ha₁ hcert₁
  obtain ⟨c₂, hmin₂, _, hc₂, _⟩ := minimalCertPrefix_of_prefix_certFor ha₂ hcert₂
  have hceq : c₁ = c₂ := Option.some.inj (hmin₁.symm.trans hmin₂)
  subst hceq
  exact hne (hc₁.unique hc₂)

private theorem card_goodCertTuples_ge [Fintype ι] [DecidableEq β] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) :
    ∀ (r : ℕ) (A : AffineSubspace F (ι → β)),
      (A : Set (ι → β)) ⊆ C →
      Module.finrank F A.direction ≤ r →
      ∀ f ∈ A, f ∈ openHammingBall y (δ - ε) →
        (ε * (Fintype.card ι : ℝ)) ^ r ≤ ((goodCertTuples A y f r).card : ℝ) := by
  classical
  intro r
  induction r with
  | zero =>
    intro A _ hAdim f hfA _
    have hdir_bot : A.direction = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hAdim)
    have hA_eq : (A : Set (ι → β)) = {f} := by
      ext g
      simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      constructor
      · intro hg
        have hv : g -ᵥ f ∈ A.direction := AffineSubspace.vsub_mem_direction hg hfA
        rw [hdir_bot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
        exact hv
      · rintro rfl
        exact hfA
    have hall : goodCertTuples A y f 0 = Finset.univ := by
      ext seq
      simp only [goodCertTuples, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨0, le_rfl, ?_⟩
      rw [List.take_zero, isCertificateFor_iff]
      have hset : ({i : ι | i ∈ ([] : List ι)} : Set ι) = ∅ := by ext; simp
      rw [hset, restrictedAffineSubspace_empty, hA_eq]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ r ih =>
    intro A hAsub hAdim f hfA hfB
    have hfB_lt := mem_openHammingBall.mp hfB
    have hε_lt_δ : ε < δ := by
      by_contra hge
      push Not at hge
      have h1 : (δ - ε) * (Fintype.card ι : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      have h2 : (0 : ℝ) ≤ (hammingDist f y : ℝ) := Nat.cast_nonneg _
      linarith
    have hε_le_one : ε ≤ 1 := le_trans hε_lt_δ.le hδ1
    by_cases hdim0 : Module.finrank F A.direction = 0
    · have hdir_bot : A.direction = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      have hA_eq : (A : Set (ι → β)) = {f} := by
        ext g
        simp only [SetLike.mem_coe, Set.mem_singleton_iff]
        constructor
        · intro hg
          have hv : g -ᵥ f ∈ A.direction := AffineSubspace.vsub_mem_direction hg hfA
          rw [hdir_bot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
          exact hv
        · rintro rfl
          exact hfA
      have hall : goodCertTuples A y f (r + 1) = Finset.univ := by
        ext seq
        simp only [goodCertTuples, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [List.take_zero, isCertificateFor_iff]
        have hset : ({i : ι | i ∈ ([] : List ι)} : Set ι) = ∅ := by ext; simp
        rw [hset, restrictedAffineSubspace_empty, hA_eq]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) _
    · have hdir_ne_bot : A.direction ≠ ⊥ := fun hbot ↦
        hdim0 (by rw [hbot, finrank_bot])
      obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
      let f' : ι → β := v +ᵥ f
      have hf'A : f' ∈ A := AffineSubspace.vadd_mem_of_mem_direction hv_dir hfA
      have hf'_ne : f' ≠ f := by
        intro hEq
        have : v = 0 := by simpa [f', vadd_eq_add] using hEq
        exact hv0 this
      have hdiffC : f' - f ∈ C := Submodule.sub_mem C (hAsub hf'A) (hAsub hfA)
      have hdiff0 : f' - f ≠ 0 := sub_ne_zero.mpr hf'_ne
      have hdist_ff' : δ * (Fintype.card ι : ℝ) ≤ (hammingDist f' f : ℝ) := by
        have h := hdist (f' - f) hdiffC hdiff0
        have heq : hammingNorm (f' - f) = hammingDist f' f := by
          simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
        rwa [heq] at h
      let G : Finset ι := Finset.univ.filter fun i : ι ↦ f i = y i ∧ f' i ≠ f i
      have hG_ge : ε * (Fintype.card ι : ℝ) ≤ (G.card : ℝ) := by
        have hf_agree := card_agree_gt_of_mem_openHammingBall hfB
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset ι)) (fun i : ι ↦ f' i = f i)
        rw [Finset.card_univ] at hpart
        have hdist_eq : hammingDist f' f = (Finset.univ.filter fun i : ι ↦ ¬ f' i = f i).card := rfl
        rw [← hdist_eq] at hpart
        have hsub : (Finset.univ.filter fun i : ι ↦ f i = y i) ⊆
            G ∪ (Finset.univ.filter fun i : ι ↦ f' i = f i) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          by_cases hfi : f' i = f i
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2, hfi⟩)
        have hcard_le : (Finset.univ.filter fun i : ι ↦ f i = y i).card ≤
            G.card + (Finset.univ.filter fun i : ι ↦ f' i = f i).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcard_leR : ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) ≤
            (G.card : ℝ) + ((Finset.univ.filter fun i : ι ↦ f' i = f i).card : ℝ) := by
          exact_mod_cast hcard_le
        have hpartR : ((Finset.univ.filter fun i : ι ↦ f' i = f i).card : ℝ) +
            (hammingDist f' f : ℝ) = (Fintype.card ι : ℝ) := by
          exact_mod_cast hpart
        linarith
      let consFun : ι → (Fin r → ι) → Fin (r + 1) → ι := fun i s ↦
        Fin.cons (α := fun _ ↦ ι) i s
      let S_big : Finset (Fin (r + 1) → ι) :=
        G.biUnion fun i ↦
          (goodCertTuples (restrictedAtCoord A y i) y f r).image (consFun i)
      have hdisj : (G : Set ι).PairwiseDisjoint fun i ↦
          (goodCertTuples (restrictedAtCoord A y i) y f r).image (consFun i) := by
        intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro seq h1 h2
        obtain ⟨seq₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨seq₂, _, hEq⟩ := Finset.mem_image.mp h2
        have h0 := congr_fun hEq 0
        simp only [consFun, Fin.cons_zero] at h0
        exact hne h0.symm
      have hS_sub : S_big ⊆ goodCertTuples A y f (r + 1) := by
        intro seq hseq
        obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp hseq
        obtain ⟨seq', hseq', rfl⟩ := Finset.mem_image.mp hmem
        rw [goodCertTuples, Finset.mem_filter] at hseq' ⊢
        obtain ⟨a, har, ha_cert⟩ := hseq'.2
        refine ⟨Finset.mem_univ _, a + 1, Nat.succ_le_succ har, ?_⟩
        rw [isCertificateFor_iff, List.ofFn_succ, List.take_succ_cons]
        have hhead : consFun i seq' 0 = i := by simp [consFun]
        have htail : (fun j : Fin r ↦ consFun i seq' j.succ) = seq' := by
          ext j
          simp [consFun]
        rw [hhead, htail, restrictedAffineSubspace_cons]
        exact isCertificateFor_iff.mp ha_cert
      have hcons_inj : ∀ i : ι, Function.Injective (consFun i) := by
        intro i s₁ s₂ h
        ext j
        have := congr_fun h j.succ
        simpa [consFun] using this
      have hdim_drop : ∀ i ∈ G, Module.finrank F (restrictedAtCoord A y i).direction ≤ r := by
        intro i hiG
        have hi_diff : f' i ≠ f i := (Finset.mem_filter.mp hiG).2.2
        have hdir_le : (restrictedAtCoord A y i).direction ≤ A.direction :=
          (direction_restrictedAtCoord_le A y i).trans inf_le_left
        have hdir_lt : (restrictedAtCoord A y i).direction < A.direction := by
          refine lt_of_le_of_ne hdir_le fun hEq ↦ ?_
          have hv_mem : v ∈ (restrictedAtCoord A y i).direction := hEq ▸ hv_dir
          have hv_ker : v i = 0 := (direction_restrictedAtCoord_le A y i hv_mem).2
          have hf'i : f' i = f i := by
            simp [f', vadd_eq_add, hv_ker]
          exact hi_diff hf'i
        have hlt : Module.finrank F (restrictedAtCoord A y i).direction <
            Module.finrank F A.direction := Submodule.finrank_lt_finrank_of_lt hdir_lt
        omega
      have hcard_big :
          (S_big.card : ℝ) =
            ∑ i ∈ G, ((goodCertTuples (restrictedAtCoord A y i) y f r).card : ℝ) := by
        dsimp only [S_big]
        rw [Finset.card_biUnion hdisj, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_image_of_injective _ (hcons_inj i)]
      have hsum_ge :
          (G.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r ≤
            ∑ i ∈ G, ((goodCertTuples (restrictedAtCoord A y i) y f r).card : ℝ) := by
        calc (G.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r
            = ∑ _i ∈ G, (ε * (Fintype.card ι : ℝ)) ^ r := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ G, ((goodCertTuples (restrictedAtCoord A y i) y f r).card : ℝ) := by
                refine Finset.sum_le_sum fun i hiG ↦ ih (restrictedAtCoord A y i)
                  (fun x hx ↦ hAsub (mem_restrictedAtCoord.mp hx).1) (hdim_drop i hiG) f
                  (mem_restrictedAtCoord.mpr ⟨hfA, (Finset.mem_filter.mp hiG).2.1⟩) hfB
      have hS_le : (S_big.card : ℝ) ≤ ((goodCertTuples A y f (r + 1)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hS_sub)
      have hpow_ge :
          (ε * (Fintype.card ι : ℝ)) ^ (r + 1) ≤
            (G.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hG_ge (by positivity)
      linarith

end RestrictedAffine

/-! ### 2. Minimal-certificate list-size bounds for linear codes -/

section CertificateBounds

variable {F ι β : Type*} [Field F] [Fintype ι] [AddCommGroup β] [Module F β] [DecidableEq β]

/-- **Sub-probability minimal-certificate bound**: for a linear code `C ≤ (ι → β)` of relative
minimum distance at least `δ ≤ 1`, `0 < ε`, and an affine subspace `A ⊆ C` of dimension at most `r`
containing `C ∩ openHammingBall y (δ - ε)`, there exists a sub-probability distribution
`μ : PMF (Option (List ι))` supported on minimal certificates of length at most `r` (plus `none`)
assigning mass at least `ε ^ r` to the minimal certificates of length at most `r` for each
`f ∈ C ∩ openHammingBall y (δ - ε)`. -/
theorem certificate_subprob_of_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) (A : AffineSubspace F (ι → β))
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (hLsub : (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) ⊆ A) :
    ∃ μ : PMF (Option (List ι)),
      (∀ c : List ι, μ (some c) ≠ 0 → IsMinimalCertificate A y c ∧ c.length ≤ r) ∧
      ∀ f ∈ (C : Set (ι → β)) ∩ openHammingBall y (δ - ε),
        ENNReal.ofReal (ε ^ r) ≤
          ∑' c : {c : List ι // IsMinimalCertificate A y c ∧ IsCertificateFor A y f c ∧
            c.length ≤ r}, μ (some c.val) := by
  classical
  have hnr_ne0 : ((Fintype.card ι ^ r : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero r Fintype.card_ne_zero)
  have hnr_netop : ((Fintype.card ι ^ r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let U : PMF (Fin r → ι) :=
    PMF.ofFintype (fun _ : Fin r → ι ↦ ((Fintype.card ι ^ r : ℕ) : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hnr_ne0 hnr_netop)
  let μ : PMF (Option (List ι)) := U.map (minimalCertPrefix A y)
  refine ⟨μ, ?_, ?_⟩
  · intro c hc
    have hmem : some c ∈ μ.support := (PMF.mem_support_iff μ (some c)).mpr hc
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨seq, _, hseq⟩ := hmem
    exact minimalCertPrefix_eq_some_spec hseq
  · intro f hf
    have hfA : f ∈ A := hLsub hf
    have hcard_ge := card_goodCertTuples_ge hε0 hδ1 hdist y r A hAsub hAdim f hfA hf.2
    let T := {c : List ι // IsMinimalCertificate A y c ∧ IsCertificateFor A y f c ∧ c.length ≤ r}
    have hseq_mem : ∀ seq ∈ goodCertTuples A y f r,
        ∃ c : T, minimalCertPrefix A y seq = some c.val := by
      intro seq hseq
      rw [goodCertTuples, Finset.mem_filter] at hseq
      obtain ⟨a, har, hcert⟩ := hseq.2
      obtain ⟨c, hmin, hmc, hcf, hlen⟩ := minimalCertPrefix_of_prefix_certFor har hcert
      exact ⟨⟨c, hmc, hcf, hlen⟩, hmin⟩
    simp_rw [μ, PMF.map_apply]
    rw [tsum_comm, tsum_fintype]
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := goodCertTuples A y f r)
      fun _ ↦ zero_le)
    refine le_trans ?_ (Finset.sum_le_sum (f := fun seq ↦ U seq) fun seq hseq ↦ ?_)
    · have hU_val : ∀ seq : Fin r → ι, U seq = ((Fintype.card ι ^ r : ℕ) : ℝ≥0∞)⁻¹ := fun _ ↦ rfl
      simp_rw [hU_val, Finset.sum_const, nsmul_eq_mul]
      have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hnr_pos : (0 : ℝ) < ((Fintype.card ι ^ r : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact pow_pos hn_pos r
      have hreal_div :
          ε ^ r ≤ ((goodCertTuples A y f r).card : ℝ) / ((Fintype.card ι ^ r : ℕ) : ℝ) := by
        rw [le_div_iff₀ hnr_pos, Nat.cast_pow, ← mul_pow]
        exact hcard_ge
      calc ENNReal.ofReal (ε ^ r)
          ≤ ENNReal.ofReal (((goodCertTuples A y f r).card : ℝ) /
              ((Fintype.card ι ^ r : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hreal_div
        _ = ((goodCertTuples A y f r).card : ℝ≥0∞) * ((Fintype.card ι ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_inv_of_pos hnr_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    · obtain ⟨c, hc⟩ := hseq_mem seq hseq
      refine le_trans ?_ (le_tsum _ c)
      simp [hc]

/-- **Probability distribution on minimal certificates**: under the hypotheses of
`certificate_subprob_of_finrank_le`, whenever `C ∩ openHammingBall y (δ - ε)` is nonempty, there
exists a probability distribution `μ : PMF {c : List ι // IsMinimalCertificate A y c}` assigning
mass at least `ε ^ r` to the minimal certificates of length at most `r` for each nearby codeword. -/
theorem certificate_pmf_of_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) (A : AffineSubspace F (ι → β))
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (hLsub : (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) ⊆ A)
    (hLne : ((C : Set (ι → β)) ∩ openHammingBall y (δ - ε)).Nonempty) :
    ∃ μ : PMF {c : List ι // IsMinimalCertificate A y c},
      ∀ f ∈ (C : Set (ι → β)) ∩ openHammingBall y (δ - ε),
        ENNReal.ofReal (ε ^ r) ≤
          ∑' c : {c : {c : List ι // IsMinimalCertificate A y c} //
            IsCertificateFor A y f c.val ∧ c.val.length ≤ r}, μ c.val := by
  classical
  obtain ⟨f₀, hf₀⟩ := hLne
  have hcard0 := card_goodCertTuples_ge hε0 hδ1 hdist y r A hAsub hAdim f₀ (hLsub hf₀) hf₀.2
  have hpos0 : 0 < (goodCertTuples A y f₀ r).card := by
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_pos : (0 : ℝ) < (ε * (Fintype.card ι : ℝ)) ^ r := pow_pos (mul_pos hε0 hn_pos) r
    exact Nat.cast_pos.mp (lt_of_lt_of_le hpow_pos hcard0)
  obtain ⟨seq₀, hseq₀⟩ := Finset.card_pos.mp hpos0
  rw [goodCertTuples, Finset.mem_filter] at hseq₀
  obtain ⟨a₀, ha₀r, hcert₀⟩ := hseq₀.2
  obtain ⟨c₀, _, hc₀_min, _, _⟩ := minimalCertPrefix_of_prefix_certFor ha₀r hcert₀
  obtain ⟨μ₀, _, hμ₀_mass⟩ :=
    certificate_subprob_of_finrank_le hε0 hδ1 hdist y A hAsub hAdim hLsub
  let g : Option (List ι) → {c : List ι // IsMinimalCertificate A y c} := fun opt ↦
    match opt with
    | some c =>
        if h : IsMinimalCertificate A y c then ⟨c, h⟩ else ⟨c₀, hc₀_min⟩
    | none => ⟨c₀, hc₀_min⟩
  let μ : PMF {c : List ι // IsMinimalCertificate A y c} := μ₀.map g
  refine ⟨μ, fun f hf ↦ ?_⟩
  refine le_trans (hμ₀_mass f hf) ?_
  let e : {c : List ι // IsMinimalCertificate A y c ∧ IsCertificateFor A y f c ∧ c.length ≤ r} ≃
      {c : {c : List ι // IsMinimalCertificate A y c} //
        IsCertificateFor A y f c.val ∧ c.val.length ≤ r} :=
    { toFun := fun c ↦ ⟨⟨c.val, c.property.1⟩, c.property.2⟩
      invFun := fun c ↦ ⟨c.val.val, c.val.property, c.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_le_tsum fun c ↦ ?_
  dsimp only [μ, e, Equiv.coe_fn_mk]
  rw [PMF.map_apply]
  refine le_trans ?_ (le_tsum _ (some c.val))
  have hgc : g (some c.val) = ⟨c.val, c.property.1⟩ := by
    simp [g, c.property.1]
  simp [hgc]

/-- Finite-subset `(1 / ε) ^ r` list-size bound inside an `r`-dimensional affine subspace of a
linear code with relative minimum distance at least `δ ≤ 1`. -/
theorem finset_card_le_of_affineSubspace_finrank_le [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) (A : AffineSubspace F (ι → β))
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    {S : Finset (ι → β)}
    (hS : (S : Set (ι → β)) ⊆ (A : Set (ι → β)) ∩ openHammingBall y (δ - ε)) :
    (S.card : ℝ) ≤ (1 / ε) ^ r := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have hf₀B := mem_openHammingBall.mp (hS hf₀).2
    have h0 : (0 : ℝ) ≤ (hammingDist f₀ y : ℝ) := Nat.cast_nonneg _
    have hlt : 0 < (δ - ε) * (Fintype.card ι : ℝ) := lt_of_le_of_lt h0 hf₀B
    by_contra hle
    have hn0 : (Fintype.card ι : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [hn0, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have hdisj : (S : Set (ι → β)).PairwiseDisjoint fun f ↦ goodCertTuples A y f r :=
    fun _ _ _ _ hne ↦ disjoint_goodCertTuples hne
  have hsum_le_univ :
      ∑ f ∈ S, (goodCertTuples A y f r).card ≤ Fintype.card ι ^ r := by
    rw [← Finset.card_biUnion hdisj]
    calc (S.biUnion fun f ↦ goodCertTuples A y f r).card
        ≤ (Finset.univ : Finset (Fin r → ι)).card := Finset.card_le_univ _
      _ = Fintype.card ι ^ r := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsum_leR :
      ∑ f ∈ S, ((goodCertTuples A y f r).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ r := by
    have h : ((∑ f ∈ S, (goodCertTuples A y f r).card : ℕ) : ℝ) ≤ ((Fintype.card ι ^ r : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsum_le_univ
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hsum_ge :
      (S.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r ≤
        ∑ f ∈ S, ((goodCertTuples A y f r).card : ℝ) := by
    calc (S.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r
        = ∑ _f ∈ S, (ε * (Fintype.card ι : ℝ)) ^ r := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, ((goodCertTuples A y f r).card : ℝ) :=
            Finset.sum_le_sum fun f hf ↦
              card_goodCertTuples_ge hε0 hδ1 hdist y r A hAsub hAdim f (hS hf).1 (hS hf).2
  have hcomb : (S.card : ℝ) * (ε ^ r * (Fintype.card ι : ℝ) ^ r) ≤ (Fintype.card ι : ℝ) ^ r := by
    rw [← mul_pow]
    exact hsum_ge.trans hsum_leR
  have hnr_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ r := pow_pos hn_pos r
  have hεr_pos : (0 : ℝ) < ε ^ r := pow_pos hε0 r
  have hmul : (S.card : ℝ) * ε ^ r ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hnr_pos
    simpa [mul_assoc] using hcomb
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ hεr_pos]
  exact hmul

/-- `Set.encard` form of the `(1 / ε) ^ r` certificate list-size bound. -/
theorem encard_inter_openHammingBall_le_of_finrank_le [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) (A : AffineSubspace F (ι → β))
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (hLsub : (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) ⊆ A) :
    ((C : Set (ι → β)) ∩ openHammingBall y (δ - ε)).encard ≤ ⌊(1 / ε) ^ r⌋₊ := by
  classical
  by_contra! hlt
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq (k := ((⌊(1 / ε) ^ r⌋₊ + 1 : ℕ) : ℕ∞))
    (by simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt)
  have htFin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : htFin.toFinset.card = ⌊(1 / ε) ^ r⌋₊ + 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
      Set.Finite.coe_toFinset, ht]
  have hsubA : (htFin.toFinset : Set (ι → β)) ⊆
      (A : Set (ι → β)) ∩ openHammingBall y (δ - ε) := by
    intro x hx
    have hx' : x ∈ (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) :=
      hts ((Set.Finite.mem_toFinset htFin).mp (Finset.mem_coe.mp hx))
    exact ⟨hLsub hx', hx'.2⟩
  have hle := finset_card_le_of_affineSubspace_finrank_le hε0 hδ1 hdist y A hAsub hAdim hsubA
  have hnat : htFin.toFinset.card ≤ ⌊(1 / ε) ^ r⌋₊ := Nat.le_floor hle
  omega

/-- Real `Set.ncard` form of the `(1 / ε) ^ r` certificate list-size bound. -/
theorem ncard_inter_openHammingBall_le_of_finrank_le [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) (A : AffineSubspace F (ι → β))
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (hLsub : (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) ⊆ A) :
    (((C : Set (ι → β)) ∩ openHammingBall y (δ - ε)).ncard : ℝ) ≤ (1 / ε) ^ r := by
  have henc := encard_inter_openHammingBall_le_of_finrank_le hε0 hδ1 hdist y A hAsub hAdim hLsub
  have hfin : ((C : Set (ι → β)) ∩ openHammingBall y (δ - ε)).Finite :=
    Set.encard_lt_top_iff.mp (lt_of_le_of_lt henc (ENat.natCast_lt_top _))
  rw [← hfin.cast_ncard_eq, Nat.cast_le] at henc
  exact (Nat.cast_le.mpr henc).trans (Nat.floor_le (by positivity))

/-- **Combinatorial list-decodability from affine containment**: if a linear code `C` of relative
minimum distance at least `δ ≤ 1` has every open ball `C ∩ openHammingBall y (δ - ε)` contained in
an affine subspace `A ⊆ C` of dimension at most `r`, then `C` is `(ρ, ⌊(1 / ε) ^ r⌋₊)`-list-
decodable in the sense of `Cslib.Code.IsListDecodable` for every closed relative radius
`ρ < δ - ε` (assuming `Nonempty ι`). -/
theorem isListDecodable_of_forall_affineSubspace_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε ρ : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1) (hρ : ρ < δ - ε)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (haff : ∀ y : ι → β, ∃ A : AffineSubspace F (ι → β),
      (A : Set (ι → β)) ⊆ C ∧ Module.finrank F A.direction ≤ r ∧
      (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) ⊆ A) :
    IsListDecodable (C : Set (ι → β)) ρ ⌊(1 / ε) ^ r⌋₊ := by
  intro y
  obtain ⟨A, hAsub, hAdim, hLsub⟩ := haff y
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {c ∈ (C : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆
      (C : Set (ι → β)) ∩ openHammingBall y (δ - ε) := by
    rintro c ⟨hcC, hcdist⟩
    exact ⟨hcC, lt_of_le_of_lt hcdist (mul_lt_mul_of_pos_right hρ hn_pos)⟩
  exact (Set.encard_le_encard hsub).trans
    (encard_inter_openHammingBall_le_of_finrank_le hε0 hδ1 hdist y A hAsub hAdim hLsub)

end CertificateBounds

/-! ### 3. One-dimensional affine-line list-size bound for linear codes -/

section AffineLineBound

variable {F ι β : Type*} [Field F] [Fintype ι] [AddCommGroup β] [Module F β] [DecidableEq β]

/-- **One-dimensional affine-line list-size bound**: if `C ≤ (ι → β)` is a linear code with
relative minimum distance at least `δ` and `A ⊆ C` is a one-dimensional affine subspace, then for
every integer `t ≥ 1` and received word `y`,
`|(A : Set (ι → β)) ∩ openHammingBall y ((t / (t + 1)) * δ)| ≤ t`. -/
theorem encard_affine_line_inter_openHammingBall_le
    {C : Submodule F (ι → β)} {δ : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)} (hAsub : (A : Set (ι → β)) ⊆ C)
    (hAdim : Module.finrank F A.direction = 1) (y : ι → β) :
    ((A : Set (ι → β)) ∩ openHammingBall y ((t : ℝ) / ((t : ℝ) + 1) * δ)).encard ≤ t := by
  classical
  let ρ : ℝ := (t : ℝ) / ((t : ℝ) + 1) * δ
  by_contra! hlt
  obtain ⟨T, hTs, hTcard⟩ := Set.exists_subset_encard_eq (k := ((t + 1 : ℕ) : ℕ∞))
    (by simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt)
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  let S : Finset (ι → β) := hTfin.toFinset
  have hScard : S.card = t + 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
      Set.Finite.coe_toFinset, hTcard]
  have hSsub : (S : Set (ι → β)) ⊆ (A : Set (ι → β)) ∩ openHammingBall y ρ := by
    simpa [S] using hTs
  obtain ⟨f₀, f₁, hf₀S, hf₁S, hf₀₁⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hf₀A : f₀ ∈ A := (hSsub (Finset.mem_coe.mpr hf₀S)).1
  have hf₁A : f₁ ∈ A := (hSsub (Finset.mem_coe.mpr hf₁S)).1
  -- All pairwise differences in a 1-dimensional affine subspace have the same support.
  have hdir_span : ∀ f ∈ A, ∀ g ∈ A, f ≠ g → ∀ i : ι, f i = g i ↔ f₁ i = f₀ i := by
    intro f hf g hg hfg i
    have hv₀ : f₁ -ᵥ f₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hf₁A hf₀A
    have hv₀_ne : f₁ -ᵥ f₀ ≠ 0 := vsub_ne_zero.mpr hf₀₁.symm
    have : Module.Finite F A.direction := Module.finite_of_finrank_pos (by omega)
    have hspan_v₀ : F ∙ (⟨f₁ -ᵥ f₀, hv₀⟩ : A.direction) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton (by simpa using hv₀_ne), hAdim]
    have hfg_dir : (⟨f -ᵥ g, AffineSubspace.vsub_mem_direction hf hg⟩ : A.direction) ∈
        F ∙ (⟨f₁ -ᵥ f₀, hv₀⟩ : A.direction) := by
      rw [hspan_v₀]
      trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfg_dir
    have hc_eq : c • (f₁ - f₀) = f - g := by
      have h := congrArg Subtype.val hc
      simpa [vsub_eq_sub] using h
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc_eq
      exact hfg (sub_eq_zero.mp hc_eq.symm)
    have hi : c • (f₁ i - f₀ i) = f i - g i := by
      have := congr_fun hc_eq i
      simpa using this
    rw [← sub_eq_zero (a := f i), ← sub_eq_zero (a := f₁ i), ← hi, smul_eq_zero]
    simp [hc0]
  -- Every coordinate where `f₁ i ≠ f₀ i` matches at most one codeword in `S`.
  let agreeSet : Finset ι := Finset.univ.filter fun i : ι ↦ f₁ i = f₀ i
  have hcol_le : ∀ i : ι,
      (S.filter fun f ↦ f i = y i).card ≤ if i ∈ agreeSet then S.card else 1 := by
    intro i
    by_cases hi : i ∈ agreeSet
    · simp only [hi, ↓reduceIte]
      exact Finset.card_filter_le S _
    · simp only [hi, ↓reduceIte]
      have hne_i : f₁ i ≠ f₀ i := by simpa [agreeSet] using hi
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      have hsame := (hdir_span a (hSsub (Finset.mem_coe.mpr ha.1)).1
        b (hSsub (Finset.mem_coe.mpr hb.1)).1 hab i).mp (ha.2.trans hb.2.symm)
      exact hne_i hsame
  -- Double-count pairs `(f, i) ∈ S × ι` with `f i = y i`.
  have hdouble :
      ∑ f ∈ S, (Finset.univ.filter fun i : ι ↦ f i = y i).card =
        ∑ i : ι, (S.filter fun f ↦ f i = y i).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlower : (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ)) <
      ∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) := by
    have hSne : S.Nonempty := ⟨f₀, hf₀S⟩
    calc (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ))
        = ∑ _f ∈ S, ((1 - ρ) * (Fintype.card ι : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hSne fun f hf ↦
              card_agree_gt_of_mem_openHammingBall (hSsub (Finset.mem_coe.mpr hf)).2
  have hupper_nat :
      ∑ i : ι, (S.filter fun f ↦ f i = y i).card ≤
        agreeSet.card * S.card + (Fintype.card ι - agreeSet.card) := by
    calc ∑ i : ι, (S.filter fun f ↦ f i = y i).card
        ≤ ∑ i : ι, (if i ∈ agreeSet then S.card else 1) :=
          Finset.sum_le_sum fun i _ ↦ hcol_le i
      _ = ∑ i ∈ agreeSet, S.card + ∑ i ∈ Finset.univ \ agreeSet, 1 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ agreeSet)]
          congr 1
          · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [hi]
          · have hsdiff : Finset.univ.filter (fun i : ι ↦ i ∉ agreeSet) =
                Finset.univ \ agreeSet := by
              ext i
              simp
            rw [hsdiff]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hnot : i ∉ agreeSet := (Finset.mem_sdiff.mp hi).2
            simp [hnot]
      _ = agreeSet.card * S.card + (Fintype.card ι - agreeSet.card) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hagree_le : (agreeSet.card : ℝ) ≤ (1 - δ) * (Fintype.card ι : ℝ) := by
    have hdiffC : f₁ - f₀ ∈ C := Submodule.sub_mem C (hAsub hf₁A) (hAsub hf₀A)
    have hdiff0 : f₁ - f₀ ≠ 0 := sub_ne_zero.mpr hf₀₁.symm
    have hd := hdist (f₁ - f₀) hdiffC hdiff0
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i : ι ↦ f₁ i = f₀ i)
    rw [Finset.card_univ] at hpart
    have hnorm : hammingNorm (f₁ - f₀) = (Finset.univ.filter fun i : ι ↦ ¬ f₁ i = f₀ i).card := by
      simp [hammingNorm, sub_ne_zero]
    rw [← hnorm] at hpart
    have hpartR : (agreeSet.card : ℝ) + (hammingNorm (f₁ - f₀) : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hupperR :
      (∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ)) ≤
        (agreeSet.card : ℝ) * (t : ℝ) + (Fintype.card ι : ℝ) := by
    have hdoubleR :
        (∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ)) =
          ∑ i : ι, ((S.filter fun f ↦ f i = y i).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hdoubleR]
    have hle_n : agreeSet.card ≤ Fintype.card ι := by
      simpa [Finset.card_univ] using Finset.card_le_univ agreeSet
    have hcast :
        (∑ i : ι, ((S.filter fun f ↦ f i = y i).card : ℝ)) ≤
          (agreeSet.card : ℝ) * (S.card : ℝ) + ((Fintype.card ι : ℝ) - (agreeSet.card : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hupper_nat
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle_n] at h
      exact h
    rw [hScard] at hcast
    push_cast at hcast
    linarith
  have hcomb : (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ)) <
      (1 - δ) * (Fintype.card ι : ℝ) * (t : ℝ) + (Fintype.card ι : ℝ) := by
    have hmul : (agreeSet.card : ℝ) * (t : ℝ) ≤ (1 - δ) * (Fintype.card ι : ℝ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hagree_le (Nat.cast_nonneg _)
    linarith
  have heq : (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ)) =
      (1 - δ) * (Fintype.card ι : ℝ) * (t : ℝ) + (Fintype.card ι : ℝ) := by
    rw [hScard]
    push_cast
    dsimp only [ρ]
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ht1_ne]
    ring
  linarith

/-- Closed-ball `Cslib.Code.IsListDecodable` corollary for a one-dimensional affine subspace of a
linear code with relative minimum distance at least `δ`: for every `t ≥ 1` and
`ρ < (t / (t + 1)) * δ`, `A` is `(ρ, t)`-list-decodable. -/
theorem isListDecodable_affine_line [Nonempty ι]
    {C : Submodule F (ι → β)} {δ ρ : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hρ : ρ < (t : ℝ) / ((t : ℝ) + 1) * δ)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)} (hAsub : (A : Set (ι → β)) ⊆ C)
    (hAdim : Module.finrank F A.direction = 1) :
    IsListDecodable (A : Set (ι → β)) ρ t := by
  intro y
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {c ∈ (A : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆
      (A : Set (ι → β)) ∩ openHammingBall y ((t : ℝ) / ((t : ℝ) + 1) * δ) := by
    rintro c ⟨hcA, hcdist⟩
    exact ⟨hcA, lt_of_le_of_lt hcdist (mul_lt_mul_of_pos_right hρ hn_pos)⟩
  exact (Set.encard_le_encard hsub).trans
    (encard_affine_line_inter_openHammingBall_le ht hdist hAsub hAdim y)

end AffineLineBound

/-! ### 4. Affine flag partition with cross-section independence -/

section AffineFlagPartition

/-- **Affine flag-partition lemma**: let `S` be a finite set of at least `2` vectors in a
finite-dimensional vector space `V` over a field `F`, and let `r = dim(affineSpan F S) ≥ 1`. Then
`S` admits a partition into `r + 1` nonempty proper subsets `H : Fin (r + 1) → Finset V` such that
for any subset `T ⊆ Fin (r + 1)`, any cross-section of representatives `p i ∈ H i` (`i ∈ T`), and
any linear subspace `M ≤ V` containing all pairwise differences `p i - p j` (`i, j ∈ T`), we have
`T.card - 1 ≤ Module.finrank F M`. -/
theorem exists_affine_flag_partition {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [DecidableEq V]
    {S : Finset V} (hS2 : 2 ≤ S.card) :
    let A := affineSpan F (S : Set V)
    let r := Module.finrank F A.direction
    1 ≤ r ∧
    ∃ H : Fin (r + 1) → Finset V,
      ((Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))).PairwiseDisjoint H ∧
      Finset.univ.biUnion H = S ∧
      (∀ i : Fin (r + 1), (H i).Nonempty) ∧
      (∀ i : Fin (r + 1), (H i).card < S.card) ∧
      (∀ (T : Finset (Fin (r + 1))) (p : Fin (r + 1) → V) (M : Submodule F V),
        (∀ i ∈ T, p i ∈ H i) →
        (∀ i ∈ T, ∀ j ∈ T, p i - p j ∈ M) →
        T.card - 1 ≤ Module.finrank F M) := by
  classical
  set A : AffineSubspace F V := affineSpan F (S : Set V)
  set r : ℕ := Module.finrank F A.direction
  obtain ⟨f₀, f₁, hf₀S, hf₁S, hf₀₁⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hdir_eq : A.direction = vectorSpan F (S : Set V) := direction_affineSpan F (S : Set V)
  have h1_le_r : 1 ≤ r := by
    have hv_mem : f₁ -ᵥ f₀ ∈ A.direction := by
      rw [hdir_eq]
      exact vsub_mem_vectorSpan F (Finset.mem_coe.mpr hf₁S) (Finset.mem_coe.mpr hf₀S)
    have hv_ne : f₁ -ᵥ f₀ ≠ 0 := vsub_ne_zero.mpr hf₀₁.symm
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f₁ -ᵥ f₀, hv_mem⟩, by simpa using hv_ne⟩
  let D : Set V := (fun x : V ↦ x - f₀) '' (S : Set V)
  have hspanD : Submodule.span F D = A.direction := by
    rw [hdir_eq, vectorSpan_eq_span_vsub_set_right F (Finset.mem_coe.mpr hf₀S)]
    congr 1
  obtain ⟨B, hBD, hBspan, hBli⟩ := exists_linearIndependent F D
  have hspanB : Submodule.span F B = A.direction := hBspan.trans hspanD
  have hBfin : B.Finite := (S.finite_toSet.image (fun x ↦ x - f₀)).subset hBD
  let _ : Fintype B := hBfin.fintype
  let bB : Module.Basis B F A.direction :=
    (Module.Basis.span hBli).map
      (LinearEquiv.ofEq _ _ (by simpa only [Subtype.range_coe] using hspanB))
  have hBcard : Fintype.card B = r := (Module.finrank_eq_card_basis bB).symm
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq hBcard).symm
  let g : Fin r → V := fun j ↦ (eB j).val
  have hg_li : LinearIndependent F g := hBli.comp eB eB.injective
  have hg_memD : ∀ j : Fin r, g j ∈ D := fun j ↦ hBD (eB j).property
  have hg_span : Submodule.span F (Set.range g) = A.direction := by
    have hrange : Set.range g = B := by
      ext v
      simp only [Set.mem_range, g]
      constructor
      · rintro ⟨j, rfl⟩
        exact (eB j).property
      · intro hv
        exact ⟨eB.symm ⟨v, hv⟩, by simp⟩
    rw [hrange, hspanB]
  let Vsub : Fin (r + 1) → Submodule F V := fun i ↦
    Submodule.span F {v | ∃ j : Fin r, (j : ℕ) < (i : ℕ) ∧ g j = v}
  have hVsub_mono : ∀ {i₁ i₂ : Fin (r + 1)}, i₁ ≤ i₂ → Vsub i₁ ≤ Vsub i₂ := by
    intro i₁ i₂ hle
    refine Submodule.span_mono ?_
    rintro v ⟨j, hj, rfl⟩
    exact ⟨j, lt_of_lt_of_le hj hle, rfl⟩
  have hVsub_top : Vsub (Fin.last r) = A.direction := by
    rw [← hg_span]
    dsimp only [Vsub]
    congr 1
    ext v
    change (∃ j : Fin r, (j : ℕ) < (Fin.last r : ℕ) ∧ g j = v) ↔ v ∈ Set.range g
    simp only [Set.mem_range, Fin.val_last]
    exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, j.isLt, hj⟩⟩
  have hg_not_mem_prev : ∀ j : Fin r, g j ∉ Vsub j.castSucc := by
    intro j hmem
    have hset : {v | ∃ j' : Fin r, (j' : ℕ) < (j.castSucc : ℕ) ∧ g j' = v} ⊆
        g '' (Set.univ \ {j}) := by
      rintro v ⟨j', hj', rfl⟩
      refine ⟨j', ⟨Set.mem_univ _, ?_⟩, rfl⟩
      intro hEq
      rw [Set.mem_singleton_iff] at hEq
      subst hEq
      simp only [Fin.val_castSucc] at hj'
      exact lt_irrefl _ hj'
    have hmem' : g j ∈ Submodule.span F (g '' (Set.univ \ {j})) := Submodule.span_mono hset hmem
    exact (linearIndependent_iff_notMem_span.mp hg_li j) hmem'
  let H : Fin (r + 1) → Finset V := fun i ↦
    S.filter fun x ↦
      x - f₀ ∈ Vsub i ∧ ∀ i' : Fin (r + 1), i' < i → x - f₀ ∉ Vsub i'
  have hdisj :
      ((Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))).PairwiseDisjoint H := by
    intro i₁ _ i₂ _ hne
    change Disjoint (H i₁) (H i₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hx₂.2.2 i₁ hlt hx₁.2.1
    · exact hx₁.2.2 i₂ hlt hx₂.2.1
  have hunion : Finset.univ.biUnion H = S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, H, Finset.mem_filter]
    constructor
    · rintro ⟨_, hxS, _⟩
      exact hxS
    · intro hxS
      have hx_dir : x - f₀ ∈ Vsub (Fin.last r) := by
        rw [hVsub_top, ← hspanD]
        exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxS, rfl⟩
      let I : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ x - f₀ ∈ Vsub i
      have hIne : I.Nonempty := ⟨Fin.last r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_dir⟩⟩
      let i₀ : Fin (r + 1) := I.min' hIne
      have hi₀_mem : x - f₀ ∈ Vsub i₀ := (Finset.mem_filter.mp (Finset.min'_mem I hIne)).2
      refine ⟨i₀, hxS, hi₀_mem, fun i' hi' hmem' ↦ ?_⟩
      have hi'_mem : i' ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem'⟩
      have hmin_le : i₀ ≤ i' := Finset.min'_le I i' hi'_mem
      exact not_lt_of_ge hmin_le hi'
  have hne_all : ∀ i : Fin (r + 1), (H i).Nonempty := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · refine ⟨f₀, Finset.mem_filter.mpr ⟨hf₀S, ?_, fun i' hi' ↦ ?_⟩⟩
      · rw [sub_self]
        exact Submodule.zero_mem _
      · exact False.elim (Fin.not_lt_zero i' hi')
    · obtain ⟨x, hxS, hgx⟩ := hg_memD j
      dsimp only at hgx
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, ?_, fun i' hi' hmem' ↦ ?_⟩⟩
      · rw [hgx]
        exact Submodule.subset_span ⟨j, by simp, rfl⟩
      · have hle : i' ≤ j.castSucc := Fin.le_castSucc_iff.mpr hi'
        have hmem_prev : g j ∈ Vsub j.castSucc := by
          rw [← hgx]
          exact hVsub_mono hle hmem'
        exact hg_not_mem_prev j hmem_prev
  refine ⟨h1_le_r, H, hdisj, hunion, hne_all, ?_, ?_⟩
  · intro i
    have hsum : ∑ k : Fin (r + 1), (H k).card = S.card := by
      rw [← Finset.card_biUnion hdisj, hunion]
    have hother : ∃ k : Fin (r + 1), k ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨Fin.last r, by
          intro h
          have hv : (Fin.last r : ℕ) = (0 : ℕ) := congrArg Fin.val (h.trans hi0)
          simp only [Fin.val_last] at hv
          omega⟩
      · exact ⟨0, Ne.symm hi0⟩
    obtain ⟨k, hki⟩ := hother
    have hpair : (H i).card + (H k).card ≤ ∑ j : Fin (r + 1), (H j).card := by
      have hsub : ({i, k} : Finset (Fin (r + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ (H j).card) hsub
      rwa [Finset.sum_pair hki.symm] at hle
    have hk_pos : 1 ≤ (H k).card := Finset.card_pos.mpr (hne_all k)
    omega
  · intro T p M hpH hpM
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    let i₀ : Fin (r + 1) := T.min' hTne
    have hi₀T : i₀ ∈ T := Finset.min'_mem T hTne
    let T' : Finset (Fin (r + 1)) := T.erase i₀
    have hT'_card : T'.card = T.card - 1 := Finset.card_erase_of_mem hi₀T
    let v : T' → M :=
      fun i ↦ ⟨p i.val - p i₀, hpM i.val (Finset.mem_of_mem_erase i.property) i₀ hi₀T⟩
    have hv_li : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hnot
      push Not at hnot
      let Nz : Finset (Fin (r + 1)) := T'.filter fun i ↦ ∃ hi : i ∈ T', c ⟨i, hi⟩ ≠ 0
      have hNz_ne : Nz.Nonempty := by
        obtain ⟨⟨i, hi⟩, hci⟩ := hnot
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hi, hci⟩⟩
      let imax : Fin (r + 1) := Nz.max' hNz_ne
      have himax_mem : imax ∈ Nz := Finset.max'_mem Nz hNz_ne
      have himax_T' : imax ∈ T' := (Finset.mem_filter.mp himax_mem).1
      have hci_max : c ⟨imax, himax_T'⟩ ≠ 0 := (Finset.mem_filter.mp himax_mem).2.2
      have hi₀_lt_max : i₀ < imax := by
        have hle : i₀ ≤ imax := Finset.min'_le T imax (Finset.mem_of_mem_erase himax_T')
        have hne : imax ≠ i₀ := (Finset.mem_erase.mp himax_T').1
        exact lt_of_le_of_ne hle hne.symm
      obtain ⟨jmax, hjmax_eq⟩ : ∃ j : Fin r, imax = j.succ := by
        rcases Fin.eq_zero_or_eq_succ imax with h0 | ⟨j, hj⟩
        · rw [h0] at hi₀_lt_max
          exact False.elim (Fin.not_lt_zero i₀ hi₀_lt_max)
        · exact ⟨j, hj⟩
      have hmem_prev : ∀ i : T', i.val ≠ imax → c i • (p i.val - p i₀) ∈ Vsub jmax.castSucc := by
        intro i hi_ne
        by_cases hci : c i = 0
        · rw [hci, zero_smul]
          exact Submodule.zero_mem _
        · have hiNz : i.val ∈ Nz := Finset.mem_filter.mpr ⟨i.property, i.property, hci⟩
          have hi_le : i.val ≤ imax := Finset.le_max' Nz i.val hiNz
          have hi_lt : i.val < jmax.succ := hjmax_eq ▸ lt_of_le_of_ne hi_le hi_ne
          have hi_le_prev : i.val ≤ jmax.castSucc := Fin.le_castSucc_iff.mpr hi_lt
          have hi₀_le_prev : i₀ ≤ jmax.castSucc := Fin.le_castSucc_iff.mpr (hjmax_eq ▸ hi₀_lt_max)
          have hpi : p i.val - f₀ ∈ Vsub jmax.castSucc :=
            hVsub_mono hi_le_prev (Finset.mem_filter.mp (hpH i.val (Finset.mem_of_mem_erase
              i.property))).2.1
          have hpi₀ : p i₀ - f₀ ∈ Vsub jmax.castSucc :=
            hVsub_mono hi₀_le_prev (Finset.mem_filter.mp (hpH i₀ hi₀T)).2.1
          have hdiff : p i.val - p i₀ = (p i.val - f₀) - (p i₀ - f₀) := by abel
          rw [hdiff]
          exact Submodule.smul_mem _ (c i) (Submodule.sub_mem _ hpi hpi₀)
      have hsumV : ∑ i : T', c i • (p i.val - p i₀) = 0 := by
        have h := congrArg Subtype.val hc
        simpa [v] using h
      let imax' : T' := ⟨imax, himax_T'⟩
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset T'))
        (f := fun i : T' ↦ c i • (p i.val - p i₀)) (Finset.mem_univ imax')
      rw [hsumV] at hsplit
      have hrest_mem :
          (∑ i ∈ Finset.univ.erase imax', c i • (p i.val - p i₀)) ∈ Vsub jmax.castSucc := by
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hine : i.val ≠ imax := fun hEq ↦
          (Finset.mem_erase.mp hi).1 (Subtype.ext hEq)
        exact hmem_prev i hine
      have hmax_mem : c imax' • (p imax - p i₀) ∈ Vsub jmax.castSucc := by
        have heq : c imax' • (p imax - p i₀) =
            -(∑ i ∈ Finset.univ.erase imax', c i • (p i.val - p i₀)) :=
          eq_neg_of_add_eq_zero_left hsplit
        rw [heq]
        exact Submodule.neg_mem _ hrest_mem
      have hdiff_mem : p imax - p i₀ ∈ Vsub jmax.castSucc := by
        have hsmul := Submodule.smul_mem _ (c imax')⁻¹ hmax_mem
        simpa [imax', smul_smul, inv_mul_cancel₀ hci_max] using hsmul
      have hi₀_le_prev : i₀ ≤ jmax.castSucc := Fin.le_castSucc_iff.mpr (hjmax_eq ▸ hi₀_lt_max)
      have hpi₀ : p i₀ - f₀ ∈ Vsub jmax.castSucc :=
        hVsub_mono hi₀_le_prev (Finset.mem_filter.mp (hpH i₀ hi₀T)).2.1
      have hpmax_mem : p imax - f₀ ∈ Vsub jmax.castSucc := by
        have heq : p imax - f₀ = (p imax - p i₀) + (p i₀ - f₀) := by abel
        rw [heq]
        exact Submodule.add_mem _ hdiff_mem hpi₀
      have hpmax_not := (Finset.mem_filter.mp (hpH imax (Finset.mem_of_mem_erase himax_T'))).2.2
        jmax.castSucc (hjmax_eq ▸ (Fin.castSucc_lt_succ (i := jmax)))
      exact hpmax_not hpmax_mem
    have hcard_le := hv_li.fintype_card_le_finrank
    rwa [Fintype.card_coe, hT'_card] at hcard_le

end AffineFlagPartition

end Cslib.Code
