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
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate and Affine-Subspace List-Size Bounds for Linear Codes

This module provides self-contained combinatorial and probabilistic list-size upper bounds for
linear codes whose decoding balls are contained in low-dimensional affine subspaces, together with
an affine flag-partition lemma for finite point sets in vector spaces. The proofs here are
original, self-contained formalizations of these general linear-code tools (motivated by
affine-subspace list-size arguments in algebraic list decoding); this module does not claim to
formalize a specific published theorem or code-family endpoint.

Given a linear code `C ≤ (ι → β)` over a field `F` with relative minimum distance at least
`δ ≤ 1`, a received word `y : ι → β`, and an affine subspace `A ⊆ C` of dimension at most `r`:

* **Minimal-certificate bound (closed radius `δ - ε`):** sampling `r` coordinates uniformly at
  random and stopping at the shortest prefix forming a certificate yields a probability
  distribution on minimal certificates of length at most `r` assigning mass at least `ε ^ r` to
  every codeword `f ∈ A` within closed relative Hamming distance `≤ δ - ε` from `y`
  (`Cslib.Code.certificate_pmf_of_finrank_le`). Disjointness of minimal-certificate events yields
  the cardinality bound `⌊(1 / ε) ^ r⌋₊` (`Cslib.Code.encard_affineSubspace_inter_le_of_finrank_le`)
  and combinatorial `(ρ, ⌊(1 / ε) ^ r⌋₊)`-list-decodability for every closed radius `ρ ≤ δ - ε`
  whenever every radius-`ρ` decoding ball is contained in an affine subspace of `C` of dimension
  at most `r` (`Cslib.Code.isListDecodable_of_forall_affineSubspace_finrank_le`).
* **One-dimensional affine-line bound (open radius `(t / (t + 1)) * δ`):** for a one-dimensional
  affine line `A ⊆ C` and any positive integer `t`, double-counting coordinate agreements bounds
  the number of codewords in `A` at relative Hamming distance strictly less than
  `(t / (t + 1)) * δ` by at most `t` (`Cslib.Code.encard_affine_line_inter_lt_le`), giving
  `(ρ, t)`-list-decodability for every closed radius `ρ < (t / (t + 1)) * δ`
  (`Cslib.Code.isListDecodable_affine_line`). The strict inequality is sharp: on the length-`(t+1)`
  repetition code (`δ = 1`), all `t + 1` constant codewords lie at closed distance
  `(t / (t + 1)) * (t + 1) = t` from a word with distinct coordinates.
* **Affine flag partition:** every finite set `S` of at least two vectors in an `r`-dimensional
  affine span admits a partition into `r + 1` nonempty proper subsets such that any cross-section
  of representatives whose pairwise differences lie in a linear subspace `M` has cardinality at
  most `dim M + 1` (`Cslib.Code.exists_affine_flag_partition`).

## Main definitions

* `Cslib.Code.IsCertificateFor`, `Cslib.Code.IsCertificate`, `Cslib.Code.IsMinimalCertificate`:
  coordinate certificates and minimal certificates relative to an affine subspace and received
  word.

## Main results

* `Cslib.Code.certificate_pmf_of_finrank_le`: probability distribution on minimal certificates of
  length at most `r` with mass at least `ε ^ r` per codeword in `A` within closed relative
  distance `δ - ε`.
* `Cslib.Code.encard_affineSubspace_inter_le_of_finrank_le`,
  `Cslib.Code.isListDecodable_of_forall_affineSubspace_finrank_le`: `⌊(1 / ε) ^ r⌋₊` list-size
  bounds at closed relative radius `ρ ≤ δ - ε` for linear codes with low-dimensional affine list
  containment.
* `Cslib.Code.encard_affine_line_inter_lt_le`, `Cslib.Code.isListDecodable_affine_line`:
  tight list-size bound `t` on one-dimensional affine subspaces at open relative radius
  `(t / (t + 1)) * δ` (closed radius `ρ < (t / (t + 1)) * δ`).
* `Cslib.Code.exists_affine_flag_partition`: affine flag partition with cross-section
  independence.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Cslib.Code

/-! ### 1. Coordinate certificates for affine subspaces -/

section Certificates

variable {F ι β : Type*} [Field F] [AddCommGroup β] [Module F β]

/-- A list of coordinates `c : List ι` is a **certificate for `f`** in `A` with respect to `y`
if `f` is the unique element of `A` agreeing with `y` on every coordinate in `c`. -/
def IsCertificateFor (A : AffineSubspace F (ι → β)) (y f : ι → β) (c : List ι) : Prop :=
  {g : ι → β | g ∈ A ∧ ∀ i ∈ c, g i = y i} = {f}

/-- Membership characterization for `IsCertificateFor`. -/
theorem isCertificateFor_iff {A : AffineSubspace F (ι → β)} {y f : ι → β} {c : List ι} :
    IsCertificateFor A y f c ↔ {g : ι → β | g ∈ A ∧ ∀ i ∈ c, g i = y i} = {f} :=
  Iff.rfl

/-- If `c` is a certificate for `f`, then `f ∈ A` and `f` agrees with `y` on every coordinate
in `c`. -/
theorem IsCertificateFor.mem_and_agree {A : AffineSubspace F (ι → β)} {y f : ι → β} {c : List ι}
    (h : IsCertificateFor A y f c) :
    f ∈ A ∧ ∀ i ∈ c, f i = y i := by
  have hmem : f ∈ {g : ι → β | g ∈ A ∧ ∀ i ∈ c, g i = y i} := by
    rw [isCertificateFor_iff.mp h]
    exact Set.mem_singleton f
  exact hmem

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

/-- The single-coordinate restriction `A_i = {f ∈ A | f i = y i}`. -/
private def restrictedAtCoord (A : AffineSubspace F (ι → β)) (y : ι → β) (i : ι) :
    AffineSubspace F (ι → β) :=
  A ⊓ AffineSubspace.mk' y (LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ι ↦ β) i))

private theorem mem_restrictedAtCoord {A : AffineSubspace F (ι → β)} {y : ι → β} {i : ι}
    {f : ι → β} :
    f ∈ restrictedAtCoord A y i ↔ f ∈ A ∧ f i = y i := by
  simp only [restrictedAtCoord, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk', vsub_eq_sub,
    LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, sub_eq_zero]

private theorem direction_restrictedAtCoord_le (A : AffineSubspace F (ι → β)) (y : ι → β) (i : ι) :
    (restrictedAtCoord A y i).direction ≤
      A.direction ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ι ↦ β) i) := by
  rcases Set.eq_empty_or_nonempty (restrictedAtCoord A y i : Set (ι → β)) with hempty | ⟨f₀, hf₀⟩
  · have hbot : restrictedAtCoord A y i = ⊥ := by
      ext f
      simp [← SetLike.mem_coe, hempty]
    rw [hbot, AffineSubspace.direction_bot]
    exact bot_le
  · intro v hv
    have ⟨hf₀A, hf₀i⟩ := mem_restrictedAtCoord.mp hf₀
    have ⟨hvA, hvi⟩ := mem_restrictedAtCoord.mp (AffineSubspace.vadd_mem_of_mem_direction hv hf₀)
    refine ⟨by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hvA hf₀A, ?_⟩
    change v i = 0
    simp only [vadd_eq_add, Pi.add_apply] at hvi
    exact add_eq_right.mp (hf₀i ▸ hvi)

private theorem isCertificateFor_cons_iff {A : AffineSubspace F (ι → β)} {y f : ι → β}
    {i : ι} {l : List ι} :
    IsCertificateFor A y f (i :: l) ↔ IsCertificateFor (restrictedAtCoord A y i) y f l := by
  have hset : {g : ι → β | g ∈ A ∧ ∀ j ∈ i :: l, g j = y j} =
      {g : ι → β | g ∈ restrictedAtCoord A y i ∧ ∀ j ∈ l, g j = y j} := by
    ext g
    simp only [Set.mem_ofPred_eq, mem_restrictedAtCoord, List.mem_cons, forall_eq_or_imp]
    tauto
  rw [isCertificateFor_iff, isCertificateFor_iff, hset]

/-- Given a tuple `seq : Fin r → ι` of coordinates, selects `some ((List.ofFn seq).take a₀)` where
`a₀ ≤ r` is the smallest prefix length forming a certificate for `(A, y)`, or `none` if no prefix
is a certificate. -/
private def minimalCertPrefix (A : AffineSubspace F (ι → β)) (y : ι → β) {r : ℕ}
    (seq : Fin r → ι) : Option (List ι) :=
  open Classical in
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun a ↦
    IsCertificate A y ((List.ofFn seq).take a)
  if h : S.Nonempty then some ((List.ofFn seq).take (S.min' h)) else none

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
    have ha₀_le : a₀ ≤ r :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha₀_mem).1)
    have ha₀_cert : IsCertificate A y ((List.ofFn seq).take a₀) := (Finset.mem_filter.mp ha₀_mem).2
    have hlen : ((List.ofFn seq).take a₀).length = a₀ := by
      rw [List.length_take, List.length_ofFn, min_eq_left ha₀_le]
    refine ⟨isMinimalCertificate_iff.mpr ⟨ha₀_cert, ?_⟩, by omega⟩
    intro a' ha' hcert'
    rw [hlen] at ha'
    rw [List.take_take, min_eq_left ha'.le] at hcert'
    have hmin_le : a₀ ≤ a' :=
      Finset.min'_le S a' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcert'⟩)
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
  have hf_mem : f ∈ {g : ι → β | g ∈ A ∧ ∀ i ∈ c, g i = y i} := by
    obtain ⟨hfA, hf_agree⟩ := hcert.mem_and_agree
    refine ⟨hfA, fun i hi ↦ hf_agree i ?_⟩
    have hc_eq : c = ((List.ofFn seq).take a).take a₀ := by
      dsimp only [c]
      rw [List.take_take, min_eq_left ha₀_le_a]
    exact List.mem_of_mem_take (hc_eq ▸ hi)
  rw [isCertificateFor_iff.mp hf'] at hf_mem
  obtain rfl : f = f' := Set.mem_singleton_iff.mp hf_mem
  exact ⟨c, hmin, hmin_cert, hf', hlen⟩

private def goodCertTuples [Fintype ι] (A : AffineSubspace F (ι → β)) (y f : ι → β) (r : ℕ) :
    Finset (Fin r → ι) :=
  open Classical in
  Finset.univ.filter fun seq : Fin r → ι ↦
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
  obtain rfl : c₁ = c₂ := Option.some.inj (hmin₁.symm.trans hmin₂)
  exact hne (hc₁.unique hc₂)

private theorem goodCertTuples_eq_univ_of_finrank_eq_zero [Fintype ι] [Module.Finite F β]
    {A : AffineSubspace F (ι → β)} {y f : ι → β} {r : ℕ}
    (hdim0 : Module.finrank F A.direction = 0) (hfA : f ∈ A) :
    goodCertTuples A y f r = Finset.univ := by
  classical
  have hdir_bot : A.direction = ⊥ := Submodule.finrank_eq_zero.mp hdim0
  have hA_eq : {g : ι → β | g ∈ A} = {f} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ hfA⟩
    have hv : g -ᵥ f ∈ A.direction := AffineSubspace.vsub_mem_direction hg hfA
    rw [hdir_bot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
    exact hv
  ext seq
  simp only [goodCertTuples, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine ⟨0, Nat.zero_le r, ?_⟩
  rw [List.take_zero, isCertificateFor_iff]
  simpa only [List.not_mem_nil, false_implies, implies_true, and_true] using hA_eq

private theorem card_goodCertTuples_ge [Fintype ι] [Nonempty ι] [DecidableEq β] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (y : ι → β) :
    ∀ (r : ℕ) (A : AffineSubspace F (ι → β)),
      (A : Set (ι → β)) ⊆ C →
      Module.finrank F A.direction ≤ r →
      ∀ f ∈ A, (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ) →
        (ε * (Fintype.card ι : ℝ)) ^ r ≤ ((goodCertTuples A y f r).card : ℝ) := by
  classical
  intro r
  induction r with
  | zero =>
    intro A _ hAdim f hfA _
    rw [goodCertTuples_eq_univ_of_finrank_eq_zero (Nat.le_zero.mp hAdim) hfA,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ r ih =>
    intro A hAsub hAdim f hfA hfB
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hε_le_one : ε ≤ 1 := by
      have hnonneg : (0 : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ) :=
        le_trans (Nat.cast_nonneg _) hfB
      have hδε : 0 ≤ δ - ε := nonneg_of_mul_nonneg_left hnonneg hn_pos
      linarith
    by_cases hdim0 : Module.finrank F A.direction = 0
    · rw [goodCertTuples_eq_univ_of_finrank_eq_zero hdim0 hfA,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · have hdir_ne_bot : A.direction ≠ ⊥ := fun hbot ↦ hdim0 (by rw [hbot, finrank_bot])
      obtain ⟨v, hv_dir, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
      let f' : ι → β := v +ᵥ f
      have hf'A : f' ∈ A := AffineSubspace.vadd_mem_of_mem_direction hv_dir hfA
      have hf'_ne : f' ≠ f := fun hEq ↦ hv0 (by simpa [f', vadd_eq_add] using hEq)
      have hdist_ff' : δ * (Fintype.card ι : ℝ) ≤ (hammingDist f' f : ℝ) := by
        rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
        exact hdist (f - f') (Submodule.sub_mem C (hAsub hfA) (hAsub hf'A))
          (sub_ne_zero.mpr hf'_ne.symm)
      let G : Finset ι := Finset.univ.filter fun i : ι ↦ f i = y i ∧ f' i ≠ f i
      have hG_ge : ε * (Fintype.card ι : ℝ) ≤ (G.card : ℝ) := by
        have hsub : (Finset.univ.filter fun i : ι ↦ f i = y i) ⊆
            G ∪ (Finset.univ.filter fun i : ι ↦ f' i = f i) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          by_cases hfi : f' i = f i
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2, hfi⟩)
        have hfy : ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) +
            (hammingDist f y : ℝ) = (Fintype.card ι : ℝ) := by
          exact_mod_cast card_filter_eq_add_hammingDist f y
        have hff' : ((Finset.univ.filter fun i : ι ↦ f' i = f i).card : ℝ) +
            (hammingDist f' f : ℝ) = (Fintype.card ι : ℝ) := by
          exact_mod_cast card_filter_eq_add_hammingDist f' f
        have hcard_leR : ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) ≤
            (G.card : ℝ) + ((Finset.univ.filter fun i : ι ↦ f' i = f i).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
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
        rw [List.ofFn_succ, List.take_succ_cons]
        have hhead : consFun i seq' 0 = i := by simp [consFun]
        have htail : (fun j : Fin r ↦ consFun i seq' j.succ) = seq' := by
          ext j
          simp [consFun]
        rw [hhead, htail, isCertificateFor_cons_iff]
        exact ha_cert
      have hcons_inj : ∀ i : ι, Function.Injective (consFun i) := fun i s₁ s₂ h ↦ by
        ext j
        simpa [consFun] using congr_fun h j.succ
      have hdim_drop : ∀ i ∈ G, Module.finrank F (restrictedAtCoord A y i).direction ≤ r := by
        intro i hiG
        have hi_diff : f' i ≠ f i := (Finset.mem_filter.mp hiG).2.2
        have hdir_lt : (restrictedAtCoord A y i).direction < A.direction := by
          refine lt_of_le_of_ne ((direction_restrictedAtCoord_le A y i).trans inf_le_left)
            fun hEq ↦ ?_
          have hv_ker : v i = 0 := (direction_restrictedAtCoord_le A y i (hEq ▸ hv_dir)).2
          exact hi_diff (by simp [f', vadd_eq_add, hv_ker])
        have hlt := Submodule.finrank_lt_finrank_of_lt hdir_lt
        omega
      calc (ε * (Fintype.card ι : ℝ)) ^ (r + 1)
          = (ε * (Fintype.card ι : ℝ)) * (ε * (Fintype.card ι : ℝ)) ^ r := pow_succ' _ r
        _ ≤ (G.card : ℝ) * (ε * (Fintype.card ι : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_right hG_ge (by positivity)
        _ = ∑ _i ∈ G, (ε * (Fintype.card ι : ℝ)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ G, ((goodCertTuples (restrictedAtCoord A y i) y f r).card : ℝ) :=
            Finset.sum_le_sum fun i hiG ↦ ih (restrictedAtCoord A y i)
              (fun _ hx ↦ hAsub (mem_restrictedAtCoord.mp hx).1) (hdim_drop i hiG) f
              (mem_restrictedAtCoord.mpr ⟨hfA, (Finset.mem_filter.mp hiG).2.1⟩) hfB
        _ = (S_big.card : ℝ) := by
            rw [Finset.card_biUnion hdisj, Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.card_image_of_injective _ (hcons_inj i)]
        _ ≤ ((goodCertTuples A y f (r + 1)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hS_sub)

end Certificates

/-! ### 2. Minimal-certificate list-size bounds for linear codes -/

section CertificateBounds

variable {F ι β : Type*} [Field F] [Fintype ι] [AddCommGroup β] [Module F β] [DecidableEq β]

/-- **Probability distribution on minimal certificates**: for a linear code `C ≤ (ι → β)` of
relative minimum distance at least `δ ≤ 1`, `0 < ε`, and an affine subspace `A ⊆ C` of dimension
at most `r`, whenever `{f ∈ A | hammingDist f y ≤ (δ - ε) * |ι|}` is nonempty, there exists a
probability distribution `μ : PMF {c : List ι // IsMinimalCertificate A y c ∧ c.length ≤ r}`
assigning total mass at least `ε ^ r` to the certificates of each codeword `f ∈ A` within closed
relative Hamming distance `δ - ε` from `y`. -/
theorem certificate_pmf_of_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)}
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (y : ι → β)
    (hAne : {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ)}.Nonempty) :
    ∃ μ : PMF {c : List ι // IsMinimalCertificate A y c ∧ c.length ≤ r},
      ∀ f ∈ (A : Set (ι → β)), (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ) →
        ENNReal.ofReal (ε ^ r) ≤
          ∑' c : {c : {c : List ι // IsMinimalCertificate A y c ∧ c.length ≤ r} //
            IsCertificateFor A y f c.val}, μ c.val := by
  classical
  obtain ⟨f₀, hf₀A, hf₀B⟩ := hAne
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard0 := card_goodCertTuples_ge hε0 hδ1 hdist y r A hAsub hAdim f₀ hf₀A hf₀B
  have hpos0 : 0 < (goodCertTuples A y f₀ r).card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (pow_pos (mul_pos hε0 hn_pos) r) hcard0)
  obtain ⟨seq₀, hseq₀⟩ := Finset.card_pos.mp hpos0
  rw [goodCertTuples, Finset.mem_filter] at hseq₀
  obtain ⟨a₀, ha₀r, hcert₀⟩ := hseq₀.2
  obtain ⟨c₀, _, hc₀_min, _, hc₀_len⟩ := minimalCertPrefix_of_prefix_certFor ha₀r hcert₀
  let U : PMF (Fin r → ι) := Cslib.Probability.PMF.uniformOfFintype (Fin r → ι)
  let Cert := {c : List ι // IsMinimalCertificate A y c ∧ c.length ≤ r}
  let toCert : (Fin r → ι) → Cert := fun seq ↦
    match h : minimalCertPrefix A y seq with
    | some c => ⟨c, minimalCertPrefix_eq_some_spec h⟩
    | none => ⟨c₀, hc₀_min, hc₀_len⟩
  refine ⟨U.map toCert, fun f hfA hfB ↦ ?_⟩
  have hcard_ge := card_goodCertTuples_ge hε0 hδ1 hdist y r A hAsub hAdim f hfA hfB
  have hseq_mem : ∀ seq ∈ goodCertTuples A y f r,
      ∃ c : {c : Cert // IsCertificateFor A y f c.val}, toCert seq = c.val := by
    intro seq hseq
    rw [goodCertTuples, Finset.mem_filter] at hseq
    obtain ⟨a, har, hcert⟩ := hseq.2
    obtain ⟨c, hmin, hmc, hcf, hlen⟩ := minimalCertPrefix_of_prefix_certFor har hcert
    refine ⟨⟨⟨c, hmc, hlen⟩, hcf⟩, ?_⟩
    simp only [toCert]
    split
    · rename_i c' hc'
      exact Subtype.ext (Option.some.inj (hc'.symm.trans hmin))
    · rename_i hnone
      cases hnone.symm.trans hmin
  simp_rw [PMF.map_apply]
  rw [tsum_comm, tsum_fintype]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := goodCertTuples A y f r)
    fun _ ↦ zero_le)
  refine le_trans ?_ (Finset.sum_le_sum (f := fun seq ↦ U seq) fun seq hseq ↦ ?_)
  · have hU_val : ∀ seq : Fin r → ι, U seq = ((Fintype.card ι ^ r : ℕ) : ℝ≥0∞)⁻¹ := fun seq ↦ by
      simp [U, Fintype.card_fin]
    simp_rw [hU_val, Finset.sum_const, nsmul_eq_mul]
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

private theorem finset_card_le_of_affineSubspace_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)}
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (y : ι → β) {S : Finset (ι → β)}
    (hS : (S : Set (ι → β)) ⊆ {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ)}) :
    (S.card : ℝ) ≤ (1 / ε) ^ r := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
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
        = ∑ _f ∈ S, (ε * (Fintype.card ι : ℝ)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, ((goodCertTuples A y f r).card : ℝ) :=
            Finset.sum_le_sum fun f hf ↦
              card_goodCertTuples_ge hε0 hδ1 hdist y r A hAsub hAdim f (hS hf).1 (hS hf).2
  have hcomb : (S.card : ℝ) * (ε ^ r * (Fintype.card ι : ℝ) ^ r) ≤ (Fintype.card ι : ℝ) ^ r := by
    rw [← mul_pow]
    exact hsum_ge.trans hsum_leR
  have hmul : (S.card : ℝ) * ε ^ r ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hn_pos r)
    simpa [mul_assoc] using hcomb
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ (pow_pos hε0 r)]
  exact hmul

/-- **Certificate list-size bound inside an affine subspace**: if `C ≤ (ι → β)` is a linear code
with relative minimum distance at least `δ ≤ 1` and `A ⊆ C` is an affine subspace of dimension at
most `r`, then for any `0 < ε` and received word `y`, the closed relative Hamming ball of radius
`δ - ε` around `y` meets `A` in at most `⌊(1 / ε) ^ r⌋₊` codewords. -/
theorem encard_affineSubspace_inter_le_of_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)}
    (hAsub : (A : Set (ι → β)) ⊆ C) (hAdim : Module.finrank F A.direction ≤ r)
    (y : ι → β) :
    {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) ≤ (δ - ε) * (Fintype.card ι : ℝ)}.encard ≤ ⌊(1 / ε) ^ r⌋₊ :=
  Set.encard_le_coe_iff_forall_finset.mpr fun _ hS ↦
    Nat.le_floor <| finset_card_le_of_affineSubspace_finrank_le hε0 hδ1 hdist hAsub hAdim y hS

/-- **Combinatorial list-decodability from affine containment**: if a linear code `C` of relative
minimum distance at least `δ ≤ 1` has every closed relative Hamming ball of radius `ρ ≤ δ - ε`
contained in an affine subspace `A ⊆ C` of dimension at most `r`, then `C` is
`(ρ, ⌊(1 / ε) ^ r⌋₊)`-list-decodable in the sense of `Cslib.Code.IsListDecodable`. -/
theorem isListDecodable_of_forall_affineSubspace_finrank_le [Nonempty ι] [Module.Finite F β]
    {C : Submodule F (ι → β)} {δ ε ρ : ℝ} {r : ℕ}
    (hε0 : 0 < ε) (hδ1 : δ ≤ 1) (hρ : ρ ≤ δ - ε)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    (haff : ∀ y : ι → β, ∃ A : AffineSubspace F (ι → β),
      (A : Set (ι → β)) ⊆ C ∧ Module.finrank F A.direction ≤ r ∧
      {c ∈ (C : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆ A) :
    IsListDecodable (C : Set (ι → β)) ρ ⌊(1 / ε) ^ r⌋₊ := by
  intro y
  obtain ⟨A, hAsub, hAdim, hLsub⟩ := haff y
  have hsub : {c ∈ (C : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆
      {f ∈ (A : Set (ι → β)) | (hammingDist f y : ℝ) ≤ (δ - ε) * Fintype.card ι} :=
    fun _ hc ↦ ⟨hLsub hc, hc.2.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))⟩
  exact (Set.encard_le_encard hsub).trans
    (encard_affineSubspace_inter_le_of_finrank_le hε0 hδ1 hdist hAsub hAdim y)

end CertificateBounds

/-! ### 3. One-dimensional affine-line list-size bound for linear codes -/

section AffineLineBound

variable {F ι β : Type*} [Field F] [Fintype ι] [AddCommGroup β] [Module F β] [DecidableEq β]

/-- **One-dimensional affine-line list-size bound**: if `C ≤ (ι → β)` is a linear code with
relative minimum distance at least `δ` and `A ⊆ C` is a one-dimensional affine subspace, then for
every integer `t ≥ 1` and received word `y`, strictly fewer than `(t / (t + 1)) * δ` relative
Hamming distance from `y` contains at most `t` codewords of `A`. -/
theorem encard_affine_line_inter_lt_le
    {C : Submodule F (ι → β)} {δ : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)} (hAsub : (A : Set (ι → β)) ⊆ C)
    (hAdim : Module.finrank F A.direction = 1) (y : ι → β) :
    {f ∈ (A : Set (ι → β)) |
      (hammingDist f y : ℝ) < (t : ℝ) / ((t : ℝ) + 1) * δ * (Fintype.card ι : ℝ)}.encard ≤ t := by
  classical
  let ρ : ℝ := (t : ℝ) / ((t : ℝ) + 1) * δ
  refine Set.encard_le_coe_iff_forall_finset.mpr fun S hSsub ↦ ?_
  by_cases hS1 : S.card ≤ 1
  · omega
  obtain ⟨f₀, f₁, hf₀S, hf₁S, hf₀₁⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hf₀A : f₀ ∈ A := (hSsub (Finset.mem_coe.mpr hf₀S)).1
  have hf₁A : f₁ ∈ A := (hSsub (Finset.mem_coe.mpr hf₁S)).1
  have hρn_pos : 0 < ρ * (Fintype.card ι : ℝ) :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (hSsub (Finset.mem_coe.mpr hf₀S)).2
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h ↦ by simp [h] at hρn_pos
  have hδ_pos : 0 < δ :=
    pos_of_mul_pos_right (pos_of_mul_pos_left hρn_pos hn_pos.le)
      (by positivity : (0 : ℝ) ≤ (t : ℝ) / ((t : ℝ) + 1))
  -- All pairwise differences in a 1-dimensional affine subspace have the same support.
  have hdir_span : ∀ f ∈ A, ∀ g ∈ A, f ≠ g → ∀ i : ι, f i = g i ↔ f₁ i = f₀ i := by
    intro f hf g hg hfg i
    have hv₀ : f₁ -ᵥ f₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hf₁A hf₀A
    have hv₀_ne : f₁ -ᵥ f₀ ≠ 0 := vsub_ne_zero.mpr hf₀₁.symm
    have : Module.Finite F A.direction := Module.finite_of_finrank_pos (by omega)
    have hspan_v₀ : F ∙ (⟨f₁ -ᵥ f₀, hv₀⟩ : A.direction) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_singleton (by simpa using hv₀_ne), hAdim]
    have hfg_dir : (⟨f -ᵥ g, AffineSubspace.vsub_mem_direction hf hg⟩ : A.direction) ∈
        F ∙ (⟨f₁ -ᵥ f₀, hv₀⟩ : A.direction) := by rw [hspan_v₀]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfg_dir
    have hc_eq : c • (f₁ - f₀) = f - g := by simpa [vsub_eq_sub] using congrArg Subtype.val hc
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hc_eq
      exact hfg (sub_eq_zero.mp hc_eq.symm)
    have hi : c • (f₁ i - f₀ i) = f i - g i := by simpa using congr_fun hc_eq i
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
      exact hne_i <| (hdir_span a (hSsub (Finset.mem_coe.mpr ha.1)).1
        b (hSsub (Finset.mem_coe.mpr hb.1)).1 hab i).mp (ha.2.trans hb.2.symm)
  -- Double-count pairs `(f, i) ∈ S × ι` with `f i = y i`.
  have hdouble :
      ∑ f ∈ S, (Finset.univ.filter fun i : ι ↦ f i = y i).card =
        ∑ i : ι, (S.filter fun f ↦ f i = y i).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlower : (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ)) <
      ∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) := by
    calc (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ))
        = ∑ _f ∈ S, ((1 - ρ) * (Fintype.card ι : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨f₀, hf₀S⟩ fun f hf ↦ ?_
            have hpart : ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ) +
                (hammingDist f y : ℝ) = (Fintype.card ι : ℝ) := by
              exact_mod_cast card_filter_eq_add_hammingDist f y
            linarith [(hSsub (Finset.mem_coe.mpr hf)).2]
  have hupper_nat :
      ∑ i : ι, (S.filter fun f ↦ f i = y i).card ≤
        agreeSet.card * S.card + (Fintype.card ι - agreeSet.card) := by
    calc ∑ i : ι, (S.filter fun f ↦ f i = y i).card
        ≤ ∑ i : ι, (if i ∈ agreeSet then S.card else 1) := Finset.sum_le_sum fun i _ ↦ hcol_le i
      _ = agreeSet.card * S.card + (Fintype.card ι - agreeSet.card) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
              mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
              (fun i : ι ↦ i ∈ agreeSet)
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hcomp
            omega
  have hagree_le : (agreeSet.card : ℝ) ≤ (1 - δ) * (Fintype.card ι : ℝ) := by
    have hd : δ * (Fintype.card ι : ℝ) ≤ (hammingDist f₁ f₀ : ℝ) := by
      rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
      exact hdist (f₀ - f₁) (Submodule.sub_mem C (hAsub hf₀A) (hAsub hf₁A)) (sub_ne_zero.mpr hf₀₁)
    have hpartR : (agreeSet.card : ℝ) + (hammingDist f₁ f₀ : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast card_filter_eq_add_hammingDist f₁ f₀
    linarith
  have hupperR :
      (∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ)) ≤
        (agreeSet.card : ℝ) * ((S.card : ℝ) - 1) + (Fintype.card ι : ℝ) := by
    have hdoubleR :
        (∑ f ∈ S, ((Finset.univ.filter fun i : ι ↦ f i = y i).card : ℝ)) =
          ∑ i : ι, ((S.filter fun f ↦ f i = y i).card : ℝ) := by exact_mod_cast hdouble
    have hle_n : agreeSet.card ≤ Fintype.card ι := by
      simpa [Finset.card_univ] using Finset.card_le_univ agreeSet
    have hcast :
        (∑ i : ι, ((S.filter fun f ↦ f i = y i).card : ℝ)) ≤
          (agreeSet.card : ℝ) * (S.card : ℝ) + ((Fintype.card ι : ℝ) - (agreeSet.card : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hupper_nat
      rwa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle_n] at h
    linarith
  have hS_sub_nonneg : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.card)
    linarith
  have hcomb : (S.card : ℝ) * ((1 - ρ) * (Fintype.card ι : ℝ)) <
      (1 - δ) * (Fintype.card ι : ℝ) * ((S.card : ℝ) - 1) + (Fintype.card ι : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hagree_le hS_sub_nonneg]
  have hcancel_δ : (S.card : ℝ) - 1 < (S.card : ℝ) * ((t : ℝ) / ((t : ℝ) + 1)) := by
    have hdiv_n : (S.card : ℝ) * (1 - ρ) < (1 - δ) * ((S.card : ℝ) - 1) + 1 := by nlinarith
    dsimp only [ρ] at hdiv_n
    nlinarith
  have hS_lt_real : (S.card : ℝ) < (t : ℝ) + 1 := by
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have h := mul_lt_mul_of_pos_right hcancel_δ ht1_pos
    field_simp [ht1_pos.ne'] at h
    linarith
  have hS_lt : S.card < t + 1 := by exact_mod_cast hS_lt_real
  omega

/-- Closed-ball `Cslib.Code.IsListDecodable` corollary for a one-dimensional affine subspace of a
linear code with relative minimum distance at least `δ`: for every `t ≥ 1` and
`ρ < (t / (t + 1)) * δ`, `A` is `(ρ, t)`-list-decodable. -/
theorem isListDecodable_affine_line
    {C : Submodule F (ι → β)} {δ ρ : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hρ : ρ < (t : ℝ) / ((t : ℝ) + 1) * δ)
    (hdist : ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ))
    {A : AffineSubspace F (ι → β)} (hAsub : (A : Set (ι → β)) ⊆ C)
    (hAdim : Module.finrank F A.direction = 1) :
    IsListDecodable (A : Set (ι → β)) ρ t := by
  have hdir_ne_bot : A.direction ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hAdim
    omega
  obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne_bot
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hv0 (funext fun i ↦ isEmptyElim i)
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro y
  have hsub : {c ∈ (A : Set (ι → β)) | (hammingDist c y : ℝ) ≤ ρ * Fintype.card ι} ⊆
      {f ∈ (A : Set (ι → β)) |
        (hammingDist f y : ℝ) < (t : ℝ) / ((t : ℝ) + 1) * δ * (Fintype.card ι : ℝ)} :=
    fun _ ⟨hcA, hcdist⟩ ↦ ⟨hcA, lt_of_le_of_lt hcdist (mul_lt_mul_of_pos_right hρ hn_pos)⟩
  exact (Set.encard_le_encard hsub).trans
    (encard_affine_line_inter_lt_le ht hdist hAsub hAdim y)

end AffineLineBound

/-! ### 4. Affine flag partition with cross-section independence -/

section AffineFlagPartition

/-- Cross-sections of a monotone flag partition have linearly independent differences from their
minimum-level representative. -/
private theorem linearIndependent_flag_crossSection {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Vsub : Fin (r + 1) → Submodule F V}
    (hmono : ∀ {i₁ i₂ : Fin (r + 1)}, i₁ ≤ i₂ → Vsub i₁ ≤ Vsub i₂)
    {f₀ : V} {T : Finset (Fin (r + 1))} (hTne : T.Nonempty)
    {p : Fin (r + 1) → V} {M : Submodule F V}
    (hp_in : ∀ i ∈ T, p i - f₀ ∈ Vsub i)
    (hp_not : ∀ i ∈ T, ∀ i' : Fin (r + 1), i' < i → p i - f₀ ∉ Vsub i')
    (hpM : ∀ i ∈ T, ∀ j ∈ T, p i - p j ∈ M) :
    let i₀ := T.min' hTne
    let T' := T.erase i₀
    LinearIndependent F (fun i : T' ↦
      (⟨p i.val - p i₀, hpM i.val (Finset.mem_of_mem_erase i.property) i₀
        (Finset.min'_mem T hTne)⟩ : M)) := by
  classical
  intro i₀ T'
  have hi₀T : i₀ ∈ T := Finset.min'_mem T hTne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  let Nz : Finset T' := Finset.univ.filter fun i : T' ↦ c i ≠ 0
  have hNz_ne : Nz.Nonempty := by
    obtain ⟨i, hci⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
  let imax : T' := Nz.max' hNz_ne
  have hci_max : c imax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Nz hNz_ne)).2
  have hi₀_lt_max : i₀ < imax.val :=
    lt_of_le_of_ne (Finset.min'_le T imax.val (Finset.mem_of_mem_erase imax.property))
      (Finset.mem_erase.mp imax.property).1.symm
  obtain ⟨jmax, hjmax_eq⟩ : ∃ j : Fin r, imax.val = j.succ := by
    rcases Fin.eq_zero_or_eq_succ imax.val with h0 | ⟨j, hj⟩
    · exact False.elim (Fin.not_lt_zero i₀ (h0 ▸ hi₀_lt_max))
    · exact ⟨j, hj⟩
  have hi₀_le_prev : i₀ ≤ jmax.castSucc := Fin.le_castSucc_iff.mpr (hjmax_eq ▸ hi₀_lt_max)
  have hpi₀ : p i₀ - f₀ ∈ Vsub jmax.castSucc := hmono hi₀_le_prev (hp_in i₀ hi₀T)
  have hmem_prev : ∀ i : T', i ≠ imax → c i • (p i.val - p i₀) ∈ Vsub jmax.castSucc := by
    intro i hi_ne
    by_cases hci : c i = 0
    · rw [hci, zero_smul]
      exact Submodule.zero_mem _
    · have hi_le_prev : i.val ≤ jmax.castSucc :=
        Fin.le_castSucc_iff.mpr <| hjmax_eq ▸ lt_of_le_of_ne
          (Finset.le_max' Nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
          (Subtype.coe_ne_coe.mpr hi_ne)
      have hpi : p i.val - f₀ ∈ Vsub jmax.castSucc :=
        hmono hi_le_prev (hp_in i.val (Finset.mem_of_mem_erase i.property))
      rw [show p i.val - p i₀ = (p i.val - f₀) - (p i₀ - f₀) by abel]
      exact Submodule.smul_mem _ (c i) (Submodule.sub_mem _ hpi hpi₀)
  have hsumV : ∑ i : T', c i • (p i.val - p i₀) = 0 := by
    simpa using congrArg Subtype.val hc
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset T'))
    (f := fun i : T' ↦ c i • (p i.val - p i₀)) (Finset.mem_univ imax)
  rw [hsumV] at hsplit
  have hrest_mem :
      (∑ i ∈ Finset.univ.erase imax, c i • (p i.val - p i₀)) ∈ Vsub jmax.castSucc :=
    Submodule.sum_mem _ fun i hi ↦ hmem_prev i (Finset.mem_erase.mp hi).1
  have hmax_mem : c imax • (p imax.val - p i₀) ∈ Vsub jmax.castSucc := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact Submodule.neg_mem _ hrest_mem
  have hdiff_mem : p imax.val - p i₀ ∈ Vsub jmax.castSucc := by
    simpa [smul_smul, inv_mul_cancel₀ hci_max] using Submodule.smul_mem _ (c imax)⁻¹ hmax_mem
  have hpmax_mem : p imax.val - f₀ ∈ Vsub jmax.castSucc := by
    rw [show p imax.val - f₀ = (p imax.val - p i₀) + (p i₀ - f₀) by abel]
    exact Submodule.add_mem _ hdiff_mem hpi₀
  exact hp_not imax.val (Finset.mem_of_mem_erase imax.property) jmax.castSucc
    (hjmax_eq ▸ Fin.castSucc_lt_succ (i := jmax)) hpmax_mem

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
    have hv_mem : f₁ -ᵥ f₀ ∈ A.direction :=
      hdir_eq ▸ vsub_mem_vectorSpan F (Finset.mem_coe.mpr hf₁S) (Finset.mem_coe.mpr hf₀S)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨f₁ -ᵥ f₀, hv_mem⟩, by simpa using vsub_ne_zero.mpr hf₀₁.symm⟩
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
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eB j).property, fun hv ↦ ⟨eB.symm ⟨v, hv⟩, by simp [g]⟩⟩
    rw [hrange, hspanB]
  let Vsub : Fin (r + 1) → Submodule F V := fun i ↦
    Submodule.span F {v | ∃ j : Fin r, (j : ℕ) < (i : ℕ) ∧ g j = v}
  have hVsub_mono : ∀ {i₁ i₂ : Fin (r + 1)}, i₁ ≤ i₂ → Vsub i₁ ≤ Vsub i₂ :=
    fun hle ↦ Submodule.span_mono fun _ ⟨j, hj, hv⟩ ↦ ⟨j, lt_of_lt_of_le hj hle, hv⟩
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
      refine ⟨j', ⟨Set.mem_univ _, fun hEq ↦ ?_⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hEq
      subst hEq
      exact lt_irrefl _ hj'
    exact (linearIndependent_iff_notMem_span.mp hg_li j) (Submodule.span_mono hset hmem)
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
    refine ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
    have hx_dir : x - f₀ ∈ Vsub (Fin.last r) := by
      rw [hVsub_top, ← hspanD]
      exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxS, rfl⟩
    let I : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ x - f₀ ∈ Vsub i
    have hIne : I.Nonempty := ⟨Fin.last r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_dir⟩⟩
    let i₀ : Fin (r + 1) := I.min' hIne
    refine ⟨i₀, hxS, (Finset.mem_filter.mp (Finset.min'_mem I hIne)).2, fun i' hi' hmem' ↦ ?_⟩
    exact not_lt_of_ge (Finset.min'_le I i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem'⟩)) hi'
  have hne_all : ∀ i : Fin (r + 1), (H i).Nonempty := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact ⟨f₀, Finset.mem_filter.mpr ⟨hf₀S, sub_self f₀ ▸ Submodule.zero_mem _,
        fun i' hi' ↦ False.elim (Fin.not_lt_zero i' hi')⟩⟩
    · obtain ⟨x, hxS, hgx⟩ := hg_memD j
      dsimp only at hgx
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, ?_, fun i' hi' hmem' ↦ ?_⟩⟩
      · rw [hgx]
        exact Submodule.subset_span ⟨j, by simp, rfl⟩
      · exact hg_not_mem_prev j (hgx ▸ hVsub_mono (Fin.le_castSucc_iff.mpr hi') hmem')
  refine ⟨h1_le_r, H, hdisj, hunion, hne_all, ?_, ?_⟩
  · intro i
    have hsum : ∑ k : Fin (r + 1), (H k).card = S.card := by
      rw [← Finset.card_biUnion hdisj, hunion]
    obtain ⟨k, hki⟩ : ∃ k : Fin (r + 1), k ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨Fin.last r, fun h ↦ by
          have hv : (Fin.last r : ℕ) = 0 := congrArg Fin.val (h.trans hi0)
          simp only [Fin.val_last] at hv
          omega⟩
      · exact ⟨0, Ne.symm hi0⟩
    have hpair : (H i).card + (H k).card ≤ ∑ j : Fin (r + 1), (H j).card := by
      have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ (H j).card)
        (Finset.subset_univ ({i, k} : Finset (Fin (r + 1))))
      rwa [Finset.sum_pair hki.symm] at hle
    have hk_pos : 1 ≤ (H k).card := Finset.card_pos.mpr (hne_all k)
    omega
  · intro T p M hpH hpM
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    have hv_li := linearIndependent_flag_crossSection hVsub_mono hTne
      (fun i hi ↦ (Finset.mem_filter.mp (hpH i hi)).2.1)
      (fun i hi ↦ (Finset.mem_filter.mp (hpH i hi)).2.2) hpM
    have hcard_le := hv_li.fintype_card_le_finrank
    rwa [Fintype.card_coe, Finset.card_erase_of_mem (Finset.min'_mem T hTne)] at hcard_le

end AffineFlagPartition

end Cslib.Code
