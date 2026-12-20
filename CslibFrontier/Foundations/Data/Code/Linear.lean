/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Parity.Complete
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear codes, rate, puncturing, shortening, and parity extension

A *linear code* is a submodule `C` of the words `ι → M`, usually with `M = F` a field
[MacWilliams and Sloane, Chapter 1][MacWilliamsSloane1977]. The Hamming distance between two words
is the Hamming weight `hammingNorm` of their difference, and the difference of two codewords is a
codeword, so the minimum distance of a linear code is the least weight of a nonzero codeword
(`Cslib.Code.le_minDist_iff_hammingNorm`, `Cslib.Code.minDist_eq_iInf_hammingNorm`).

Plotkin's `(u | u + v)` construction puts a word `u` of a code `C₁` beside `u + v` for a word `v`
of a code `C₂`, both of length `n`, giving words of length `2 n` on `ι ⊕ ι`. When `v` is fixed the
distance doubles, and otherwise it is at least the distance between the `v`s, so the new code has
minimum distance exactly `min (2 d₁) d₂` (`Cslib.Code.minDist_image2_sumElim_add`).

This module also provides the finite-code `rate` (`log_|α| |C| / |ι|`, equal to `finrank F C / |ι|`
for linear codes over a finite field `F`), coordinate restriction / puncturing (`Code.puncture`,
`Code.punctureLinear`), zero-extension along an embedding (`Code.extend`, `Code.extendLinearMap`),
and shortening (`Code.shorten`, `Code.shortenLinear`), together with cardinality/rate bounds for
kernels of linear maps. Puncturing lowers the minimum distance by at most the number of deleted
coordinates (`Cslib.Code.minDist_le_minDist_puncture_add`).

Appending the parity of its bits to each word of a binary code
(`Cslib.BitString.parityComplete false`) makes all distances even, which raises an odd minimum
distance by one; deleting a coordinate undoes this. So a binary code of length `n` with `M` words
and minimum distance at least `2 t + 1` exists iff one of length `n + 1` with `M` words and
minimum distance at least `2 t + 2` does: in the usual notation for the largest size of a binary
code, `A(n, 2 t + 1) = A(n + 1, 2 t + 2)`
(`Cslib.Code.exists_card_eq_and_two_mul_add_one_le_minDist_iff`).

## Main definitions

* `Cslib.Code.rate`: the information rate `log_|α| |C| / |ι|` of a finite code.
* `Cslib.Code.extend`, `Cslib.Code.extendLinearMap`: zero-extension of a word along an embedding.
* `Cslib.Code.puncture`, `Cslib.Code.punctureLinear`: puncturing (coordinate restriction).
* `Cslib.Code.shorten`, `Cslib.Code.shortenLinear`: shortening a code to an embedded subset.

## Main results

* `Cslib.Code.le_minDist_iff_hammingNorm`: lower bounds on the minimum distance of a linear code
  are lower bounds on the weights of its nonzero codewords.
* `Cslib.Code.minDist_eq_iInf_hammingNorm`: the minimum distance of a linear code is the least
  weight of a nonzero codeword.
* `Cslib.Code.minDist_image2_sumElim_add`: the `(u | u + v)` construction has minimum distance
  `min (2 d₁) d₂`.
* `Cslib.Code.card_linearCode_eq_pow_finrank`, `Cslib.Code.rate_linearCode_eq_finrank_div_card`:
  cardinality and rate of linear codes over finite fields.
* `Cslib.Code.hammingNorm_extend`, `Cslib.Code.le_minDist_shorten`: shortening preserves Hamming
  weights and cannot decrease minimum distance.
* `Cslib.Code.minDist_le_minDist_puncture_add`: puncturing lowers the minimum distance by at most
  the number of deleted coordinates.
* `Cslib.Code.exists_card_eq_and_two_mul_add_one_le_minDist_iff`: binary codes of odd minimum
  distance `2 t + 1` and length `n` correspond to binary codes of minimum distance `2 t + 2` and
  length `n + 1` with as many words.
* `Cslib.Code.pow_sub_le_card_ker`, `Cslib.Code.one_sub_card_div_card_le_rate_ker`: cardinality
  and rate lower bounds for kernels of linear maps over finite rings.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

section Distance

variable {ι R M : Type*} [Fintype ι] [Ring R] [AddCommGroup M] [Module R M] [DecidableEq M]

/-- The minimum distance of a linear code is at least `d` iff every nonzero codeword has weight at
least `d`. -/
theorem le_minDist_iff_hammingNorm (C : Submodule R (ι → M)) {d : ℕ∞} :
    d ≤ minDist (C : Set (ι → M)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x :=
  le_minDist_iff.trans ⟨fun h x hx => hammingDist_zero_right x ▸ h x hx 0 C.zero_mem,
    fun h x hx y hy hxy =>
      ForMathlib.hammingNorm_sub x y ▸ h _ (C.sub_mem hx hy) (sub_ne_zero.2 hxy)⟩

/-- **Minimum weight.** The minimum distance of a linear code is the least weight of a nonzero
codeword, and `⊤` for the zero code. -/
theorem minDist_eq_iInf_hammingNorm (C : Submodule R (ι → M)) :
    minDist (C : Set (ι → M)) = ⨅ x ∈ C, ⨅ _ : x ≠ 0, (hammingNorm x : ℕ∞) :=
  eq_of_forall_le_iff fun _ => by simp only [le_minDist_iff_hammingNorm, le_iInf_iff]

end Distance

section PlotkinSum

variable {ι M : Type*} [Fintype ι] [DecidableEq M] [Add M] [IsCancelAdd M]

/-- **Plotkin's `(u | u + v)` construction.** Putting each word `u` of a code `C₁` beside `u + v`
for each word `v` of a code `C₂` gives a code on `ι ⊕ ι` of minimum distance
`min (2 d(C₁)) d(C₂)`. The two codes need not be linear, only nonempty. Two words built from the
same `v` are at distance `2 d(u, u')`. Otherwise their distance `d(u, u') + d(u + v, u' + v')`
is at least `d(v, v')` by the triangle inequality. Both values are attained, at a closest pair of
`C₁` with a common `v` and a closest pair of `C₂` with a common `u`. -/
theorem minDist_image2_sumElim_add {C₁ C₂ : Set (ι → M)} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    minDist (Set.image2 (fun u v => Sum.elim u (u + v)) C₁ C₂) =
      min (2 * minDist C₁) (minDist C₂) := by
  have hdist (u u' v v' : ι → M) : hammingDist (Sum.elim u (u + v)) (Sum.elim u' (u' + v')) =
      hammingDist u u' + hammingDist (u + v) (u' + v') := hammingDist_sum_type _ _
  refine le_antisymm (le_min (h₂.elim fun v hv => C₁.subsingleton_or_nontrivial.elim
    (fun h => by simp [minDist_eq_top_iff.2 h]) fun h => by
      obtain ⟨u, hu, u', hu', huu', hd⟩ := exists_hammingDist_eq_minDist h
      simpa [hdist, ← hd, two_mul] using minDist_le_hammingDist
        (Set.mem_image2_of_mem (f := fun u v => Sum.elim u (u + v)) hu hv)
        (Set.mem_image2_of_mem hu' hv) fun h => huu' (by simpa using congrArg (· ∘ Sum.inl) h))
    (h₁.elim fun u hu => le_minDist_iff.2 fun v hv v' hv' hvv' => by
      simpa [hdist] using minDist_le_hammingDist
        (Set.mem_image2_of_mem (f := fun u v => Sum.elim u (u + v)) hu hv)
        (Set.mem_image2_of_mem hu hv') fun h => hvv' (by simpa using congrArg (· ∘ Sum.inr) h)))
    (le_minDist_iff.2 ?_)
  rintro _ ⟨u, hu, v, hv, rfl⟩ _ ⟨u', hu', v', hv', rfl⟩ hne
  rw [hdist]
  rcases eq_or_ne v v' with rfl | hvv
  · have := minDist_le_hammingDist hu hu' fun h => hne (h ▸ rfl)
    simpa [two_mul] using (min_le_left _ _).trans (add_le_add this this)
  · exact (min_le_right _ _).trans <| (minDist_le_hammingDist hv hv' hvv).trans <| by
      simpa [hammingDist_comm u' u, add_comm] using
        Nat.cast_le (α := ℕ∞).2 (hammingDist_triangle (u + v) (u' + v') (u + v'))

end PlotkinSum

section Rate

/-- The *rate* of a code `C : Set (ι → α)` over a finite alphabet `α`: `log_|α| |C| / |ι|`. -/
@[expose]
noncomputable def rate {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) : ℝ :=
  Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι

/-- A linear code over a finite field `F` has cardinality `|F| ^ dim F C`. -/
theorem card_linearCode_eq_pow_finrank {ι F : Type*} [Finite ι] [Field F] [Fintype F]
    (C : Submodule F (ι → F)) :
    Nat.card C = Fintype.card F ^ Module.finrank F C := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]

/-- The rate of a linear code over a finite field `F` equals `dim F C / |ι|` (for `|ι| > 0`). -/
theorem rate_linearCode_eq_finrank_div_card {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    (hι : 0 < Fintype.card ι) (C : Submodule F (ι → F)) :
    rate (C : Set (ι → F)) = Module.finrank F C / Fintype.card ι := by
  have hF : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.2 Fintype.one_lt_card
  simpa [rate, card_linearCode_eq_pow_finrank,
    div_left_inj₀ (Nat.cast_ne_zero (R := ℝ).2 hι.ne')] using
    Real.logb_self_pow (zero_lt_one.trans hF) hF.ne' (Module.finrank F C)

end Rate

section KerBounds

/-- Over a finite ring `R`, `|R| ^ |ι| ≤ |ker f| * |R| ^ |κ|` for any linear map
`f : (ι → R) →ₗ[R] (κ → R)`. -/
theorem card_pow_le_card_ker_mul {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [Fintype R]
    (f : (ι → R) →ₗ[R] (κ → R)) :
    Fintype.card R ^ Fintype.card ι ≤ Nat.card f.ker * Fintype.card R ^ Fintype.card κ := by
  simpa [Nat.card_fun] using (AddSubgroup.card_ker_mul_card_range f.toAddMonoidHom).ge.trans
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective))

/-- Over a finite ring `R` (`|R| ≥ 1`), `|R| ^ (|ι| - |κ|) ≤ |ker f|`. -/
theorem pow_sub_le_card_ker {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [Fintype R]
    (f : (ι → R) →ₗ[R] (κ → R)) :
    Fintype.card R ^ (Fintype.card ι - Fintype.card κ) ≤ Nat.card f.ker := by
  rcases le_total (Fintype.card κ) (Fintype.card ι) with hle | hle
  · refine le_of_mul_le_mul_right ?_ (pow_pos (Fintype.card_pos (α := R)) (Fintype.card κ))
    simpa only [← pow_add, Nat.sub_add_cancel hle] using card_pow_le_card_ker_mul f
  · simpa [Nat.sub_eq_zero_of_le hle] using Nat.succ_le_of_lt (Nat.card_pos (α := f.ker))

/-- Over a finite nontrivial ring `R`, `rate (ker f) ≥ 1 - |κ| / |ι|`. -/
theorem one_sub_card_div_card_le_rate_ker {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R]
    [Fintype R] [Nontrivial R] (hι : 0 < Fintype.card ι) (f : (ι → R) →ₗ[R] (κ → R)) :
    1 - (Fintype.card κ : ℝ) / Fintype.card ι ≤ rate (f.ker : Set (ι → R)) := by
  have hR : (1 : ℝ) < Fintype.card R := Nat.one_lt_cast.2 Fintype.one_lt_card
  have h := Real.logb_le_logb_of_le hR (Nat.cast_pos.2 (pow_pos Fintype.card_pos _))
    (Nat.cast_le (α := ℝ).2 (card_pow_le_card_ker_mul f))
  rw [Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 (Nat.card_pos (α := f.ker)).ne')
    (Nat.cast_ne_zero.2 (pow_pos Fintype.card_pos _).ne')] at h
  simp only [Nat.cast_pow, Real.logb_self_pow (zero_lt_one.trans hR) hR.ne'] at h
  rw [rate, sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.2 hι), one_mul]
  exact h

end KerBounds

section ExtendAndShorten

/-- Extending a word `z : κ → M` by zero outside the image of an embedding `emb : κ ↪ ι`. -/
noncomputable def extend {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) (z : κ → M) : ι → M :=
  Function.extend emb z 0

/-- Extension agrees with `z` on the retained coordinates. -/
@[simp]
theorem extend_emb {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) (z : κ → M) (j : κ) : extend emb z (emb j) = z j :=
  emb.injective.extend_apply z 0 j

/-- Extension vanishes outside the image of `emb`. -/
theorem extend_of_notMem {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) (z : κ → M) {i : ι} (hi : ∀ j, emb j ≠ i) : extend emb z i = 0 :=
  Function.extend_apply' (f := emb) z 0 i (not_exists.2 hi)

/-- Finite-sum representation of `extend emb z` as an indicator sum over `emb`. -/
theorem extend_eq_sum {κ ι M : Type*} [Fintype κ] [DecidableEq ι] [AddCommMonoid M]
    (emb : κ ↪ ι) (z : κ → M) (i : ι) :
    extend emb z i = ∑ j : κ, if emb j = i then z j else 0 := by
  classical
  rcases em (∃ j, emb j = i) with ⟨j, rfl⟩ | h
  · simp [emb.injective.eq_iff]
  · simp [extend_of_notMem emb z (not_exists.1 h), not_exists.1 h]

/-- Zero-extension along an embedding is injective. -/
theorem extend_injective {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) : Function.Injective (extend (M := M) emb) :=
  fun _ _ h => funext fun j => by simpa only [extend_emb] using congrFun h (emb j)

/-- Zero-extension as an `R`-linear map `(κ → M) →ₗ[R] (ι → M)`. -/
noncomputable def extendLinearMap {κ ι : Type*} (R M : Type*)
    [Semiring R] [AddCommMonoid M] [Module R M] (emb : κ ↪ ι) : (κ → M) →ₗ[R] (ι → M) :=
  Function.ExtendByZero.linearMap R M emb

/-- Applying `extendLinearMap` agrees with `extend`. -/
@[simp]
theorem extendLinearMap_apply {κ ι : Type*} (R M : Type*)
    [Semiring R] [AddCommMonoid M] [Module R M] (emb : κ ↪ ι) (z : κ → M) :
    extendLinearMap R M emb z = extend emb z :=
  funext (Function.ExtendByZero.linearMap_apply R M emb z)

/-- Zero-extension preserves Hamming weight. -/
theorem hammingNorm_extend {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [Zero M] [DecidableEq M] (emb : κ ↪ ι) (z : κ → M) :
    hammingNorm (extend emb z) = hammingNorm z := by
  rw [hammingNorm, hammingNorm, ← Finset.card_map emb]
  exact congrArg Finset.card <| Finset.ext fun i => (Classical.em (∃ j, emb j = i)).elim
    (fun ⟨j, hj⟩ => by simp [← hj])
    (fun h => by simp [extend_of_notMem emb z (not_exists.1 h), not_exists.1 h])

/-- Zero-extension preserves Hamming distance. -/
theorem hammingDist_extend {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [AddCommGroup M] [DecidableEq M] (emb : κ ↪ ι) (z₁ z₂ : κ → M) :
    hammingDist (extend emb z₁) (extend emb z₂) = hammingDist z₁ z₂ := by
  simpa only [← ForMathlib.hammingNorm_sub, ← extendLinearMap_apply ℤ M emb, ← map_sub] using
    hammingNorm_extend emb (z₁ - z₂)

/-- Puncturing a code `C` along coordinate map `emb : κ → ι`: restricting words to `emb`. -/
def puncture {κ ι : Type*} {α : Type*} (C : Set (ι → α)) (emb : κ → ι) : Set (κ → α) :=
  (fun x => x ∘ emb) '' C

/-- Puncturing a linear code `C` along `emb : κ → ι`. -/
def punctureLinear {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (emb : κ → ι) : Submodule R (κ → M) :=
  C.map (LinearMap.funLeft R M emb)

/-- Membership in a punctured code `puncture C emb`. -/
@[simp]
theorem mem_puncture {κ ι α : Type*} {C : Set (ι → α)} {emb : κ → ι} {y : κ → α} :
    y ∈ puncture C emb ↔ ∃ x ∈ C, x ∘ emb = y :=
  Iff.rfl

/-- Membership in a punctured linear code `punctureLinear C emb`. -/
@[simp]
theorem mem_punctureLinear {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C : Submodule R (ι → M)} {emb : κ → ι} {y : κ → M} :
    y ∈ punctureLinear C emb ↔ ∃ x ∈ C, x ∘ emb = y :=
  Iff.rfl

/-- Coercion of `punctureLinear C emb` agrees with `puncture (C : Set _) emb`. -/
@[simp]
theorem coe_punctureLinear {κ ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (emb : κ → ι) :
    (punctureLinear C emb : Set (κ → M)) = puncture (C : Set (ι → M)) emb :=
  Set.ext fun _ => Iff.rfl

/-- Two words differ on at most the coordinates where their restrictions along `emb` differ and the
coordinates outside the image of `emb`. -/
private theorem hammingDist_le_hammingDist_comp_add {κ ι α : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (emb : κ → ι) (x y : ι → α) :
    hammingDist x y ≤
      hammingDist (x ∘ emb) (y ∘ emb) + (Finset.univ \ Finset.univ.image emb).card :=
  (Finset.card_le_card (t := ({j | x (emb j) ≠ y (emb j)} : Finset κ).image emb ∪
    (Finset.univ \ Finset.univ.image emb)) fun _ _ => by grind).trans <|
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)

/-- **Puncturing loses at most one unit of distance per deleted coordinate**: restricting the words
of `C` along `emb` lowers the minimum distance by at most the number of coordinates outside the
image of `emb`. Distinct codewords that become equal do not count, so the bound holds even when
puncturing merges codewords. -/
theorem minDist_le_minDist_puncture_add {κ ι α : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (C : Set (ι → α)) (emb : κ → ι) :
    minDist C ≤ minDist (puncture C emb) + (Finset.univ \ Finset.univ.image emb).card :=
  tsub_le_iff_right.1 <| le_minDist_iff.2 fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ hxy =>
    tsub_le_iff_right.2 <| (minDist_le_hammingDist hx hy fun h => hxy (hx' ▸ hy' ▸ h ▸ rfl)).trans
      (hx' ▸ hy' ▸ by exact_mod_cast hammingDist_le_hammingDist_comp_add emb x y)

/-- Shortening a code `C` along an embedding `emb : κ ↪ ι`: words whose zero-extension lies in
`C`. -/
def shorten {κ ι M : Type*} [Zero M]
    (C : Set (ι → M)) (emb : κ ↪ ι) : Set (κ → M) :=
  {z | extend emb z ∈ C}

/-- Shortening a linear code `C` along `emb : κ ↪ ι`. -/
noncomputable def shortenLinear {κ ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) (emb : κ ↪ ι) :
    Submodule R (κ → M) :=
  C.comap (extendLinearMap R M emb)

/-- Membership in `shorten C emb` means the zero-extension lies in `C`. -/
@[simp]
theorem mem_shorten {κ ι M : Type*} [Zero M]
    (C : Set (ι → M)) (emb : κ ↪ ι) (z : κ → M) :
    z ∈ shorten C emb ↔ extend emb z ∈ C := by
  rfl

/-- Membership in `shortenLinear C emb` means the zero-extension lies in `C`. -/
@[simp]
theorem mem_shortenLinear {κ ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) (emb : κ ↪ ι) (z : κ → M) :
    z ∈ shortenLinear C emb ↔ extend emb z ∈ C := by
  simp only [shortenLinear, Submodule.mem_comap, extendLinearMap_apply]

/-- As a set, `shortenLinear C emb` equals `shorten (C : Set (ι → M)) emb`. -/
@[simp]
theorem coe_shortenLinear {κ ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (C : Submodule R (ι → M)) (emb : κ ↪ ι) :
    ((shortenLinear C emb : Submodule R (κ → M)) : Set (κ → M)) =
      shorten (C : Set (ι → M)) emb :=
  Set.ext fun z => mem_shortenLinear C emb z

/-- Shortening cannot decrease minimum distance. -/
theorem le_minDist_shorten {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [AddCommGroup M] [DecidableEq M] (C : Set (ι → M)) (emb : κ ↪ ι) :
    minDist C ≤ minDist (shorten C emb) :=
  le_minDist_iff.2 fun z₁ hz₁ z₂ hz₂ hne => hammingDist_extend emb z₁ z₂ ▸
    minDist_le_hammingDist hz₁ hz₂ ((extend_injective emb).ne hne)

end ExtendAndShorten

section ParityExtension

open Finset

/-- **Odd minimum distance is even minimum distance one coordinate longer.** For every `t`, a
binary code of length `n` with `M` words and minimum distance at least `2 t + 1` exists iff a binary
code of length `n + 1` with `M` words and minimum distance at least `2 t + 2` exists. Writing
`A(n, d)` for the largest number of words in a binary code of length `n` and minimum distance at
least `d`, this is the classical identity `A(n, 2 t + 1) = A(n + 1, 2 t + 2)`.

Appending to each word the parity of its bits (`BitString.parityComplete false`) makes every
distance even, so it raises the odd distances by one and keeps the others
(`BitString.hammingDist_parityComplete`); deleting the last coordinate lowers every distance by at
most one (`minDist_le_minDist_puncture_add`), and keeps the words distinct because distinct
codewords differ in at least `2` coordinates. -/
theorem exists_card_eq_and_two_mul_add_one_le_minDist_iff (n t M : ℕ) :
    (∃ C : Finset (Fin n → Bool), #C = M ∧
        ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → Bool))) ↔
      ∃ D : Finset (Fin (n + 1) → Bool), #D = M ∧
        ((2 * t + 2 : ℕ) : ℕ∞) ≤ minDist (D : Set (Fin (n + 1) → Bool)) := by
  constructor
  · rintro ⟨C, rfl, hC⟩
    refine ⟨C.image (BitString.parityComplete false), card_image_of_injective _
      (Subtype.val_injective.comp (BitString.parityCompleteEquiv false n).injective),
      le_minDist_iff.2 ?_⟩
    rw [coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have := Nat.cast_le.1 (le_minDist_iff.1 hC x hx y hy fun h => hxy (h ▸ rfl))
    exact (BitString.hammingDist_parityComplete false x y).symm ▸ Nat.cast_le.2 (by omega)
  · rintro ⟨D, rfl, hD⟩
    refine ⟨D.image (· ∘ Fin.castSucc), card_image_of_injOn fun u hu v hv huv =>
      by_contra fun hne => ?_, ?_⟩
    · have := Nat.cast_le.1 (le_minDist_iff.1 hD u hu v hv hne)
      have : hammingDist u v ≤ 1 :=
        (hammingDist_le_hammingDist_comp_add (Fin.castSucc : Fin n → _) u v).trans_eq
          (by simp [show u ∘ Fin.castSucc = v ∘ Fin.castSucc from huv])
      omega
    · have hP : minDist (D : Set (Fin (n + 1) → Bool)) ≤
          minDist (D.image (· ∘ Fin.castSucc) : Set (Fin n → Bool)) + 1 := by
        simpa [coe_image, puncture] using
          minDist_le_minDist_puncture_add (D : Set (Fin (n + 1) → Bool)) Fin.castSucc
      exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top 1)).1 (hD.trans hP)

end ParityExtension

end Cslib.Code
