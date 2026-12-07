/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Low-degree functions on the Boolean cube

Reading the bits of `x : ι → Bool` as `0` and `1` in a commutative ring `R` (`BitString.bitVal`),
the monomial of a set `S` of coordinates is the function `x ↦ ∏_{i ∈ S} x i`
(`BitString.monomial`), and the functions of degree at most `D` are the `R`-linear combinations of
monomials of at most `D` coordinates (`BitString.lowDegree`). This is the degree of the multilinear
polynomial representing a function on the cube, without formal polynomials: on bits every monomial
is idempotent, so products of monomials are monomials (`BitString.monomial_mul`), products of spans
of monomials are spanned by the unions (`BitString.span_monomial_mul_le`), and degrees add under
multiplication (`BitString.mul_mem_lowDegree`). Evaluated at the bits read in `R`, Mathlib's
polynomials of total degree at most `D` give exactly the functions of degree at most `D`
(`BitString.lowDegree_eq_map_restrictTotalDegree`). Every function has degree at most the number
of coordinates (`BitString.mem_lowDegree_self`), and the functions of degree at most `D` span a
space of dimension at most the number of sets of at most `D` coordinates
(`BitString.finrank_lowDegree_le`), which is at most `(n + 1) ^ D` for `n` coordinates
(`BitString.card_filter_card_le_le_pow`).

These are the polynomials of Razborov's and Smolensky's approximation method
[Razborov1987], [Smolensky1987].

## Main definitions

* `Cslib.BitString.monomial`, `Cslib.BitString.lowDegree`.

## Main results

* `Cslib.BitString.span_monomial_mul_le`: the product of the spans of the monomials of two
  families of sets lies in the span of the monomials of their unions.
* `Cslib.BitString.mul_mem_lowDegree`: degrees add under multiplication.
* `Cslib.BitString.lowDegree_eq_map_restrictTotalDegree`: the functions of degree at most `D` are
  the evaluations at bits of the polynomials of total degree at most `D`.
* `Cslib.BitString.mem_lowDegree_self`: every function has degree at most the number of
  coordinates.
* `Cslib.BitString.finrank_lowDegree_le`: the dimension of the functions of degree at most `D`.
* `Cslib.BitString.card_filter_card_le_le_pow`: there are at most `(n + 1) ^ D` sets of at most
  `D` of `n` coordinates.
* `Cslib.BitString.card_filter_card_le_le_add_choose`: there are at most `C(n + D, D)` such sets,
  and `Cslib.BitString.card_filter_card_le_mono` shows their number is monotone in `n`; both follow
  from `Finset.card_filter_card_le_eq_sum_choose`.
* `Cslib.BitString.card_ne_zero_ge_of_mem_lowDegree`: all-ring Boolean Schwartz–Zippel lemma
  (`2 ^ (Fintype.card ι - d) ≤ #{x | f x ≠ 0}` for any nonzero `f ∈ lowDegree R ι d`).

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

@[expose] public section

namespace Cslib.BitString

open Finset

variable (R : Type*) [CommRing R] {ι : Type*}

/-- The monomial of a set `S` of coordinates: the product of the selected bits, read in `R`. The
empty monomial is the constant `1`. -/
def monomial (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, bitVal R (x i)

variable (ι) in
/-- The functions on the cube of degree at most `D`: the `R`-linear span of the monomials of at most
`D` coordinates. -/
def lowDegree (D : ℕ) : Submodule R ((ι → Bool) → R) :=
  Submodule.span R (monomial R '' {S | #S ≤ D})

variable {R}

/-- A monomial is `1` where all its coordinates are true and `0` elsewhere. -/
theorem monomial_apply (S : Finset ι) (x : ι → Bool) :
    monomial R S x = if ∀ i ∈ S, x i = true then 1 else 0 := by
  unfold monomial bitVal
  rw [prod_boole]

/-- The product of two monomials is the monomial of the union. -/
theorem monomial_mul [DecidableEq ι] (S T : Finset ι) :
    monomial R S * monomial R T = monomial R (S ∪ T) := by
  funext x
  simp only [Pi.mul_apply, monomial_apply, mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

/-- The monomial of the empty set is the constant `1`. -/
@[simp] theorem monomial_empty : monomial R (∅ : Finset ι) = 1 :=
  funext fun _ => by simp [monomial]

/-- The monomial of a single coordinate `i` is the bit at `i`, read in `R`. -/
theorem monomial_singleton (i : ι) : monomial R {i} = fun x => bitVal R (x i) :=
  funext fun _ => by simp [monomial]

/-- The monomial of a set of at most `D` coordinates has degree at most `D`. -/
theorem monomial_mem_lowDegree {S : Finset ι} {D : ℕ} (hS : #S ≤ D) :
    monomial R S ∈ lowDegree R ι D :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- The functions of degree at most `D` have degree at most `E` when `D ≤ E`. -/
theorem lowDegree_mono {D E : ℕ} (hDE : D ≤ E) : lowDegree R ι D ≤ lowDegree R ι E :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans hS hDE)

/-- The constant function `1` has degree at most `D`, for every `D`. -/
theorem one_mem_lowDegree (D : ℕ) : (1 : (ι → Bool) → R) ∈ lowDegree R ι D :=
  monomial_empty (R := R) (ι := ι) ▸ monomial_mem_lowDegree (Nat.zero_le D)

/-- A constant function has degree at most `D`, for every `D`. -/
theorem const_mem_lowDegree (D : ℕ) (c : R) : (fun _ : ι → Bool => c) ∈ lowDegree R ι D :=
  (show c • (1 : (ι → Bool) → R) = fun _ => c from funext fun _ => by simp) ▸
    Submodule.smul_mem _ c (one_mem_lowDegree (R := R) (ι := ι) D)

/-- The bit at a coordinate `i`, read in `R`, has degree at most `1`. -/
theorem bitVal_mem_lowDegree (i : ι) :
    (fun x : ι → Bool => bitVal R (x i)) ∈ lowDegree R ι 1 :=
  monomial_singleton (R := R) i ▸ monomial_mem_lowDegree (by simp)

/-- Products of spans of monomials: if the union of a set in `𝒜` and a set in `ℬ` always lies in
`𝒞`, the product of the spans of the monomials of `𝒜` and of `ℬ` lies in the span of the
monomials of `𝒞`. -/
theorem span_monomial_mul_le [DecidableEq ι] {𝒜 ℬ 𝒞 : Set (Finset ι)}
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, A ∪ B ∈ 𝒞) :
    Submodule.span R (monomial R '' 𝒜) * Submodule.span R (monomial R '' ℬ) ≤
      Submodule.span R (monomial R '' 𝒞) := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨A ∪ B, h A hA B hB, (monomial_mul A B).symm⟩

/-- Degrees add under multiplication. -/
theorem lowDegree_mul_le (a b : ℕ) :
    lowDegree R ι a * lowDegree R ι b ≤ lowDegree R ι (a + b) := by
  classical
  exact span_monomial_mul_le fun S hS T hT => (card_union_le S T).trans (Nat.add_le_add hS hT)

/-- The product of functions of degrees at most `a` and `b` has degree at most `a + b`. -/
theorem mul_mem_lowDegree {a b : ℕ} {f g : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a)
    (hg : g ∈ lowDegree R ι b) : f * g ∈ lowDegree R ι (a + b) :=
  lowDegree_mul_le a b (Submodule.mul_mem_mul hf hg)

/-- The `k`-th power of a function of degree at most `a` has degree at most `k * a`. -/
theorem pow_mem_lowDegree {a : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a) (k : ℕ) :
    f ^ k ∈ lowDegree R ι (k * a) := by
  induction k with
  | zero => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_lowDegree ih hf

/-- A product over `s` of functions of degree at most `a` has degree at most `#s * a`. -/
theorem prod_mem_lowDegree {α : Type*} (s : Finset α) {a : ℕ} {f : α → (ι → Bool) → R}
    (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) : ∏ i ∈ s, f i ∈ lowDegree R ι (#s * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact mul_mem_lowDegree (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A sum of functions of degree at most `a` has degree at most `a`. -/
theorem sum_mem_lowDegree {α : Type*} (s : Finset α) {a : ℕ} {f : α → (ι → Bool) → R}
    (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) : ∑ i ∈ s, f i ∈ lowDegree R ι a :=
  Submodule.sum_mem _ hf

/-- If `f` has degree at most `a`, so does `1 - f`. -/
theorem one_sub_mem_lowDegree {a : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a) :
    1 - f ∈ lowDegree R ι a :=
  Submodule.sub_mem _ (one_mem_lowDegree a) hf

/-- Negating all the bits of the input preserves the degree. -/
theorem comp_not_mem_lowDegree {D : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι D) :
    (fun x => f fun i => !x i) ∈ lowDegree R ι D := by
  refine (Submodule.span_le.2 ?_ : lowDegree R ι D ≤
    (lowDegree R ι D).comap (LinearMap.funLeft R R fun (x : ι → Bool) i => !x i)) hf
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : ι → Bool => monomial R S fun i => !x i) ∈ lowDegree R ι D
  have hmon : (fun x : ι → Bool => monomial R S fun i => !x i) =
      ∏ i ∈ S, (1 - fun x : ι → Bool => bitVal R (x i)) :=
    funext fun _ => by simp [monomial, Finset.prod_apply, bitVal_not]
  rw [hmon]
  exact lowDegree_mono (by simpa using hS)
    (prod_mem_lowDegree S fun i _ => one_sub_mem_lowDegree (bitVal_mem_lowDegree i))

open MvPolynomial in
/-- **Low degree as total degree.** The functions of degree at most `D` are the evaluations at the
bits, read in `R`, of the multivariate polynomials of total degree at most `D`: a monomial `x^d`
evaluates to the monomial of the support of `d`, every bit being idempotent. -/
theorem lowDegree_eq_map_restrictTotalDegree (D : ℕ) :
    lowDegree R ι D = (restrictTotalDegree ι R D).map
      (aeval fun i (x : ι → Bool) => bitVal R (x i)).toLinearMap := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨S, hS, rfl⟩
    refine ⟨∏ i ∈ S, X i, (mem_restrictTotalDegree _ _ _).2 ?_,
      funext fun _ => by simp [BitString.monomial, Finset.prod_apply]⟩
    exact (totalDegree_finsetProd _ _).trans
      ((sum_le_card_nsmul _ _ 1 fun _ _ => (totalDegree_monomial_le _ _).trans (by simp)).trans
        (by simpa using hS))
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hd' : #d.support ≤ D := by
      refine le_trans ?_ ((le_totalDegree hd).trans hp)
      rw [Finsupp.sum, card_eq_sum_ones]
      exact sum_le_sum fun _ hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    convert Submodule.smul_mem _ (p.coeff d) (monomial_mem_lowDegree (R := R) hd') using 1
    funext x
    simp only [AlgHom.toLinearMap_apply, aeval_monomial, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul, Finsupp.prod, Finset.prod_apply, Pi.pow_apply, BitString.monomial]
    exact congrArg (p.coeff d * ·) (prod_congr rfl fun _ hi =>
      bitVal_pow _ (Finsupp.mem_support_iff.1 hi))

variable [Fintype ι]

/-- **Every function on the cube has degree at most the number of coordinates**: it is the sum,
over the points `a`, of its value at `a` times the indicator of `a`, a product of one function of
degree one per coordinate. -/
theorem mem_lowDegree_self (f : (ι → Bool) → R) : f ∈ lowDegree R ι (Fintype.card ι) := by
  classical
  -- the indicator of `a`
  have hδ (a : ι → Bool) : (fun x : ι → Bool => ∏ i, if a i then bitVal R (x i)
      else 1 - bitVal R (x i)) ∈ lowDegree R ι (Fintype.card ι) := by
    simpa [card_univ, Finset.prod_fn] using prod_mem_lowDegree (R := R) (ι := ι) (a := 1) univ
      (f := fun i x => if a i then bitVal R (x i) else 1 - bitVal R (x i)) fun i _ => by
        split_ifs
        · exact bitVal_mem_lowDegree i
        · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)
  have hf : f = ∑ a, f a • fun x : ι → Bool => ∏ i, if a i then bitVal R (x i)
      else 1 - bitVal R (x i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.prod_eq_one fun i _ => by cases x i <;> simp [bitVal], mul_one]
    · intro a _ hax
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hax
      rw [Finset.prod_eq_zero (mem_univ i)
        (by cases ha : a i <;> cases hx : x i <;> simp_all [bitVal]), mul_zero]
    · simp
  rw [hf]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hδ a)

/-- **The dimension of the functions of degree at most `D`** is at most the number of sets of at
most `D` coordinates. -/
theorem finrank_lowDegree_le [StrongRankCondition R] (D : ℕ) :
    Module.finrank R (lowDegree R ι D) ≤ #{S : Finset ι | #S ≤ D} := by
  classical
  rw [lowDegree, ← coe_filter_univ, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- There are at most `(n + 1) ^ D` sets of at most `D` of the `n` coordinates. -/
theorem card_filter_card_le_le_pow (D : ℕ) :
    #{S : Finset ι | #S ≤ D} ≤ (Fintype.card ι + 1) ^ D := by
  classical
  rw [card_eq_sum_card_fiberwise (t := range (D + 1)) fun S hS =>
    mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 (mem_coe.1 hS)).2))]
  refine (sum_congr rfl fun i hi => ?_).trans_le (Cslib.sum_range_choose_le_add_one_pow _ D)
  rw [← card_univ, ← card_powersetCard]
  refine congrArg card (ext fun S => ?_)
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  exact ⟨And.right, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hi), h⟩⟩

/-- Sets of at most `k` of `D` coordinates number at most `C(D + k, k)`, by Vandermonde's identity:
`C(D + k, k) = ∑_{i ≤ k} C(D, i) C(k, k - i)` and every `C(k, k - i)` is at least `1`. -/
theorem card_filter_card_le_le_add_choose (D k : ℕ) :
    #{T : Finset (Fin D) | #T ≤ k} ≤ (D + k).choose k := by
  rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.choose i * k.choose j) k]
  exact sum_le_sum fun i _ =>
    Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le k i))

/-- Sets of at most `k` coordinates out of `d` are no more numerous than out of `e ≥ d`. -/
theorem card_filter_card_le_mono {d e : ℕ} (hde : d ≤ e) (k : ℕ) :
    #{T : Finset (Fin d) | #T ≤ k} ≤ #{T : Finset (Fin e) | #T ≤ k} := by
  rw [card_filter_card_le_eq_sum_choose, card_filter_card_le_eq_sum_choose, Fintype.card_fin,
    Fintype.card_fin]
  exact sum_le_sum fun i _ => Nat.choose_le_choose i hde

/-- The empty set has at most `D` coordinates, so there is at least one such set. -/
theorem card_filter_card_le_pos (D : ℕ) : 0 < #{S : Finset ι | #S ≤ D} :=
  card_pos.2 ⟨∅, by simp⟩

omit [Fintype ι] in
/-- Alternating sum over a nonempty powerset vanishes in every commutative ring. -/
private theorem sum_powerset_neg_one_pow [DecidableEq ι] (s : Finset ι) :
    ∑ W ∈ s.powerset, (-1 : R) ^ #W = if s = ∅ then 1 else 0 := by
  have hprod : ∑ W ∈ s.powerset, (-1 : R) ^ #W = ∏ _i ∈ s, (1 + (-1 : R)) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun W _ => by simp only [Finset.prod_const]
  rw [hprod, add_neg_cancel]
  by_cases hs : s = ∅
  · simp only [hs, Finset.prod_empty, ↓reduceIte]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hs
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero hi rfl

omit [Fintype ι] in
/-- Alternating Möbius sum over supersets of `A` inside `S`. -/
private theorem sum_powerset_filter_subset_neg_one_pow [DecidableEq ι] {A S : Finset ι}
    (hAS : A ⊆ S) :
    ∑ T ∈ S.powerset with A ⊆ T, (-1 : R) ^ #(S \ T) = if A = S then 1 else 0 := by
  have hbij :
      ∑ T ∈ S.powerset with A ⊆ T, (-1 : R) ^ #(S \ T) =
        ∑ W ∈ (S \ A).powerset, (-1 : R) ^ #W := by
    refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact mem_powerset.2 (sdiff_subset_sdiff Subset.rfl hT.2)
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [mem_filter, mem_powerset] at hT₁ hT₂
      calc T₁ = S \ (S \ T₁) := (Finset.sdiff_sdiff_eq_self hT₁.1).symm
        _ = S \ (S \ T₂) := by rw [heq]
        _ = T₂ := Finset.sdiff_sdiff_eq_self hT₂.1
    · intro W hW
      rw [mem_powerset] at hW
      refine ⟨S \ W, ?_, Finset.sdiff_sdiff_eq_self (hW.trans sdiff_subset)⟩
      simp only [mem_filter, mem_powerset]
      refine ⟨sdiff_subset, fun i hiA => mem_sdiff.2 ⟨hAS hiA, fun hiW => ?_⟩⟩
      exact (mem_sdiff.1 (hW hiW)).2 hiA
    · intro _ _
      rfl
  rw [hbij, sum_powerset_neg_one_pow]
  by_cases h : A = S
  · subst h
    simp only [Finset.sdiff_self, ↓reduceIte]
  · have hne : S \ A ≠ ∅ := fun hemp =>
      h (Subset.antisymm hAS (sdiff_eq_empty_iff_subset.1 hemp))
    simp only [hne, h, ↓reduceIte]

/-- Any function in `BitString.lowDegree R ι d` admits a coefficient representation supported on
sets of cardinality at most `d`. -/
private theorem exists_coeffs_of_mem_lowDegree {d : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι d) :
    ∃ c : Finset ι → R, (∀ S, d < #S → c S = 0) ∧
      ∀ x, f x = ∑ S : Finset ι, c S * monomial R S x := by
  classical
  have hmem : f ∈ Submodule.span R (Set.range fun S : {S : Finset ι // #S ≤ d} =>
      monomial R S.val) := by
    convert hf using 1
    congr 1
    ext g
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2⟩⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨g, hg⟩ := hmem
  refine ⟨fun S => if h : #S ≤ d then g ⟨S, h⟩ else 0,
    fun S hS => dite_eq_right (Nat.not_le.2 hS), fun x => ?_⟩
  have hx := congrFun hg.symm x
  rw [hx, Finsupp.sum_fintype]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset ι => #S ≤ d)]
    have hzero : ∑ S ∈ univ with ¬#S ≤ d, (if h : #S ≤ d then g ⟨S, h⟩ else 0) *
        monomial R S x = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [dite_eq_right (mem_filter.1 hS).2, zero_mul]
    rw [hzero, add_zero]
    exact Finset.sum_bij (fun S _ => S.val) (fun S _ => mem_filter.2 ⟨mem_univ _, S.property⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun S hS => ⟨⟨S, (mem_filter.1 hS).2⟩, mem_univ _, rfl⟩)
      fun S _ => by rw [dite_eq_left S.property]
  · intro _
    simp only [zero_smul]

private theorem mobius_altSum_lowDegree_eq [DecidableEq ι] {f : (ι → Bool) → R}
    (c : Finset ι → R) (hc_eq : ∀ x, f x = ∑ S : Finset ι, c S * monomial R S x)
    (Sstar Y : Finset ι) (hdisj : Disjoint Y Sstar)
    (hc_above : ∀ U : Finset ι, #Sstar < #U → c U = 0) :
    ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * f (fun i => decide (i ∈ T ∪ Y)) =
      c Sstar := by
  classical
  let ind : Finset ι → (ι → Bool) := fun A i => decide (i ∈ A)
  have hmon_ind (U A : Finset ι) : monomial R U (ind A) = if U ⊆ A then 1 else 0 := by
    rw [monomial_apply]
    simp only [ind, decide_eq_true_eq, Finset.subset_iff]
  calc ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * f (ind (T ∪ Y))
      = ∑ T ∈ Sstar.powerset, ∑ U : Finset ι,
          (-1 : R) ^ #(Sstar \ T) * (c U * monomial R U (ind (T ∪ Y))) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hc_eq (ind (T ∪ Y)), Finset.mul_sum]
    _ = ∑ U : Finset ι, c U *
          ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * monomial R U (ind (T ∪ Y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => mul_left_comm _ _ _
    _ = ∑ U : Finset ι, if U = Sstar then c U else 0 := by
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU_out : U \ Sstar ⊆ Y
        · have hinner :
              ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * monomial R U (ind (T ∪ Y)) =
                ∑ T ∈ Sstar.powerset with U ∩ Sstar ⊆ T, (-1 : R) ^ #(Sstar \ T) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            have hiff : U ⊆ T ∪ Y ↔ U ∩ Sstar ⊆ T := by
              constructor
              · intro hsub i hi
                rcases mem_union.1 (hsub (mem_inter.1 hi).1) with hiT | hiY
                · exact hiT
                · exact absurd (mem_inter.1 hi).2 (Finset.disjoint_left.1 hdisj hiY)
              · intro hsub i hiU
                by_cases hiS : i ∈ Sstar
                · exact mem_union_left Y (hsub (mem_inter.2 ⟨hiU, hiS⟩))
                · exact mem_union_right T (hU_out (mem_sdiff.2 ⟨hiU, hiS⟩))
            rw [hmon_ind, mul_ite, mul_one, mul_zero]
            by_cases hcond : U ∩ Sstar ⊆ T
            · rw [ite_eq_left (hiff.2 hcond), ite_eq_left hcond]
            · rw [ite_eq_right (fun h => hcond (hiff.1 h)), ite_eq_right hcond]
          rw [hinner, sum_powerset_filter_subset_neg_one_pow inter_subset_right]
          by_cases hUS : U ∩ Sstar = Sstar
          · have hsub : Sstar ⊆ U := inter_eq_right.1 hUS
            by_cases heq : U = Sstar
            · rw [ite_eq_left hUS, ite_eq_left heq, mul_one]
            · have hlt : #Sstar < #U := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => heq h.symm⟩)
              rw [hc_above U hlt, zero_mul, ite_eq_right heq]
          · have hneU : U ≠ Sstar := fun h => hUS (by rw [h, inter_self])
            rw [ite_eq_right hUS, mul_zero, ite_eq_right hneU]
        · have hinner0 :
              ∑ T ∈ Sstar.powerset,
                (-1 : R) ^ #(Sstar \ T) * monomial R U (ind (T ∪ Y)) = 0 := by
            refine Finset.sum_eq_zero fun T hT => ?_
            have hnot : ¬ U ⊆ T ∪ Y := fun hsub => hU_out fun i hi => by
              rcases mem_union.1 (hsub (mem_sdiff.1 hi).1) with hiT | hiY
              · exact absurd (mem_powerset.1 hT hiT) (mem_sdiff.1 hi).2
              · exact hiY
            rw [hmon_ind, ite_eq_right hnot, mul_zero]
          have hneU : U ≠ Sstar := fun h =>
            hU_out (by rw [h, Finset.sdiff_self]; exact empty_subset Y)
          rw [hinner0, mul_zero, ite_eq_right hneU]
    _ = c Sstar := by simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- **All-ring Boolean Schwartz–Zippel lemma:** over *every* commutative ring `R` (with no field
or integral-domain hypothesis), any function `f ∈ BitString.lowDegree R ι d` that is nonzero at
some point of the Boolean cube `ι → Bool` is nonzero on at least `2 ^ (Fintype.card ι - d)`
points. -/
theorem card_ne_zero_ge_of_mem_lowDegree [DecidableEq ι] {d : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι d) (hne : ∃ x, f x ≠ 0) :
    open Classical in
    2 ^ (Fintype.card ι - d) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
  classical
  obtain ⟨c, hc_deg, hc_eq⟩ := exists_coeffs_of_mem_lowDegree hf
  have hsupp_ne : (univ.filter fun S : Finset ι => c S ≠ 0).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx
    rw [hc_eq x]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h0 : c S = 0 := by
      by_contra hne0
      have hmem : S ∈ univ.filter fun S : Finset ι => c S ≠ 0 := mem_filter.2 ⟨mem_univ _, hne0⟩
      rw [hemp] at hmem
      exact notMem_empty S hmem
    rw [h0, zero_mul]
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    Finset.exists_max_image (univ.filter fun S : Finset ι => c S ≠ 0) Finset.card hsupp_ne
  have hcSstar : c Sstar ≠ 0 := (mem_filter.1 hSstar_mem).2
  have hSstar_le_d : #Sstar ≤ d := by
    by_contra hlt
    exact hcSstar (hc_deg Sstar (Nat.lt_of_not_ge hlt))
  have hc_above : ∀ U : Finset ι, #Sstar < #U → c U = 0 := by
    intro U hlt
    by_contra hne0
    have hle := hSstar_max U (mem_filter.2 ⟨mem_univ _, hne0⟩)
    omega
  let ind : Finset ι → (ι → Bool) := fun A i => decide (i ∈ A)
  have hexists_T : ∀ Y ∈ (univ \ Sstar).powerset,
      ∃ T ∈ Sstar.powerset, f (ind (T ∪ Y)) ≠ 0 := by
    intro Y hY
    have hdisj : Disjoint Y Sstar :=
      Finset.disjoint_of_subset_left (mem_powerset.1 hY) sdiff_disjoint
    have hmobius := mobius_altSum_lowDegree_eq c hc_eq Sstar Y hdisj hc_above
    by_contra hall
    push Not at hall
    apply hcSstar
    rw [← hmobius]
    exact Finset.sum_eq_zero fun T hT => by rw [hall T hT, mul_zero]
  choose witnessT hwT_mem hwT_ne using hexists_T
  have hcard_le :
      #((univ \ Sstar).powerset) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
    refine Finset.card_le_card_of_injOn (fun Y => if h : Y ∈ (univ \ Sstar).powerset
        then ind (witnessT Y h ∪ Y) else ind ∅) ?_ ?_
    · intro Y hY
      have hY' : Y ∈ (univ \ Sstar).powerset := hY
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, dite_eq_left hY']
      exact hwT_ne Y hY'
    · intro Y₁ hY₁ Y₂ hY₂ heq
      have hY₁' : Y₁ ∈ (univ \ Sstar).powerset := hY₁
      have hY₂' : Y₂ ∈ (univ \ Sstar).powerset := hY₂
      simp only [dite_eq_left hY₁', dite_eq_left hY₂'] at heq
      have hT₁ : witnessT Y₁ hY₁' ⊆ Sstar := mem_powerset.1 (hwT_mem Y₁ hY₁')
      have hT₂ : witnessT Y₂ hY₂' ⊆ Sstar := mem_powerset.1 (hwT_mem Y₂ hY₂')
      have hdisj₁ : Disjoint Y₁ Sstar :=
        Finset.disjoint_of_subset_left (mem_powerset.1 hY₁') sdiff_disjoint
      have hdisj₂ : Disjoint Y₂ Sstar :=
        Finset.disjoint_of_subset_left (mem_powerset.1 hY₂') sdiff_disjoint
      ext i
      have hi_eq := congrFun heq i
      simp only [ind, decide_eq_decide, mem_union] at hi_eq
      constructor
      · intro hi₁
        rcases hi_eq.1 (Or.inr hi₁) with hiT₂ | hi₂
        · exact absurd (hT₂ hiT₂) (Finset.disjoint_left.1 hdisj₁ hi₁)
        · exact hi₂
      · intro hi₂
        rcases hi_eq.2 (Or.inr hi₂) with hiT₁ | hi₁
        · exact absurd (hT₁ hiT₁) (Finset.disjoint_left.1 hdisj₂ hi₂)
        · exact hi₁
  have hpow : #((univ \ Sstar).powerset) = 2 ^ (Fintype.card ι - #Sstar) := by
    rw [Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hmono : 2 ^ (Fintype.card ι - d) ≤ 2 ^ (Fintype.card ι - #Sstar) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_left hSstar_le_d _)
  exact hmono.trans (hpow ▸ hcard_le)

end Cslib.BitString
