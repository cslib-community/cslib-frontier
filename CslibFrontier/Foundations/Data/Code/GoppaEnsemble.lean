/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.GaussRabin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Code.CodeEnsemble
import CslibFrontier.Foundations.Data.Code.GRSResidueChecks
import CslibFrontier.Foundations.Data.Code.HammingBound

/-!
# The ensemble of Goppa codes

Let `E` be a finite extension of degree `m` of `F = GF(q)` and fix distinct nonzero locators
`α : Fin n → E`. A polynomial `f` over `E` that vanishes at no locator defines the alternant code
with column multipliers `1 / f (α i)` and designed distance `deg f + 1`, called a *Goppa code*. A
word over `F` belongs to it exactly when `f` divides `∑ i, w i * ∏ j ≠ i, (X - α j)`, a polynomial
of degree less than `n`. Hence a nonzero word lies in at most `(n - 1) / r` of the codes given by
monic irreducible polynomials of degree `r`, and some code in the ensemble attains the
Gilbert–Varshamov bound.

Roth writes `D - 1` for the degree `r`. The ensemble is indexed by polynomials, so equal codes are
counted with multiplicity, and different polynomials can indeed give the same code. For `r = 1` the
polynomials `X - α i` vanish at a locator and have to be left out; for `r ≥ 2` no irreducible
polynomial has a root and nothing is left out.

## Main definitions

* `Cslib.Code.goppaCode`: the Goppa code of a polynomial over an extension field.
* `Cslib.Code.goppaPolynomials`: the index set of the ensemble.

## Main results

* `Cslib.Code.le_rate_goppaCode`: every code has rate at least `1 - m * r / n`.
* `Cslib.Code.mem_goppaCode_iff_dvd`: membership as a divisibility.
* `Cslib.Code.goppaCode_map`: conjugate polynomials give the same code for locators in the fixed
  field, so the codes need not be distinct.
* `Cslib.Code.mul_card_goppaPolynomials_le`, `Cslib.Code.goppaPolynomials_eq`: the size of the
  ensemble.
* `Cslib.Code.card_filter_mem_goppaCode_le`: a nonzero word is in at most `(n - 1) / r` codes.
* `Cslib.Code.exists_le_minDist_goppaCode`: the Gilbert–Varshamov argument for the ensemble.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 12.11, pp. 389–390][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial
open Cslib.FieldTheory.OreStickelberger

section Code

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}

/-- The Goppa code over `F` of a polynomial `f` over `E` with locators `α`, [Roth2006],
Problem 12.11, p. 389: the alternant code with column multipliers `1 / f (α i)` and designed
distance `deg f + 1`. It is meant for polynomials that vanish at no locator. -/
@[expose] noncomputable def goppaCode (α : Fin n → E) (f : E[X]) : Submodule F (Fin n → F) :=
  alternantCode F α (fun i => (f.eval (α i))⁻¹) (f.natDegree + 1)

variable {F}

/-- A word over `F` is in the Goppa code of `f` exactly when `f` divides the polynomial
`∑ i, w i * ∏ j ≠ i, (X - α j)`. -/
theorem mem_goppaCode_iff_dvd {α : Fin n → E} (hα : Function.Injective α) {f : E[X]}
    (hf : ∀ i, f.eval (α i) ≠ 0) (w : Fin n → F) :
    w ∈ goppaCode F α f ↔
      f ∣ ∑ i, C (algebraMap F E (w i)) * Lagrange.nodal (univ.erase i) α := by
  rw [goppaCode, alternantCode, mem_subfieldSubcode, Nat.add_sub_cancel_right]
  exact mem_grsParityCheck_iff_dvd_sum_nodal_erase hα f hf _

/-- [Roth2006], Problem 12.11(1), p. 389: a Goppa code whose polynomial has degree `r` has rate at
least `1 - m * r / n`, where `m` is the degree of the field extension. -/
theorem le_rate_goppaCode [Fintype F] [FiniteDimensional F E] (hn : 0 < n) (α : Fin n → E)
    (f : E[X]) :
    1 - (Module.finrank F E * f.natDegree : ℝ) / n ≤
      rate (goppaCode F α f : Set (Fin n → F)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rate_linearCode_eq_finrank_div_card (by rwa [Fintype.card_fin]), Fintype.card_fin,
    le_div_iff₀ hn', sub_mul, one_mul, div_mul_cancel₀ _ hn'.ne', sub_le_iff_le_add]
  have h := sub_le_finrank_alternantCode (F := F) (D := f.natDegree + 1) α
    (fun i => (f.eval (α i))⁻¹)
  rw [Fintype.card_fin, Nat.add_sub_cancel_right, mul_comm] at h
  exact_mod_cast Nat.sub_le_iff_le_add.mp h

/-- An automorphism of the extension field that fixes every locator does not change the Goppa code
when it is applied to the polynomial. For locators in `F` this answers [Roth2006],
Problem 12.11(2), p. 389: the polynomials `X + β` and `X + β ^ q` are distinct when `β` is not in
`F`, but they give the same code. -/
theorem goppaCode_map (σ : E →ₐ[F] E) {α : Fin n → E} (hα : ∀ i, σ (α i) = α i) (f : E[X]) :
    goppaCode F α (f.map (σ : E →+* E)) = goppaCode F α f := by
  ext w
  rw [goppaCode, goppaCode, alternantCode, alternantCode, mem_subfieldSubcode, mem_subfieldSubcode,
    natDegree_map, mem_parityCheckCode_grsParityCheck, mem_parityCheckCode_grsParityCheck]
  refine forall₂_congr fun j _ => ?_
  conv_rhs => rw [← map_eq_zero_iff σ σ.toRingHom.injective, map_sum]
  refine Eq.congr (sum_congr rfl fun i _ => ?_) rfl
  have h : σ (f.eval (α i)) = (f.map (σ : E →+* E)).eval (α i) := by
    conv_rhs => rw [← hα i]
    exact (eval_map_apply (σ : E →+* E) (α i)).symm
  simp only [Pi.mul_apply, map_mul, map_pow, map_inv₀, AlgHom.commutes, hα, h]

/-- [Roth2006], Problem 12.11(2), p. 389: with locators in `F`, the polynomials `X + β` and
`X + β ^ q` give the same Goppa code. They are distinct for `β` outside `F` by
`X_add_C_pow_card_ne`. -/
theorem goppaCode_X_add_C_pow_card [Fintype F] (a : Fin n → F) (β : E) :
    goppaCode F (fun i => algebraMap F E (a i)) (X + C (β ^ Fintype.card F)) =
      goppaCode F (fun i => algebraMap F E (a i)) (X + C β) := by
  have h := goppaCode_map (FiniteField.frobeniusAlgHom F E)
    (α := fun i => algebraMap F E (a i)) (fun i => AlgHom.commutes _ _) (X + C β)
  simpa using h

/-- [Roth2006], Problem 12.11(2), p. 389: if `β` is not in `F`, the polynomials `X + β ^ q` and
`X + β` are distinct. -/
theorem X_add_C_pow_card_ne [Fintype F] {β : E} (hβ : β ∉ Set.range (algebraMap F E)) :
    X + C (β ^ Fintype.card F) ≠ X + C β := by
  classical
  intro h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hp : (X ^ Fintype.card F - X : E[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have hroot : β ∈ (X ^ Fintype.card F - X : E[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_sub, eval_pow, eval_X,
      C_injective (add_left_cancel h), sub_self]
  have hsub : Finset.univ.image (algebraMap F E) ⊆
      (X ^ Fintype.card F - X : E[X]).roots.toFinset := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow,
      FiniteField.pow_card, sub_self]
  have hcard : (X ^ Fintype.card F - X : E[X]).roots.toFinset.card ≤
      (Finset.univ.image (algebraMap F E)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_X_pow_sub_X hq).le)
  rw [← Finset.eq_of_subset_of_card_le hsub hcard] at hroot
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hroot
  exact hβ ⟨a, ha⟩

variable [DecidableEq F]

/-- A Goppa code whose polynomial has degree `r` has minimum distance at least `r + 1`. -/
theorem natDegree_add_one_le_minDist_goppaCode {α : Fin n → E} (hα : Function.Injective α)
    {f : E[X]} (hf : ∀ i, f.eval (α i) ≠ 0) :
    ((f.natDegree + 1 : ℕ) : ℕ∞) ≤ minDist (goppaCode F α f : Set (Fin n → F)) :=
  le_minDist_alternantCode hα fun i => inv_ne_zero (hf i)

end Code

section Ensemble

variable {F E : Type*} [Field F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] {n r : ℕ}

/-- The index set of the Goppa ensemble: the monic irreducible polynomials of degree `r` over the
extension field that vanish at no locator. -/
@[expose] noncomputable def goppaPolynomials (α : Fin n → E) (r : ℕ) : Finset E[X] :=
  {f ∈ monicIrredOfDeg E r | ∀ i, f.eval (α i) ≠ 0}

theorem mem_goppaPolynomials {α : Fin n → E} {f : E[X]} :
    f ∈ goppaPolynomials α r ↔
      (f.Monic ∧ f.natDegree = r ∧ Irreducible f) ∧ ∀ i, f.eval (α i) ≠ 0 := by
  rw [goppaPolynomials, mem_filter, mem_monicIrredOfDeg_iff]

/-- [Roth2006], Problem 12.11(3), p. 389: the ensemble has at most `q ^ (m * r) / r` members. -/
theorem mul_card_goppaPolynomials_le (α : Fin n → E) (hr : 1 ≤ r) :
    r * #(goppaPolynomials α r) ≤ Fintype.card E ^ r :=
  (Nat.mul_le_mul_left r (card_filter_le _ _)).trans (mul_card_monicIrredOfDeg_bounds E hr).1

/-- For degree at least two every monic irreducible polynomial is in the ensemble. -/
theorem goppaPolynomials_eq (α : Fin n → E) (hr : 2 ≤ r) :
    goppaPolynomials α r = monicIrredOfDeg E r := by
  refine filter_true_of_mem fun f hf i h => ?_
  obtain ⟨-, hd, hi⟩ := (mem_monicIrredOfDeg_iff E r f).mp hf
  have : f.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi h)
  omega

/-- For degree one the ensemble leaves out the polynomials `X - α i`, one for each locator. -/
theorem card_goppaPolynomials_one {α : Fin n → E} (hα : Function.Injective α) :
    #(goppaPolynomials α 1) = Fintype.card E - n := by
  have h : goppaPolynomials α 1 = (univ.image α)ᶜ.map
      ⟨fun a => X - C a, fun a b hab => C_injective (sub_right_injective hab)⟩ := by
    ext f
    rw [mem_goppaPolynomials, mem_map]
    constructor
    · rintro ⟨⟨hm, hd, -⟩, hf⟩
      have hfX : f = X - C (-f.coeff 0) := by
        rw [C_neg, sub_neg_eq_add]
        exact hm.eq_X_add_C hd
      refine ⟨-f.coeff 0, mem_compl.mpr fun hmem => ?_, hfX.symm⟩
      obtain ⟨i, -, hi⟩ := mem_image.mp hmem
      refine hf i ?_
      rw [hfX, hi]
      simp
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨monic_X_sub_C a, natDegree_X_sub_C a, irreducible_X_sub_C a⟩, fun i h => ?_⟩
      refine mem_compl.mp ha (mem_image.mpr ⟨i, mem_univ i, ?_⟩)
      have h' : eval (α i) (X - C a) = 0 := h
      simpa [sub_eq_zero] using h'
  rw [h, card_map, card_compl, card_image_of_injective _ hα, card_univ, Fintype.card_fin]

open Classical in
/-- [Roth2006], Problem 12.11(4), p. 389: a nonzero word over `F` lies in at most `(n - 1) / r`
codes of the ensemble, counted with multiplicity. -/
theorem card_filter_mem_goppaCode_le {α : Fin n → E} (hα : Function.Injective α) (hr : 0 < r)
    {w : Fin n → F} (hw : w ≠ 0) :
    #{f ∈ goppaPolynomials α r | w ∈ goppaCode F α f} ≤ (n - 1) / r := by
  set p : E[X] := ∑ i, C (algebraMap F E (w i)) * Lagrange.nodal (univ.erase i) α with hp
  have hp0 : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    intro h0
    have h := congrArg (eval (α i)) h0
    rw [hp, eval_finsetSum, sum_eq_single i, eval_mul, eval_C, eval_zero, mul_eq_zero,
      FaithfulSMul.algebraMap_eq_zero_iff] at h
    · refine h.elim hi fun h => ?_
      rw [Lagrange.eval_nodal, prod_eq_zero_iff] at h
      obtain ⟨j, hj, hij⟩ := h
      exact ne_of_mem_erase hj (hα (sub_eq_zero.mp hij)).symm
    · intro j _ hj
      rw [eval_mul, Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hj.symm, mem_univ i⟩), mul_zero]
    · exact fun h => absurd (mem_univ i) h
  have hdeg : p.natDegree ≤ n - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    rw [Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [Nat.le_div_iff_mul_le hr]
  refine le_trans (Nat.mul_le_mul_right r (card_le_card fun f hf => ?_))
    ((card_filter_monicIrredOfDeg_dvd_mul_le E hp0 r).trans hdeg)
  obtain ⟨hfS, hfw⟩ := mem_filter.mp hf
  obtain ⟨hfI, hfα⟩ := mem_filter.mp hfS
  exact mem_filter.mpr ⟨hfI, (mem_goppaCode_iff_dvd hα hfα w).mp hfw⟩

/-- A Hamming ball of radius at least two contains all words of weight at most two. -/
private theorem two_mul_card_ball_ge [Fintype F] [DecidableEq F] {s : ℕ} (hs : 2 ≤ s) :
    2 + 2 * n + n * (n - 1) ≤ 2 * #{w : Fin n → F | hammingNorm w ≤ s} := by
  have hq : 1 ≤ Fintype.card F - 1 := Nat.le_sub_one_of_lt Fintype.one_lt_card
  have h := card_filter_hammingDist_le_eq_sum_choose_mul_pow (β := fun _ : Fin n => F)
    (fun _ => rfl) 0 s
  simp only [hammingDist_zero_left, Fintype.card_fin] at h
  have h3 : ∑ j ∈ range 3, n.choose j ≤ #{w : Fin n → F | hammingNorm w ≤ s} := by
    rw [h]
    refine (sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (pow_pos hq j)).trans
      (sum_le_sum_of_subset (range_subset_range.mpr (by omega)))
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right,
    zero_add, Nat.choose_two_right] at h3
  have := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  omega

/-- [Roth2006], Problem 12.11(5), p. 390: if
`(n - 1) * (V - 1) ≤ q ^ (m * r) - r * q ^ (m * r / 2)`, where `V` is the volume of the Hamming
ball of radius `d - 1` over `F`, then some code in the ensemble has minimum distance at least `d`.
Here `q ^ m` is the cardinality of the extension field. The redundancy is at most `m * r`, so up to
the factor `n - 1` and a lower-order term this is the condition of the Gilbert–Varshamov bound.

Roth assumes `m * r < n`, which gives `2 ≤ n`. For `r = 1` the ensemble has only `q ^ m - n`
members, fewer than the number of monic irreducible polynomials. That case needs the designed
distance when `d ≤ 2` and the estimate `n ^ 2 < q ^ m` otherwise. -/
theorem exists_le_minDist_goppaCode [Fintype F] [DecidableEq F] {α : Fin n → E}
    (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) (hr : 1 ≤ r) (hn : 2 ≤ n) {d : ℕ}
    (hd : (((n - 1) * (#{w : Fin n → F | hammingNorm w ≤ d - 1} - 1) : ℕ) : ℝ) ≤
      (Fintype.card E : ℝ) ^ r - r * (Fintype.card E : ℝ) ^ ((r : ℝ) / 2)) :
    ∃ f ∈ goppaPolynomials α r, (d : ℕ∞) ≤ minDist (goppaCode F α f : Set (Fin n → F)) := by
  classical
  set Q := Fintype.card E
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast Fintype.card_pos
  rcases hr.eq_or_lt with rfl | hr2
  · have hcard := card_goppaPolynomials_one hα
    have hnQ : n < Q := by
      have h := card_lt_card (s := univ.image α) (t := univ) (ssubset_univ_iff.mpr fun h => by
        obtain ⟨i, -, hi⟩ := mem_image.mp (h ▸ mem_univ (0 : E))
        exact hα0 i hi)
      rwa [card_image_of_injective _ hα, card_univ, card_univ, Fintype.card_fin] at h
    rcases le_or_gt d 2 with hd2 | hd2
    · obtain ⟨f, hf⟩ := card_pos.mp (hcard ▸ Nat.sub_pos_of_lt hnQ)
      obtain ⟨⟨-, hfd, -⟩, hfα⟩ := mem_goppaPolynomials.mp hf
      refine ⟨f, hf, le_trans ?_ (natDegree_add_one_le_minDist_goppaCode hα hfα)⟩
      rw [hfd]
      exact_mod_cast hd2
    refine exists_le_minDist_of_multiplicity_le
      (fun w hw => card_filter_mem_goppaCode_le hα one_pos hw) ?_
    rw [Nat.div_one, hcard]
    have hball := two_mul_card_ball_ge (F := F) (n := n) (s := d - 1) (by omega)
    set V := #{w : Fin n → F | hammingNorm w ≤ d - 1}
    have hVn : n * n ≤ (n - 1) * (V - 1) + 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨v, hv⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
      rw [hv] at hball ⊢
      have h1 : 2 + k - 1 = k + 1 := by omega
      rw [h1] at hball ⊢
      rw [Nat.add_sub_cancel]
      have h2 := Nat.mul_le_mul_left (k + 1) hball
      have h3 : 0 ≤ k ^ 3 + 4 * k ^ 2 + 3 * k := Nat.zero_le _
      nlinarith
    push_cast at hd
    rw [pow_one, one_mul, ← Real.sqrt_eq_rpow] at hd
    have hs : (n : ℝ) < √Q := by
      have h1 : (1 : ℝ) < √Q := Real.lt_sqrt_of_sq_lt (by
        rw [one_pow]; exact_mod_cast (show 1 < Q by omega))
      have h2 : ((n * n : ℕ) : ℝ) ≤ (((n - 1) * (V - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hVn
      push_cast at h2
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [sq]
      linarith
    have h3 : (((n - 1) * (V - 1) + n : ℕ) : ℝ) < Q := by
      push_cast
      linarith
    have h4 : (n - 1) * (V - 1) + n < Q := by exact_mod_cast h3
    omega
  · refine exists_le_minDist_of_multiplicity_le
      (fun w hw => card_filter_mem_goppaCode_le hα (by omega) hw) ?_
    rw [goppaPolynomials_eq α hr2]
    refine div_mul_lt_card_monicIrredOfDeg E hr ?_
    have hfloor : (Q : ℝ) ^ (r / 2) ≤ (Q : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ Nat.cast_div_le
    have h : (((n - 1) * (#{w : Fin n → F | hammingNorm w ≤ d - 1} - 1) + r * Q ^ (r / 2) : ℕ) : ℝ)
        ≤ ((Q ^ r : ℕ) : ℝ) := by
      push_cast at hd ⊢
      have := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg (α := ℝ) r)
      linarith
    exact_mod_cast h

end Ensemble

end Cslib.Code
