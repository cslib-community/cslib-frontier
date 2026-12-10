/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Multilinearity
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.Fin.Counting
import CslibFrontier.Foundations.Data.Hamming.Expansion
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polynomial soundness of the individual-degree-`d` axis-parallel test

This module generalizes Babai–Fortnow–Lund's polynomial soundness theorem for the axis-parallel
multilinearity test (Section 5 of [BabaiFortnowLund1991], `d = 1`) to arbitrary individual degree
`d : ℕ`, unifying both the general-`d` low-degree test and `d = 1` multilinearity soundness
(`CslibFrontier.Foundations.Data.Code.MultilinearitySoundness`):

1. **Univariate and multivariate degree-`d` predicates (`Cslib.Code.IsPolyDeg`,
   `Cslib.Code.IsIndividualDeg`):** a function `g : (Fin n → F) → F` over a field `F`
   satisfies `IsIndividualDeg d g` iff every axis-parallel restriction agrees with a univariate
   polynomial of degree at most `d`, iff `g` is the evaluation of some
   `P ∈ MvPolynomial.restrictDegree (Fin n) F d`
   (`Cslib.Code.isIndividualDeg_eval_of_mem_restrictDegree`,
   `Cslib.Code.exists_mem_restrictDegree_of_isIndividualDeg`). At `d = 1` these coincide with
   `Cslib.Code.IsAffineFun` and `Cslib.Code.IsMultilinear`
   (`Cslib.Code.isPolyDeg_one_iff_isAffineFun`,
   `Cslib.Code.isIndividualDeg_one_iff_isMultilinear`).
2. **Self-improvement lemma (`Cslib.Code.IsIndividualDeg.hammingDist_le_of_two_mul_le_approx`):**
   generalizing BFL Lemma 5.10 from `1` to `d` intersection points per distinct axis-parallel
   degree-`≤ d` line: if `IsIndividualDeg d g` and `2 * hammingDist f g ≤ |F| ^ n`, then
   `hammingDist f g ≤ (2 n + 1) (∑ᵢ |Wᵢ| + n δ |F| ^ n) + 2 n ^ 2 d |F| ^ (n - 1)`.
3. **Dimension induction via `(d + 1)`-slice Lagrange interpolation
   (`Cslib.Code.exists_isIndividualDeg_hammingDist_lt_of_approx`,
   `Cslib.Code.exists_restrictDegree_hammingDist_lt_of_lineOracle`):**
   when `|F| ≥ 20 n ^ 2 d (d + 1)`, `δ ≤ 1 / (200 n ^ 2 (d + 1))`, and
   `ε ≤ 1 / (400 n ^ 3 (d + 1))` (reducing at `d = 1` to the exact BFL constants `40 n ^ 2`,
   `1 / (400 n ^ 2)`, `1 / (800 n ^ 3)`), if in every direction fewer than an `ε` fraction of
   lines fail `IsApproxPolyDeg d δ` (which forces `0 ≤ δ`), or if `0 ≤ δ` and a degree-`≤ d`
   axis-line oracle agrees with `f` with expected rejection probability `< ε * δ / n`, then `f`
   agrees with a degree-`≤ d` polynomial outside fewer than a `3 n ^ 2 (ε + δ + d / |F|)` fraction
   of `F ^ n`.
4. **Schwartz–Zippel bound (`Cslib.Code.card_eval_eq_zero_le_of_restrictDegree`):**
   any nonzero polynomial in `MvPolynomial.restrictDegree (Fin n) F d` has at most
   `n * d * |F| ^ (n - 1)` zeros in `F ^ n`.

*Note on citations*: the primary PDF for [BabaiFortnowLund1991] was not re-verified on disk here;
the section/lemma/theorem numbers follow `CslibFrontier.Foundations.Data.Code.Multilinearity`
(locator not re-verified against primary PDF). The general-`d` extension is an original formal
generalization of that argument.

## Main definitions

* `Cslib.Code.IsPolyDeg`: univariate function agreeing with a polynomial of degree at most `d`.
* `Cslib.Code.IsIndividualDeg`: multivariate function whose every axis-parallel restriction has
  `IsPolyDeg d`.
* `Cslib.Code.IsApproxPolyDeg`, `Cslib.Code.wrongPointsApproxDeg`: `δ`-approximate degree-`≤ d`
  axis lines.

## Main results

* `Cslib.Code.isPolyDeg_one_iff_isAffineFun`, `Cslib.Code.isIndividualDeg_one_iff_isMultilinear`:
  exact equivalence with `IsAffineFun` and `IsMultilinear` at `d = 1`.
* `Cslib.Code.exists_mem_restrictDegree_of_isIndividualDeg`: equivalence with
  `MvPolynomial.restrictDegree (Fin n) F d`.
* `Cslib.Code.card_eval_eq_zero_le_of_restrictDegree`: Schwartz–Zippel bound for
  `MvPolynomial.restrictDegree (Fin n) F d`.
* `Cslib.Code.IsIndividualDeg.hammingDist_le_of_two_mul_le_approx`: general-`d` self-improvement.
* `Cslib.Code.exists_isIndividualDeg_hammingDist_lt_of_approx`,
  `Cslib.Code.exists_restrictDegree_hammingDist_lt_of_lineOracle`: polynomial soundness of the
  individual-degree-`d` axis-line test.

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*, Section 5][BabaiFortnowLund1991]
-/

public section

namespace Cslib.Code

open Finset Function MvPolynomial Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Univariate and multivariate individual-degree-`d` predicates -/

/-- A univariate function `g : F → F` has degree at most `d` when it equals `P.eval` for some
univariate polynomial `P` with `P.natDegree ≤ d`. -/
@[expose] def IsPolyDeg (d : ℕ) (g : F → F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = g t

/-- A multivariate function `f : (ι → F) → F` has individual degree at most `d` when its
restriction to every axis-parallel line has `IsPolyDeg d`. -/
@[expose] def IsIndividualDeg {ι : Type*} [DecidableEq ι] (d : ℕ) (f : (ι → F) → F) : Prop :=
  ∀ x i, IsPolyDeg d (lineRestrict f x i)

omit [Fintype F] [DecidableEq F] in
/-- Univariate degree at most `1` coincides with `Cslib.Code.IsAffineFun`. -/
theorem isPolyDeg_one_iff_isAffineFun {g : F → F} : IsPolyDeg 1 g ↔ IsAffineFun g := by
  constructor
  · rintro ⟨P, hP, hPeval⟩
    refine ⟨P.coeff 1, P.coeff 0, fun t => ?_⟩
    rw [← hPeval t,
      Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hP)]
    simp
  · rintro ⟨a, b, hg⟩
    exact ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, by compute_degree!,
      fun t => by simp [hg t]⟩

omit [Fintype F] [DecidableEq F] in
/-- Individual degree at most `1` coincides with `Cslib.Code.IsMultilinear`. -/
theorem isIndividualDeg_one_iff_isMultilinear {ι : Type*} [DecidableEq ι] {f : (ι → F) → F} :
    IsIndividualDeg 1 f ↔ IsMultilinear f :=
  forall₂_congr fun _ _ => isPolyDeg_one_iff_isAffineFun

omit [Fintype F] [DecidableEq F] in
private theorem card_le_of_eqOn_isPolyDeg_ne {d : ℕ} {g₁ g₂ : F → F} {S : Finset F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂) (hne : g₁ ≠ g₂)
    (heq : ∀ t ∈ S, g₁ t = g₂ t) : #S ≤ d := by
  classical
  obtain ⟨P₁, hP₁, he₁⟩ := h₁
  obtain ⟨P₂, hP₂, he₂⟩ := h₂
  have hsub_ne : P₁ - P₂ ≠ 0 := fun h0 => hne <| funext fun t => by
    have : (P₁ - P₂).eval t = 0 := by simp [h0]
    rwa [Polynomial.eval_sub, he₁ t, he₂ t, sub_eq_zero] at this
  have hsub : S ⊆ (P₁ - P₂).roots.toFinset := fun t ht => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, he₁ t, he₂ t, heq t ht, sub_self]
  calc #S
      ≤ (P₁ - P₂).roots.toFinset.card := card_le_card hsub
    _ ≤ (P₁ - P₂).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P₁ - P₂).natDegree := Polynomial.card_roots' _
    _ ≤ d := (Polynomial.natDegree_sub_le P₁ P₂).trans (max_le hP₁ hP₂)

/-- Two distinct degree-`≤ d` univariate functions agree on at most `d` points. -/
theorem card_eq_le_of_isPolyDeg_ne {d : ℕ} {g₁ g₂ : F → F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂) (hne : g₁ ≠ g₂) :
    #{t : F | g₁ t = g₂ t} ≤ d :=
  card_le_of_eqOn_isPolyDeg_ne h₁ h₂ hne fun _ ht => (mem_filter.mp ht).2

/-- Two degree-`≤ d` univariate functions agreeing on `d + 1` distinct points are equal. -/
theorem isPolyDeg_eq_of_card_eq_gt {d : ℕ} {g₁ g₂ : F → F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂)
    (hcard : d < #{t : F | g₁ t = g₂ t}) : g₁ = g₂ :=
  by_contra fun hne => not_le_of_gt hcard (card_eq_le_of_isPolyDeg_ne h₁ h₂ hne)

omit [Fintype F] [DecidableEq F] in
/-- Every polynomial in `MvPolynomial.restrictDegree ι F d` evaluates to an `IsIndividualDeg d`
function. -/
theorem isIndividualDeg_eval_of_mem_restrictDegree {ι : Type*} [DecidableEq ι] {d : ℕ}
    {P : MvPolynomial ι F} (hP : P ∈ MvPolynomial.restrictDegree ι F d) :
    IsIndividualDeg d (fun x => MvPolynomial.eval x P) := by
  classical
  intro x i
  let Q : F[X] := MvPolynomial.eval₂ Polynomial.C
    (fun j : ι => if j = i then Polynomial.X else Polynomial.C (x j)) P
  refine ⟨Q, ?_, fun t => ?_⟩
  · dsimp only [Q]
    rw [MvPolynomial.eval₂_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    have hm_le : m i ≤ d := (MvPolynomial.mem_restrictDegree ι P d).mp hP m hm i
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ j ∈ m.support, ((if j = i then Polynomial.X else Polynomial.C (x j)) ^ m j).natDegree
        ≤ ∑ j ∈ m.support, if j = i then m i else 0 := Finset.sum_le_sum fun j _ => by
          split_ifs with hj
          · subst hj; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
          · rw [← Polynomial.C_pow, Polynomial.natDegree_C]
      _ ≤ m i := by rw [Finset.sum_ite_eq']; split_ifs <;> omega
      _ ≤ d := hm_le
  · change Polynomial.evalRingHom t _ = _
    rw [MvPolynomial.hom_eval₂]
    simp only [MvPolynomial.eval]
    congr 1
    · ext c; simp
    · funext j; split_ifs with hj <;> simp [hj]

omit [Fintype F] [DecidableEq F] in
/-- Any `IsIndividualDeg d` function over a field `F` is the evaluation of a polynomial
in `MvPolynomial.restrictDegree (Fin n) F d`. -/
theorem exists_mem_restrictDegree_of_isIndividualDeg {n d : ℕ}
    {f : (Fin n → F) → F} (hf : IsIndividualDeg d f) :
    ∃ P ∈ MvPolynomial.restrictDegree (Fin n) F d, ∀ x, MvPolynomial.eval x P = f x := by
  classical
  by_cases hS : ∃ S : Finset F, #S = d + 1
  · obtain ⟨S, hScard⟩ := hS
    let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
    let h : Fin (d + 1) ↪ F := ⟨fun k => (e k).val, fun _ _ hab => e.injective (Subtype.ext hab)⟩
    obtain ⟨P, hPdeg, -, hPgrid⟩ :=
      exists_degreeOf_le_eval_eq_lowDegreeExtension h (fun u => f (fun i => h (u i)))
    have hPmem : P ∈ MvPolynomial.restrictDegree (Fin n) F d :=
      (MvPolynomial.mem_restrictDegree _ _ _).mpr fun m hm i =>
        (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
          (by simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hPdeg i)
    have hPind := isIndividualDeg_eval_of_mem_restrictDegree hPmem
    have hagree : ∀ (k : ℕ) (x : Fin n → F),
        (∀ i : Fin n, k ≤ i.val → ∃ u : Fin (d + 1), x i = h u) →
        MvPolynomial.eval x P = f x := by
      intro k
      induction k with
      | zero =>
        intro x hx
        choose u hu using fun i => hx i (Nat.zero_le _)
        rw [show x = fun i => h (u i) from funext hu, hPgrid u]
      | succ k ih =>
        intro x hx
        by_cases hk : k < n
        · let i₀ : Fin n := ⟨k, hk⟩
          have hline_eq : lineRestrict (fun z => MvPolynomial.eval z P) x i₀ =
              lineRestrict f x i₀ := by
            by_contra hne
            have := card_le_of_eqOn_isPolyDeg_ne (hPind x i₀) (hf x i₀) hne fun t ht =>
              ih (update x i₀ t) fun j hj => by
                by_cases hji : j = i₀
                · subst hji
                  refine ⟨e.symm ⟨t, ht⟩, ?_⟩
                  simp only [update_self, h]
                  exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩).symm
                · simpa only [Function.update_of_ne hji] using hx j
                    (lt_of_le_of_ne hj fun hjk => hji (Fin.ext hjk.symm))
            omega
          simpa [lineRestrict] using congrFun hline_eq (x i₀)
        · exact ih x fun i hi => hx i (by omega)
    exact ⟨P, hPmem, fun x => hagree n x fun i hi => absurd i.isLt (not_lt_of_ge hi)⟩
  · have : Finite F := not_infinite_iff_finite.mp fun _ =>
      hS (Infinite.exists_subset_card_eq F (d + 1))
    have := Fintype.ofFinite F
    have hd : Fintype.card F ≤ d := not_lt.mp fun hlt =>
      let ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) hlt
      hS ⟨S, hScard⟩
    obtain ⟨P, hPdeg, -, hPeval⟩ :=
      exists_degreeOf_le_eval_eq_lowDegreeExtension (Function.Embedding.refl F) f
    exact ⟨P, (MvPolynomial.mem_restrictDegree _ _ _).mpr fun m hm i =>
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        ((hPdeg i).trans ((Nat.sub_le _ _).trans hd)), hPeval⟩

/-- **Schwartz–Zippel bound** for polynomials in `MvPolynomial.restrictDegree (Fin n) F d`:
a nonzero polynomial of individual degree at most `d` has at most `n * d * |F| ^ (n - 1)` roots
in `F ^ n`. -/
theorem card_eval_eq_zero_le_of_restrictDegree {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P ∈ MvPolynomial.restrictDegree (Fin n) F d)
    (hP0 : P ≠ 0) :
    #{x : Fin n → F | MvPolynomial.eval x P = 0} ≤ n * d * Fintype.card F ^ (n - 1) := by
  have htot : P.totalDegree ≤ n * d := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    calc m.sum (fun _ e => e) = ∑ i : Fin n, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
      _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ =>
          (MvPolynomial.mem_restrictDegree (Fin n) P d).mp hP m hm i
      _ = n * d := by simp
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hP0 htot
  cases n with
  | zero =>
    have hne : MvPolynomial.eval default P ≠ 0 := by simpa using hsz
    have hempty : ({x : Fin 0 → F | MvPolynomial.eval x P = 0} : Finset (Fin 0 → F)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ => by rw [Subsingleton.elim x default]; exact hne
    rw [hempty]
    simp
  | succ m =>
    rw [pow_succ, ← mul_assoc] at hsz
    exact Nat.le_of_mul_le_mul_right hsz Fintype.card_pos

/-! ### `δ`-approximate degree-`d` axis-line testing (generalized BFL Theorem 5.13) -/

/-- A univariate function is `δ`-approximately of degree at most `d` when some degree-`≤ d`
function agrees with it outside at most `δ * |F|` points. -/
@[expose] def IsApproxPolyDeg (d : ℕ) (δ : ℝ) (g : F → F) : Prop :=
  ∃ ℓ : F → F, IsPolyDeg d ℓ ∧ (#(univ.filter fun t => g t ≠ ℓ t) : ℝ) ≤ δ * Fintype.card F

/-- `0`-approximate degree `≤ d` is exact degree `≤ d`. -/
@[simp] theorem isApproxPolyDeg_zero {d : ℕ} {g : F → F} :
    IsApproxPolyDeg d (0 : ℝ) g ↔ IsPolyDeg d g := by
  refine ⟨fun ⟨ℓ, hℓ, hle⟩ => ?_, fun hg => ⟨g, hg, by simp⟩⟩
  simp only [zero_mul, Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff, mem_univ,
    true_implies, not_not] at hle
  rwa [funext hle]

open Classical in
/-- Points whose axis-parallel line in direction `i` is not `δ`-approximately of degree `≤ d`. -/
@[expose] noncomputable def wrongPointsApproxDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | ¬IsApproxPolyDeg d δ (lineRestrict f x i)}

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem lineRestrict_update {n : ℕ} (f : (Fin n → F) → F) (x : Fin n → F) (i : Fin n)
    (t : F) : lineRestrict f (update x i t) i = lineRestrict f x i :=
  funext fun _ => by simp [lineRestrict]

open Classical in
private theorem mem_wrongPointsApproxDeg_update {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (x : Fin n → F) (i : Fin n) (t : F) :
    update x i t ∈ wrongPointsApproxDeg f d δ i ↔ x ∈ wrongPointsApproxDeg f d δ i := by
  simp [wrongPointsApproxDeg, lineRestrict_update]

open Classical in
private noncomputable def lineApproxDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ) (i : Fin n)
    (x : Fin n → F) : F → F :=
  if h : IsApproxPolyDeg d δ (lineRestrict f (update x i 0) i) then h.choose else fun _ => 0

open Classical in
private theorem lineApproxDeg_update {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ) (i : Fin n)
    (x : Fin n → F) (t : F) : lineApproxDeg f d δ i (update x i t) = lineApproxDeg f d δ i x := by
  simp [lineApproxDeg]

open Classical in
private theorem isPolyDeg_lineApproxDeg {n : ℕ} {f : (Fin n → F) → F} {d : ℕ} {δ : ℝ} {i : Fin n}
    {x : Fin n → F} (hx : x ∉ wrongPointsApproxDeg f d δ i) :
    IsPolyDeg d (lineApproxDeg f d δ i x) := by
  have hx' : IsApproxPolyDeg d δ (lineRestrict f (update x i 0) i) := by
    simpa [wrongPointsApproxDeg, lineRestrict_update] using hx
  simpa [lineApproxDeg, hx'] using hx'.choose_spec.1

open Classical in
private theorem card_lineApproxDeg_disagree_le {n : ℕ} {f : (Fin n → F) → F} {d : ℕ} {δ : ℝ}
    {i : Fin n} {x : Fin n → F} (hx : x ∉ wrongPointsApproxDeg f d δ i) :
    (#(univ.filter fun t => lineRestrict f x i t ≠ lineApproxDeg f d δ i x t) : ℝ) ≤
      δ * Fintype.card F := by
  have hx' : IsApproxPolyDeg d δ (lineRestrict f (update x i 0) i) := by
    simpa [wrongPointsApproxDeg, lineRestrict_update] using hx
  simpa [lineApproxDeg, hx', ← lineRestrict_update f x i 0] using hx'.choose_spec.2

open Classical in
private noncomputable def corruptPointsDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | x ∉ wrongPointsApproxDeg f d δ i ∧ f x ≠ lineApproxDeg f d δ i x (x i)}

/-- Decompose `#S` into fibers along axis-parallel lines in direction `i`, indexed by base points
`u` with `u i = 0`. -/
private theorem card_eq_sum_axisFibers {n : ℕ} (S : Finset (Fin n → F)) (i : Fin n) :
    #S = ∑ u ∈ (univ.filter fun u : Fin n → F => u i = 0), #{t : F | update u i t ∈ S} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => update x i 0)
    (t := univ.filter fun u : Fin n → F => u i = 0) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hui : u i = 0 := (mem_filter.mp hu).2
  refine Finset.card_bij (fun x _ => x i) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_)
    (fun t ht => ⟨update u i t, ?_, by simp⟩)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    simpa only [← hx.2, update_idem, update_eq_self] using hx.1
  · simp only [mem_filter] at hx₁ hx₂
    calc x₁ = update (update x₁ i 0) i (x₁ i) := by simp
      _ = update (update x₂ i 0) i (x₂ i) := by rw [hx₁.2, hx₂.2, h]
      _ = x₂ := by simp
  · simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨ht, by rw [update_idem, ← hui, update_eq_self]⟩

private theorem card_axisBases {n : ℕ} (i : Fin n) :
    #(univ.filter fun u : Fin n → F => u i = 0) = Fintype.card F ^ (n - 1) := by
  simpa [Fintype.piFinset_univ] using
    Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset F) i (mem_univ 0)

open Classical in
private theorem card_corruptPointsDeg_le {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (i : Fin n) :
    (#(corruptPointsDeg f d δ i) : ℝ) ≤ δ * (Fintype.card F : ℝ) ^ n := by
  rw [card_eq_sum_axisFibers _ i, Nat.cast_sum]
  calc ∑ u ∈ (univ.filter fun u : Fin n → F => u i = 0),
          (#{t : F | update u i t ∈ corruptPointsDeg f d δ i} : ℝ)
      ≤ ∑ _u ∈ (univ.filter fun u : Fin n → F => u i = 0), (δ * Fintype.card F) := by
        refine sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ wrongPointsApproxDeg f d δ i
        · have hempty : ({t : F | update u i t ∈ corruptPointsDeg f d δ i} : Finset F) = ∅ :=
            filter_eq_empty_iff.mpr fun t _ => by
              simp [corruptPointsDeg, mem_wrongPointsApproxDeg_update, hu]
          simpa [hempty] using mul_nonneg hδ (Nat.cast_nonneg _)
        · have heq : ({t : F | update u i t ∈ corruptPointsDeg f d δ i} : Finset F) =
              univ.filter fun t => lineRestrict f u i t ≠ lineApproxDeg f d δ i u t :=
            Finset.ext fun t => by
              simp only [mem_filter, mem_univ, true_and]
              simp [corruptPointsDeg, mem_wrongPointsApproxDeg_update, lineApproxDeg_update,
                lineRestrict, hu]
          simpa only [heq] using card_lineApproxDeg_disagree_le hu
    _ = (Fintype.card F : ℝ) ^ (n - 1) * (δ * Fintype.card F) := by
        rw [sum_const, nsmul_eq_mul, card_axisBases]; push_cast; rfl
    _ = δ * (Fintype.card F : ℝ) ^ n := by
        rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel (Fin.pos i)]

open Classical in
private noncomputable def agreePointsApproxDeg {n : ℕ} (f g : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | x ∉ wrongPointsApproxDeg f d δ i ∧ lineApproxDeg f d δ i x ≠ lineRestrict g x i ∧
    lineApproxDeg f d δ i x (x i) = g x}

open Classical in
/-- Each line in direction `i` has at most `d` points where two distinct degree-`≤ d` fits agree,
so `agreePointsApproxDeg` has size at most `d * |F| ^ (n - 1)`. -/
private theorem card_agreePointsApproxDeg_le {n d : ℕ} {f g : (Fin n → F) → F}
    (hg : IsIndividualDeg d g) (δ : ℝ) (i : Fin n) :
    #(agreePointsApproxDeg f g d δ i) ≤ d * Fintype.card F ^ (n - 1) := by
  rw [card_eq_sum_axisFibers _ i]
  calc ∑ u ∈ (univ.filter fun u : Fin n → F => u i = 0),
          #{t : F | update u i t ∈ agreePointsApproxDeg f g d δ i}
      ≤ ∑ _u ∈ (univ.filter fun u : Fin n → F => u i = 0), d := by
        refine sum_le_sum fun u _ => ?_
        by_cases hu : u ∉ wrongPointsApproxDeg f d δ i ∧
            lineApproxDeg f d δ i u ≠ lineRestrict g u i
        · have heq : ({t : F | update u i t ∈ agreePointsApproxDeg f g d δ i} : Finset F) =
              univ.filter fun t => lineApproxDeg f d δ i u t = lineRestrict g u i t :=
            Finset.ext fun t => by
              simp only [mem_filter, mem_univ, true_and]
              simp [agreePointsApproxDeg, mem_wrongPointsApproxDeg_update, lineApproxDeg_update,
                lineRestrict_update, lineRestrict, hu.1, hu.2]
          rw [heq]
          exact card_eq_le_of_isPolyDeg_ne (isPolyDeg_lineApproxDeg hu.1) (hg u i) hu.2
        · have hempty : ({t : F | update u i t ∈ agreePointsApproxDeg f g d δ i} : Finset F) =
              ∅ :=
            filter_eq_empty_iff.mpr fun t _ => by
              simp only [agreePointsApproxDeg, mem_filter, mem_univ, true_and,
                mem_wrongPointsApproxDeg_update, lineApproxDeg_update, lineRestrict_update,
                not_and]
              exact fun h1 h2 _ => hu ⟨h1, h2⟩
          simp [hempty]
    _ = d * Fintype.card F ^ (n - 1) := by rw [sum_const, smul_eq_mul, card_axisBases, mul_comm]

/-- **Self-improvement lemma for individual degree `d`** (generalizing BFL Lemma 5.10):
if `IsIndividualDeg d g` and `2 * hammingDist f g ≤ |F| ^ n`, then
`hammingDist f g ≤ (2 n + 1) (∑ᵢ |Wᵢ| + n δ |F| ^ n) + 2 n ^ 2 d |F| ^ (n - 1)`. -/
theorem IsIndividualDeg.hammingDist_le_of_two_mul_le_approx {n d : ℕ} {f g : (Fin n → F) → F}
    (hg : IsIndividualDeg d g) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : 2 * hammingDist f g ≤ Fintype.card F ^ n) :
    (hammingDist f g : ℝ) ≤ (2 * (n : ℝ) + 1) * (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
        n * δ * (Fintype.card F : ℝ) ^ n) +
      2 * (n : ℝ) ^ 2 * (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
  classical
  let B : Finset (Fin n → F) := {x | f x ≠ g x}
  let W : Finset (Fin n → F) := univ.biUnion (wrongPointsApproxDeg f d δ)
  let C : Finset (Fin n → F) := univ.biUnion (corruptPointsDeg f d δ)
  let I : Finset (Fin n → F) := univ.biUnion (agreePointsApproxDeg f g d δ)
  let S : Finset (Fin n → F) := B \ (W ∪ C)
  have hcl : lineClosure S \ S ⊆ (W ∪ C) ∪ I := by
    intro y hy
    obtain ⟨⟨i, t, hs⟩, hyS⟩ := by simpa only [mem_sdiff, mem_lineClosure] using hy
    simp only [S, B, W, C, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, mem_biUnion,
      not_or, not_exists] at hs hyS
    simp only [W, C, I, mem_union, mem_biUnion, mem_univ, true_and]
    by_cases hyW : ∃ j, y ∈ wrongPointsApproxDeg f d δ j
    · exact Or.inl (Or.inl hyW)
    by_cases hyC : ∃ j, y ∈ corruptPointsDeg f d δ j
    · exact Or.inl (Or.inr hyC)
    right
    push Not at hyW hyC
    have hfy : f y = g y := not_ne_iff.mp fun hne => hyS ⟨hne, hyW, hyC⟩
    have hxC : f (update y i t) = lineApproxDeg f d δ i y t := by
      simpa [corruptPointsDeg, lineApproxDeg_update, hs.2.1 i] using hs.2.2 i
    have hyC' : f y = lineApproxDeg f d δ i y (y i) := by
      simpa [corruptPointsDeg, hyW i] using hyC i
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, hyW i, fun heq => hs.1 ?_, hyC'.symm.trans hfy⟩⟩
    exact hxC.trans (congrFun heq t)
  have hexp : #S ≤ 2 * n * #(lineClosure S \ S) :=
    card_le_two_mul_card_lineClosure_sdiff
      ((Nat.mul_le_mul_left 2 (card_le_card sdiff_subset)).trans h)
  have hW : (#W : ℝ) ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) :=
    mod_cast (card_biUnion_le : #W ≤ ∑ i, #(wrongPointsApproxDeg f d δ i))
  have hC : (#C : ℝ) ≤ n * δ * (Fintype.card F : ℝ) ^ n := by
    calc (#C : ℝ) ≤ ∑ i, (#(corruptPointsDeg f d δ i) : ℝ) := by
          exact_mod_cast (card_biUnion_le : #C ≤ ∑ i, #(corruptPointsDeg f d δ i))
      _ ≤ ∑ _i : Fin n, δ * (Fintype.card F : ℝ) ^ n :=
          sum_le_sum fun i _ => card_corruptPointsDeg_le f d hδ i
      _ = n * δ * (Fintype.card F : ℝ) ^ n := by simp [mul_assoc]
  have hWC : (#(W ∪ C) : ℝ) ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
      n * δ * (Fintype.card F : ℝ) ^ n :=
    ((Nat.cast_le.mpr (card_union_le W C)).trans_eq (Nat.cast_add _ _)).trans (add_le_add hW hC)
  have hI : (#I : ℝ) ≤ n * ((d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1)) := by
    calc (#I : ℝ) ≤ ∑ i, (#(agreePointsApproxDeg f g d δ i) : ℝ) :=
          mod_cast (card_biUnion_le : #I ≤ ∑ i, #(agreePointsApproxDeg f g d δ i))
      _ ≤ ∑ _i : Fin n, (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) :=
          sum_le_sum fun i _ => mod_cast card_agreePointsApproxDeg_le hg δ i
      _ = n * ((d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1)) := by simp
  have hBS : #B ≤ #S + #(W ∪ C) :=
    (card_le_card (subset_union_left.trans_eq sdiff_union_self_eq_union.symm)).trans
      (card_union_le S (W ∪ C))
  have hnat : #B ≤ (2 * n + 1) * #(W ∪ C) + 2 * n * #I := by
    have hcl' := (card_le_card hcl).trans (card_union_le (W ∪ C) I)
    calc #B ≤ 2 * n * (#(W ∪ C) + #I) + #(W ∪ C) :=
          hBS.trans (Nat.add_le_add_right (hexp.trans (Nat.mul_le_mul_left _ hcl')) _)
      _ = (2 * n + 1) * #(W ∪ C) + 2 * n * #I := by ring
  calc (hammingDist f g : ℝ) ≤ (2 * (n : ℝ) + 1) * #(W ∪ C) + 2 * (n : ℝ) * #I := mod_cast hnat
    _ ≤ (2 * (n : ℝ) + 1) * (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
          n * δ * (Fintype.card F : ℝ) ^ n) +
        2 * (n : ℝ) * ((n : ℝ) * ((d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1))) := by gcongr
    _ = _ := by ring

private theorem IsIndividualDeg.hammingDist_le_of_le_mul_approx {k d : ℕ} {f g : (Fin k → F) → F}
    (hg : IsIndividualDeg d g) {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 2 * c ≤ 1)
    (h : (hammingDist f g : ℝ) ≤ c * (Fintype.card F : ℝ) ^ k) :
    (hammingDist f g : ℝ) ≤ (2 * (k : ℝ) + 1) * (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
        k * δ * (Fintype.card F : ℝ) ^ k) +
      2 * (k : ℝ) ^ 2 * (d : ℝ) * (Fintype.card F : ℝ) ^ (k - 1) := by
  have h2 : ((2 * hammingDist f g : ℕ) : ℝ) ≤ ((Fintype.card F ^ k : ℕ) : ℝ) := by
    cast_linarith only [h, mul_assoc (2 : ℝ) c ((Fintype.card F : ℝ) ^ k),
      mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ k) hc]
  exact hg.hammingDist_le_of_two_mul_le_approx hδ (by exact_mod_cast h2)

open Classical in
private theorem card_wrongPointsApproxDeg_succ {n : ℕ} (f : (Fin (n + 1) → F) → F) (d : ℕ) (δ : ℝ)
    (j : Fin n) :
    #(wrongPointsApproxDeg f d δ j.succ) =
      ∑ t, #(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) := by
  have hline (x : Fin (n + 1) → F) :
      lineRestrict f x j.succ = lineRestrict (fun y => f (Fin.cons (x 0) y)) (Fin.tail x) j :=
    funext fun _ => by simp [lineRestrict, Fin.cons_update]
  simp only [wrongPointsApproxDeg, hline]
  exact Fin.card_filter_zero_tail
    (fun t y => ¬IsApproxPolyDeg d δ (lineRestrict (fun y => f (Fin.cons t y)) y j))

private theorem sum_sum_card_wrongPointsApproxDeg_le {n : ℕ} (f : (Fin (n + 1) → F) → F) (d : ℕ)
    (δ : ℝ) :
    ∑ t, ∑ j : Fin n, #(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) ≤
      ∑ i, #(wrongPointsApproxDeg f d δ i) := by
  rw [Fin.sum_univ_succ, sum_comm]
  simpa only [← card_wrongPointsApproxDeg_succ] using Nat.le_add_left _ _

/-- Lagrange interpolation of `d + 1` slice functions along coordinate `0`. -/
private noncomputable def lagrangeSlices {n d : ℕ} (nodes : Fin (d + 1) ↪ F)
    (gs : Fin (d + 1) → (Fin n → F) → F) : (Fin (n + 1) → F) → F :=
  fun x => ∑ r : Fin (d + 1), (Lagrange.basis univ nodes r).eval (x 0) * gs r (Fin.tail x)

omit [Fintype F] [DecidableEq F] in
private theorem isIndividualDeg_lagrangeSlices {n d : ℕ} (nodes : Fin (d + 1) ↪ F)
    {gs : Fin (d + 1) → (Fin n → F) → F} (hgs : ∀ r, IsIndividualDeg d (gs r)) :
    IsIndividualDeg d (lagrangeSlices nodes gs) := by
  classical
  intro x i
  refine Fin.cases ?_ ?_ i
  · refine ⟨∑ r : Fin (d + 1), Polynomial.C (gs r (Fin.tail x)) * Lagrange.basis univ nodes r,
      ?_, fun t => ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans ?_)
      rw [Lagrange.natDegree_basis nodes.injective.injOn (mem_univ r), card_univ, Fintype.card_fin]
      omega
    · rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun r _ => by
        simp [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  · intro j
    choose Pr hPr_deg hPr_eval using fun r => hgs r (Fin.tail x) j
    refine ⟨∑ r : Fin (d + 1),
      Polynomial.C ((Lagrange.basis univ nodes r).eval (x 0)) * Pr r, ?_, fun t => ?_⟩
    · exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans (hPr_deg r))
    · rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h0 : update x j.succ t 0 = x 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      simp only [lineRestrict, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, h0, Fin.tail_update_succ, hPr_eval r t]

omit [Fintype F] [DecidableEq F] in
private theorem lagrangeSlices_cons_node {n d : ℕ} (nodes : Fin (d + 1) ↪ F)
    (gs : Fin (d + 1) → (Fin n → F) → F) (r : Fin (d + 1)) (y : Fin n → F) :
    lagrangeSlices nodes gs (Fin.cons (nodes r) y) = gs r y := by
  classical
  unfold lagrangeSlices
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_eq_single r]
  · rw [Lagrange.eval_basis_self nodes.injective.injOn (mem_univ r), one_mul]
  · intro r' _ hr'
    rw [Lagrange.eval_basis_of_ne hr' (mem_univ r), zero_mul]
  · exact fun h => absurd (mem_univ r) h

open Classical in
/-- Slice interpolation for `δ`-approximate degree-`d` lines using `d + 1` distinct slices. -/
private theorem exists_isIndividualDeg_hammingDist_le_of_slices_approx {n d : ℕ}
    (f : (Fin (n + 1) → F) → F) (δ : ℝ) (nodes : Fin (d + 1) ↪ F)
    {gs : Fin (d + 1) → (Fin n → F) → F} (hgs : ∀ r, IsIndividualDeg d (gs r)) :
    ∃ g, IsIndividualDeg d g ∧ hammingDist f g ≤
      #(wrongPointsApproxDeg f d δ 0) + #(corruptPointsDeg f d δ 0) +
        Fintype.card F * ∑ r : Fin (d + 1),
          (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
            #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) := by
  let g := lagrangeSlices nodes gs
  have hg : IsIndividualDeg d g := isIndividualDeg_lagrangeSlices nodes hgs
  refine ⟨g, hg, ?_⟩
  let bad (r : Fin (d + 1)) : Finset (Fin (n + 1) → F) :=
    {x | f (Fin.cons (nodes r) (Fin.tail x)) ≠ gs r (Fin.tail x) ∨
      Fin.cons (nodes r) (Fin.tail x) ∈ corruptPointsDeg f d δ 0}
  have hsub : ({x | f x ≠ g x} : Finset (Fin (n + 1) → F)) ⊆
      (wrongPointsApproxDeg f d δ 0 ∪ corruptPointsDeg f d δ 0) ∪ univ.biUnion bad := by
    intro x hx
    simp only [bad, mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hx ⊢
    by_contra! hc
    obtain ⟨⟨hnotW, hnotC⟩, hgood⟩ := hc
    have hcons (t : F) : update x 0 t = Fin.cons t (Fin.tail x) := by
      rw [← Fin.update_cons_zero (x 0) (Fin.tail x) t, Fin.cons_self_tail]
    have hxval : lineApproxDeg f d δ 0 x (x 0) = f x := by
      simp only [corruptPointsDeg, mem_filter, mem_univ, true_and, not_and, not_not] at hnotC
      exact (hnotC hnotW).symm
    have hline : lineApproxDeg f d δ 0 x = lineRestrict g x 0 := by
      apply isPolyDeg_eq_of_card_eq_gt (isPolyDeg_lineApproxDeg hnotW) (hg x 0)
      have hsub_nodes : univ.image nodes ⊆
          univ.filter fun t => lineApproxDeg f d δ 0 x t = lineRestrict g x 0 t := by
        intro t ht
        obtain ⟨r, -, rfl⟩ := mem_image.mp ht
        obtain ⟨hr_eq, hr_notC⟩ := hgood r
        simp only [mem_filter, mem_univ, true_and, lineRestrict, hcons, g,
          lagrangeSlices_cons_node]
        have htr : lineApproxDeg f d δ 0 x (nodes r) = f (Fin.cons (nodes r) (Fin.tail x)) := by
          simp only [← hcons, corruptPointsDeg, mem_filter, mem_univ, true_and,
            mem_wrongPointsApproxDeg_update, lineApproxDeg_update, update_self, not_and,
            not_not] at hr_notC
          simpa only [hcons] using (hr_notC hnotW).symm
        exact htr.trans hr_eq
      have hcard_nodes := card_le_card hsub_nodes
      rw [card_image_of_injective _ nodes.injective, card_univ, Fintype.card_fin] at hcard_nodes
      omega
    exact hx (hxval.symm.trans (by simpa [lineRestrict] using congrFun hline (x 0)))
  have hbi : #(univ.biUnion bad) ≤ Fintype.card F * ∑ r : Fin (d + 1),
      (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
        #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) := by
    refine card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hsplit : bad r = ({x | f (Fin.cons (nodes r) (Fin.tail x)) ≠ gs r (Fin.tail x)} :
          Finset (Fin (n + 1) → F)) ∪
        ({x | Fin.cons (nodes r) (Fin.tail x) ∈ corruptPointsDeg f d δ 0} :
          Finset (Fin (n + 1) → F)) :=
      Finset.ext fun _ => by simp [bad]
    rw [hsplit]
    refine (card_union_le _ _).trans_eq ?_
    rw [Fin.card_filter_zero_tail (fun _ y => f (Fin.cons (nodes r) y) ≠ gs r y),
      Fin.card_filter_zero_tail (fun _ y => Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0),
      sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, hammingDist, mul_add]
  calc hammingDist f g
      ≤ #(wrongPointsApproxDeg f d δ 0 ∪ corruptPointsDeg f d δ 0) + #(univ.biUnion bad) :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ #(wrongPointsApproxDeg f d δ 0) + #(corruptPointsDeg f d δ 0) + #(univ.biUnion bad) :=
        Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_left hbi _

open Classical in
/-- Dimension induction for `δ`-approximate individual-degree-`d` testing. -/
private theorem exists_isIndividualDeg_hammingDist_le_mul_approx {m d : ℕ} (hm : 0 < m)
    {δ ε₀ γ : ℝ} (hδ0 : 0 ≤ δ)
    (hgap : (d : ℝ) + 20 * ((d : ℝ) + 1) * δ * Fintype.card F ≤ Fintype.card F / (2 * m))
    (hε₀ : 0 ≤ ε₀) (hγ : ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ ≤ 1 / 2) :
    ∀ k : ℕ, (2 * (k : ℝ) + 1) * (ε₀ + k * δ) + 2 * (k : ℝ) ^ 2 * (d : ℝ) / Fintype.card F ≤ γ →
      ∀ h : (Fin k → F) → F, (∑ i, (#(wrongPointsApproxDeg h d δ i) : ℝ)) <
        (1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * (Fintype.card F : ℝ) ^ k →
        ∃ g, IsIndividualDeg d g ∧ (hammingDist h g : ℝ) ≤ γ * (Fintype.card F : ℝ) ^ k := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hr_nonneg : 0 ≤ 1 - 1 / (2 * (m : ℝ)) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 (by cast_linarith only [hm]))
  intro k
  induction k with
  | zero =>
    exact fun hk h _ => ⟨h, fun _ i => i.elim0,
      by simpa [hammingDist_self] using hε₀.trans (by simpa using hk)⟩
  | succ k ih =>
    intro hk f hf
    have hk' : (2 * (k : ℝ) + 1) * (ε₀ + k * δ) + 2 * (k : ℝ) ^ 2 * (d : ℝ) / q ≤ γ :=
      le_trans (by gcongr <;> cast_linarith only []) hk
    set θ : ℝ := (1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * q ^ k
    have hT : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) < ((1 - 1 / (2 * (m : ℝ))) * q) * θ :=
      hf.trans_eq (by dsimp only [θ]; ring)
    have hθpos : 0 < θ := pos_of_mul_pos_right
      ((Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans_lt hT) (mul_nonneg hr_nonneg hq.le)
    let wSlice (t : F) : ℝ := ∑ j, (#(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) : ℝ)
    let cSlice (t : F) : ℝ := (#{y : Fin k → F | Fin.cons t y ∈ corruptPointsDeg f d δ 0} : ℝ)
    have hmarkov {v : F → ℝ} {c : ℝ} (hv : ∀ t, 0 ≤ v t) :
        (#({t | c ≤ v t} : Finset F) : ℝ) * c ≤ ∑ t, v t := by
      refine le_trans ?_
        (sum_le_sum_of_subset_of_nonneg (subset_univ ({t | c ≤ v t} : Finset F)) fun t _ _ => hv t)
      simpa only [nsmul_eq_mul] using
        card_nsmul_le_sum {t | c ≤ v t} v c fun _ ht => (mem_filter.1 ht).2
    let badW : Finset F := {t | θ ≤ wSlice t}
    let badC : Finset F := {t | (1 / (20 * ((d : ℝ) + 1))) * q ^ k ≤ cSlice t}
    have hbadW_lt : (#badW : ℝ) < (1 - 1 / (2 * (m : ℝ))) * q := by
      refine lt_of_mul_lt_mul_right ?_ hθpos.le
      calc (#badW : ℝ) * θ ≤ ∑ t, wSlice t := hmarkov fun _ => sum_nonneg fun _ _ => by positivity
        _ ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) := by
            dsimp only [wSlice]
            exact_mod_cast sum_sum_card_wrongPointsApproxDeg_le f d δ
        _ < _ := hT
    have hbadC_le : (#badC : ℝ) ≤ 20 * ((d : ℝ) + 1) * δ * q := by
      have hbadC : (#badC : ℝ) * ((1 / (20 * ((d : ℝ) + 1))) * q ^ k) ≤ δ * q ^ (k + 1) := by
        calc (#badC : ℝ) * ((1 / (20 * ((d : ℝ) + 1))) * q ^ k) ≤ ∑ t, cSlice t :=
              hmarkov fun _ => Nat.cast_nonneg _
          _ = (#(corruptPointsDeg f d δ 0) : ℝ) := by
              dsimp only [cSlice]
              norm_cast
              simpa [Fin.cons_self_tail] using (Fin.card_filter_zero_tail
                (fun t y => Fin.cons t y ∈ corruptPointsDeg f d δ 0)).symm
          _ ≤ δ * q ^ (k + 1) := card_corruptPointsDeg_le f d hδ0 0
      refine le_of_mul_le_mul_right (hbadC.trans_eq ?_) (by positivity)
      field_simp
      ring
    let good : Finset F := (badW ∪ badC)ᶜ
    have hgood_ge : d + 1 ≤ #good := by
      have hlt : #badW + #badC + d < Fintype.card F := by
        have hsub : (1 - 1 / (2 * (m : ℝ))) * q = q - q / (2 * m) := by ring
        suffices ((#badW + #badC + d : ℕ) : ℝ) < q from Nat.cast_lt.mp this
        cast_linarith only [hbadW_lt, hbadC_le, hgap, hsub]
      have := card_add_card_compl good
      have : #goodᶜ ≤ #badW + #badC := by simpa [good, compl_compl] using card_union_le badW badC
      omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hgood_ge
    let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
    let nodes : Fin (d + 1) ↪ F :=
      ⟨fun r => (e r).val, fun _ _ hab => e.injective (Subtype.ext hab)⟩
    have hnode_good (r : Fin (d + 1)) :
        wSlice (nodes r) < θ ∧ cSlice (nodes r) < (1 / (20 * ((d : ℝ) + 1))) * q ^ k := by
      simpa only [good, badW, badC, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or,
        not_le] using (hSsub (e r).property : nodes r ∈ good)
    choose gs hgs_ind hgs_dist using fun r => ih hk' _ (hnode_good r).1
    obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_le_of_slices_approx f δ nodes hgs_ind
    refine ⟨g, hg, ?_⟩
    have hTle : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) ≤ ε₀ * q ^ (k + 1) :=
      hf.le.trans (by
        have hpow : (1 - 1 / (2 * (m : ℝ))) ^ (k + 1) ≤ 1 :=
          pow_le_one₀ hr_nonneg (sub_le_self _ (by positivity))
        nlinarith [mul_nonneg hε₀ (pow_nonneg hq.le (k + 1))])
    have hsum_slices : (∑ r : Fin (d + 1),
          ((hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) + cSlice (nodes r))) ≤
        (((d : ℝ) + 1) * γ + 1 / 20) * q ^ k := by
      calc _ ≤ ∑ _r : Fin (d + 1), (γ * q ^ k + (1 / (20 * ((d : ℝ) + 1))) * q ^ k) :=
            sum_le_sum fun r _ => add_le_add (hgs_dist r) (hnode_good r).2.le
        _ = ((d : ℝ) + 1) * (γ * q ^ k + (1 / (20 * ((d : ℝ) + 1))) * q ^ k) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ = (((d : ℝ) + 1) * γ + 1 / 20) * q ^ k := by field_simp
    have hhalf : (hammingDist f g : ℝ) ≤ (ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ) * q ^ (k + 1) := by
      calc (hammingDist f g : ℝ) ≤ (#(wrongPointsApproxDeg f d δ 0) : ℝ) +
              (#(corruptPointsDeg f d δ 0) : ℝ) + q * ∑ r : Fin (d + 1),
                ((hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) +
                  cSlice (nodes r)) := by
            dsimp only [q, cSlice]
            exact_mod_cast hfg
        _ ≤ ε₀ * q ^ (k + 1) + δ * q ^ (k + 1) + q * ((((d : ℝ) + 1) * γ + 1 / 20) * q ^ k) := by
            gcongr
            · exact (single_le_sum (f := fun i => (#(wrongPointsApproxDeg f d δ i) : ℝ))
                (fun _ _ => by positivity) (mem_univ (0 : Fin (k + 1)))).trans hTle
            · exact card_corruptPointsDeg_le f d hδ0 0
        _ = (ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ) * q ^ (k + 1) := by
            rw [pow_succ]
            ring
    have hself := hg.hammingDist_le_of_le_mul_approx hδ0 (by linarith only [hε₀, hδ0, hγ]) hhalf
    rw [Nat.add_sub_cancel] at hself
    calc (hammingDist f g : ℝ) ≤ _ := hself
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (ε₀ * q ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * δ * q ^ (k + 1)) +
            2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) * q ^ k := by gcongr
      _ = ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (ε₀ + ((k + 1 : ℕ) : ℝ) * δ) +
            2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) / q) * q ^ (k + 1) := by
          field_simp
          ring
      _ ≤ γ * q ^ (k + 1) := by gcongr

/-- **Polynomial soundness of the individual-degree-`d` axis test (`δ`-approximate lines)**:
if in every direction fewer than an `ε` fraction of axis lines fail `IsApproxPolyDeg d δ`,
`|F| ≥ 20 * n ^ 2 * d * (d + 1)`, `δ ≤ 1 / (200 * n ^ 2 * (d + 1))`, and
`ε ≤ 1 / (400 * n ^ 3 * (d + 1))`, then some `IsIndividualDeg d` function agrees with `f`
outside fewer than a `3 * n ^ 2 * (ε + δ + d / |F|)` fraction of `F ^ n`. At `d = 1` the
hypotheses reduce to `|F| ≥ 40 * n ^ 2`, `δ ≤ 1 / (400 * n ^ 2)`, and `ε ≤ 1 / (800 * n ^ 3)`. -/
theorem exists_isIndividualDeg_hammingDist_lt_of_approx {n d : ℕ} (f : (Fin n → F) → F)
    {ε δ : ℝ} (hn : 0 < n)
    (hq : 20 * n ^ 2 * d * (d + 1) ≤ Fintype.card F)
    (hδ : δ ≤ 1 / (200 * (n : ℝ) ^ 2 * ((d : ℝ) + 1)))
    (hε : ε ≤ 1 / (400 * (n : ℝ) ^ 3 * ((d : ℝ) + 1)))
    (hW : ∀ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) < ε * Fintype.card F ^ n) :
    ∃ g, IsIndividualDeg d g ∧
      (hammingDist f g : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqr : 20 * (n : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) + 1) ≤ q := by
    dsimp only [q]
    exact_mod_cast hq
  have hεpos : 0 < ε := pos_of_mul_pos_left
    ((Nat.cast_nonneg _).trans_lt (hW ⟨0, hn⟩)) (pow_nonneg hq0.le n)
  have hsum : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) < n * ε * q ^ n := by
    calc _ < ∑ _i : Fin n, ε * q ^ n :=
          sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ => hW i
      _ = n * ε * q ^ n := by simp [mul_assoc]
  -- Run the induction with `ε₀ = 3 n ε` and `γ = 2 / (5 * (d + 1))`.
  let γ : ℝ := 2 / (5 * ((d : ℝ) + 1))
  have hε_raw : 400 * (n : ℝ) ^ 3 * ((d : ℝ) + 1) * ε ≤ 1 := by
    rwa [le_div_iff₀' (by positivity)] at hε
  have hδ_raw : 200 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) * δ ≤ 1 := by
    rwa [le_div_iff₀' (by positivity)] at hδ
  have hn2 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ hnr two_ne_zero
  have hεn : (n : ℝ) ^ 2 * ((d : ℝ) + 1) * ε ≤ 1 / 400 := by
    nlinarith [pow_le_pow_right₀ hnr (by decide : 2 ≤ 3)]
  have hδn : (n : ℝ) ^ 2 * ((d : ℝ) + 1) * δ ≤ 1 / 200 := by linarith
  have hnd : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((d : ℝ) + 1) := by nlinarith
  have hδ0 : 0 ≤ δ := by
    by_contra! hδneg
    have huniv : wrongPointsApproxDeg f d δ ⟨0, hn⟩ = univ := eq_univ_iff_forall.mpr fun x => by
      simp only [wrongPointsApproxDeg, mem_filter, mem_univ, true_and]
      rintro ⟨_, _, hle⟩
      exact (mul_neg_of_neg_of_pos hδneg hq0).not_ge ((Nat.cast_nonneg _).trans hle)
    have hW0 := hW ⟨0, hn⟩
    rw [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hW0
    have h1lt : (1 : ℝ) < ε := by nlinarith [pow_pos hq0 n]
    nlinarith
  have hgap : (d : ℝ) + 20 * ((d : ℝ) + 1) * δ * q ≤ q / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * (n : ℝ) * (d : ℝ) ≤ q / 10 := by
      have : (n : ℝ) * (d : ℝ) ≤ (n : ℝ) ^ 2 * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hn2 (Nat.cast_nonneg d)
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have h2 : 40 * (n : ℝ) * ((d : ℝ) + 1) * δ ≤ 1 / 5 := by
      nlinarith [mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ ((d : ℝ) + 1) * δ)]
    nlinarith
  have hpow : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
    have h1n : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hnr])
    have heq : (1 : ℝ) / 2 = 1 + n * -(1 / (2 * (n : ℝ))) := by
      field_simp
      ring
    simpa only [← heq, sub_eq_add_neg] using
      one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith only [h1n]) n
  have hγ1 : 3 * (n : ℝ) * ε + δ + 1 / 20 + ((d : ℝ) + 1) * γ ≤ 1 / 2 := by
    have hdγ : ((d : ℝ) + 1) * γ = 2 / 5 := by
      dsimp only [γ]
      field_simp
    have hε1 : (n : ℝ) * ε ≤ 1 / 400 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 * ((d : ℝ) + 1) := by nlinarith
      nlinarith
    have hδ1 : δ ≤ 1 / 200 := by nlinarith
    linarith only [hε1, hδ1, hdγ]
  have hγ2 : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) + 2 * (n : ℝ) ^ 2 * (d : ℝ) / q ≤ γ := by
    have hqn : 2 * (n : ℝ) ^ 2 * (d : ℝ) / q ≤ 1 / (10 * ((d : ℝ) + 1)) :=
      (div_le_div_iff₀ hq0 (by positivity)).2 (by linarith)
    have h1 : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) ≤ (9 / 400 + 3 / 200) / ((d : ℝ) + 1) := by
      have hle : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) ≤ 3 * n * (3 * n * ε + n * δ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hnr]) (by positivity)
      exact (le_div_iff₀ (by positivity)).2 (by nlinarith)
    have h2 : (9 / 400 + 3 / 200) / ((d : ℝ) + 1) + 1 / (10 * ((d : ℝ) + 1)) ≤ γ := by
      rw [← sub_nonneg]
      dsimp only [γ]
      field_simp
      norm_num
    linarith only [h1, hqn, h2]
  have hnε : (n : ℝ) * ε ≤ 1 / 2 * (3 * n * ε) := by cast_nlinarith only [hεpos]
  obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_le_mul_approx (F := F) (d := d)
    hn hδ0 hgap (by positivity) hγ1 n hγ2 f (by
      calc (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) < n * ε * q ^ n := hsum
        _ ≤ 1 / 2 * (3 * n * ε) * q ^ n := by gcongr
        _ ≤ (1 - 1 / (2 * (n : ℝ))) ^ n * (3 * n * ε) * q ^ n := by gcongr)
  refine ⟨g, hg, ?_⟩
  have h2γ : 2 * γ ≤ 1 := by
    rw [← sub_nonneg]
    dsimp only [γ]
    field_simp
    linarith
  have hself' := hg.hammingDist_le_of_le_mul_approx hδ0 h2γ hfg
  have hqn1 : q ^ (n - 1) * q = q ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  calc (hammingDist f g : ℝ) ≤ _ := hself'
    _ < (2 * n + 1) * (n * ε * q ^ n + n * δ * q ^ n) + 2 * (n : ℝ) ^ 2 * (d : ℝ) * q ^ (n - 1) :=
        by gcongr
    _ ≤ 3 * n ^ 2 * (ε + δ) * q ^ n + 2 * (n : ℝ) ^ 2 * (d : ℝ) * q ^ (n - 1) := by
        have : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) * (ε + δ) * q ^ n) :=
          mul_nonneg (sub_nonneg.mpr hnr) (by positivity)
        linarith
    _ ≤ 3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / q) * q ^ n := by
        rw [← hqn1]
        have hcancel : (d : ℝ) / q * (q ^ (n - 1) * q) = (d : ℝ) * q ^ (n - 1) := by field_simp
        nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (by positivity : 0 ≤ (d : ℝ) * q ^ (n - 1))]

/-- **Line-oracle soundness for individual-degree-`d` testing**:
if a degree-`≤ d` axis-line oracle `L` agrees with a point oracle `f` with expected rejection
probability `< ε * δ / n`, then `f` is within relative distance `3 n ^ 2 (ε + δ + d / |F|)` of a
polynomial in `MvPolynomial.restrictDegree (Fin n) F d`. -/
theorem exists_restrictDegree_hammingDist_lt_of_lineOracle {n d : ℕ}
    (f : (Fin n → F) → F) (L : Fin n → (Fin n → F) → (F → F))
    (hL : ∀ i x, IsPolyDeg d (L i x))
    {ε δ : ℝ} (hn : 0 < n)
    (hq : 20 * n ^ 2 * d * (d + 1) ≤ Fintype.card F)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (200 * (n : ℝ) ^ 2 * ((d : ℝ) + 1)))
    (hε : ε ≤ 1 / (400 * (n : ℝ) ^ 3 * ((d : ℝ) + 1)))
    (hrej : (𝔼 i : Fin n, 𝔼 x : Fin n → F,
      if L i (update x i 0) (x i) = f x then (0 : ℝ) else 1) < ε * δ / n) :
    ∃ P ∈ MvPolynomial.restrictDegree (Fin n) F d,
      (hammingDist f (fun x => MvPolynomial.eval x P) : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
  classical
  have hsum_rej : (∑ i : Fin n, (#({x | L i (update x i 0) (x i) ≠ f x} :
      Finset (Fin n → F)) : ℝ)) < ε * δ * (Fintype.card F : ℝ) ^ n := by
    have hexp (i : Fin n) :
        (𝔼 x : Fin n → F, if L i (update x i 0) (x i) = f x then (0 : ℝ) else (1 : ℝ)) =
          (#({x : Fin n → F | L i (update x i 0) (x i) ≠ f x} : Finset (Fin n → F)) : ℝ) /
            (Fintype.card F : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Finset.natCast_card_filter]
      exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => by simp [ite_not])
    simp_rw [hexp] at hrej
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div, div_div,
      div_lt_iff₀ (by positivity)] at hrej
    rwa [mul_comm (_ ^ n) (n : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hrej
  obtain ⟨g, hg, hfg⟩ :=
    exists_isIndividualDeg_hammingDist_lt_of_approx f hn hq hδ hε fun i => by
    let D : Finset (Fin n → F) := {x | L i (update x i 0) (x i) ≠ f x}
    have hDi : (#D : ℝ) < ε * δ * (Fintype.card F : ℝ) ^ n :=
      (Finset.single_le_sum (f := fun j => (#({x | L j (update x j 0) (x j) ≠ f x} :
        Finset (Fin n → F)) : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i)).trans_lt hsum_rej
    have hδW : δ * (#(wrongPointsApproxDeg f d δ i) : ℝ) ≤ (#D : ℝ) := by
      rw [card_eq_sum_axisFibers (wrongPointsApproxDeg f d δ i) i, card_eq_sum_axisFibers D i,
        Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hui : u i = 0 := (mem_filter.mp hu).2
      by_cases huW : u ∈ wrongPointsApproxDeg f d δ i
      · have hWfib : #{t : F | update u i t ∈ wrongPointsApproxDeg f d δ i} = Fintype.card F := by
          simp [mem_wrongPointsApproxDeg_update, huW]
        have hDfib : ({t : F | update u i t ∈ D} : Finset F) =
            univ.filter fun t => lineRestrict f u i t ≠ L i u t :=
          Finset.ext fun t => by
            simp [D, lineRestrict, update_idem, ← hui, update_eq_self, ne_comm]
        rw [hWfib, hDfib]
        by_contra! hlt
        exact (by simpa [wrongPointsApproxDeg] using huW :
            ¬IsApproxPolyDeg d δ (lineRestrict f u i))
          ⟨L i u, hL i u, hlt.le⟩
      · have hWfib : #{t : F | update u i t ∈ wrongPointsApproxDeg f d δ i} = 0 := by
          simp [mem_wrongPointsApproxDeg_update, huW]
        simp [hWfib]
    exact lt_of_mul_lt_mul_left
      (by linarith only [hδW, hDi, mul_left_comm δ ε ((Fintype.card F : ℝ) ^ n)]) hδ0
  obtain ⟨P, hP, hPeval⟩ := exists_mem_restrictDegree_of_isIndividualDeg hg
  exact ⟨P, hP, (funext hPeval : (fun x => MvPolynomial.eval x P) = g) ▸ hfg⟩

end Cslib.Code
