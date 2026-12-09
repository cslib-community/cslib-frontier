/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
public import CslibFrontier.Foundations.Data.Code.Multilinearity
public import CslibFrontier.Foundations.Data.Code.SelfCorrection
public import CslibFrontier.Foundations.Data.Hamming.Expansion
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Basic
import CslibFrontier.Foundations.Data.Fin.Counting
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Individual-degree-`d` axis-parallel low-degree testing and self-correction

This module generalizes Babai–Fortnow–Lund's axis-parallel multilinearity test soundness
(`CslibFrontier.Foundations.Data.Code.MultilinearitySoundness`, degree `1`) to arbitrary
individual degree `d ≥ 1` (`Cslib.Code.IsIndividualDeg d`), and combines it with line
self-correction (`Cslib.Code.lagrangeDecode`, `Cslib.Code.card_lagrangeDecode_ne_le`) and
Schwartz–Zippel polynomial identity testing (`Cslib.Code.card_eval_eq_zero_le_of_restrictDegree`):

1. **Univariate and multivariate degree-`d` characterization (`IsPolyDeg`, `IsIndividualDeg`):**
   a function `g : (Fin n → F) → F` has `IsIndividualDeg d g` iff every axis-parallel restriction
   agrees with a univariate polynomial of degree at most `d`, iff `g` is the evaluation of some
   `P ∈ MvPolynomial.restrictDegree (Fin n) F d` when `d < Fintype.card F`
   (`isIndividualDeg_eval_of_mem_restrictDegree`, `exists_mem_restrictDegree_of_isIndividualDeg`).
2. **Self-improvement lemma (`IsIndividualDeg.hammingDist_le_of_two_mul_le_approx`):**
   generalizing BFL Lemma 5.10 from `1` to `d` intersection points per distinct axis-parallel
   degree-`d` line: if `IsIndividualDeg d g` and `2 * hammingDist f g ≤ |F|^n`, then
   `hammingDist f g ≤ (2 n + 1) (∑ᵢ |Wᵢ| + n δ |F|^n) + 2 n^2 d |F|^{n - 1}`.
3. **Dimension induction via `(d + 1)`-slice Lagrange interpolation
   (`exists_restrictDegree_hammingDist_lt_of_lineOracle`):**
   when `|F| ≥ 40 * n^2 * (d + 1)^2`, `0 ≤ δ ≤ 1 / (400 * n^2 * (d + 1)^2)`,
   `ε ≤ 1 / (800 * n^3 * (d + 1)^2)`, and a degree-`d` line oracle agrees with `f` with
   rejection probability `< ε * δ / n`, `f` is within relative Hamming distance
   `3 * n^2 * (ε + δ + d / |F|)` of a polynomial `P ∈ MvPolynomial.restrictDegree (Fin n) F d`.
4. **Unique polynomial self-correction and Schwartz–Zippel
   (`card_eval_eq_zero_le_of_restrictDegree`):**
   any `f` within relative distance `< 1 / (4 * (n * d + 1))` of a degree-`≤ n * d` Reed–Muller
   codeword `p` uniquely determines `p` and recovers `p x` at every `x : Fin n → F` via random-line
   Lagrange interpolation with error `< 1 / 4`.

## Main definitions

* `Cslib.Code.IsPolyDeg`: univariate function agreeing with a polynomial of degree at most `d`.
* `Cslib.Code.IsIndividualDeg`: multivariate function whose every axis-parallel restriction has
  `IsPolyDeg d`.
* `Cslib.Code.IsApproxPolyDeg`, `Cslib.Code.wrongPointsApproxDeg`: `δ`-approximate degree-`d`
  axis lines.

## Main results

* `Cslib.Code.exists_mem_restrictDegree_of_isIndividualDeg`: equivalence with
  `MvPolynomial.restrictDegree (Fin n) F d`.
* `Cslib.Code.exists_restrictDegree_hammingDist_lt_of_lineOracle`: polynomial soundness of the
  individual-degree-`d` axis-line test.
* `Cslib.Code.card_eval_eq_zero_le_of_restrictDegree`: Schwartz–Zippel bound for
  `MvPolynomial.restrictDegree (Fin n) F d` (`≤ n * d * |F|^{n - 1}` zeros).

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*, Section 5][BabaiFortnowLund1991]
* H. Ren and R. Williams, *Near-Maximum Circuit Lower Bounds for Exponential Time with
  Merlin-Arthur Queries* (after ECCC TR26-118, non-peer-reviewed preprint; exact locator not
  verified offline)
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

/-- A multivariate function `f : (Fin n → F) → F` has individual degree at most `d` when its
restriction to every axis-parallel line has `IsPolyDeg d`. -/
@[expose] def IsIndividualDeg {n : ℕ} (d : ℕ) (f : (Fin n → F) → F) : Prop :=
  ∀ x i, IsPolyDeg d (lineRestrict f x i)

/-- Two distinct degree-`≤ d` univariate functions agree on at most `d` points. -/
theorem card_eq_le_of_isPolyDeg_ne {d : ℕ} {g₁ g₂ : F → F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂) (hne : g₁ ≠ g₂) :
    #{t : F | g₁ t = g₂ t} ≤ d := by
  obtain ⟨P₁, hP₁, he₁⟩ := h₁
  obtain ⟨P₂, hP₂, he₂⟩ := h₂
  have hsub_ne : P₁ - P₂ ≠ 0 := by
    intro h0
    apply hne
    funext t
    have : (P₁ - P₂).eval t = 0 := by simp [h0]
    rw [Polynomial.eval_sub, he₁ t, he₂ t, sub_eq_zero] at this
    exact this
  have hdeg : (P₁ - P₂).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le P₁ P₂).trans (max_le hP₁ hP₂)
  have hsub : ({t : F | g₁ t = g₂ t} : Finset F) ⊆ (P₁ - P₂).roots.toFinset := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, he₁ t, he₂ t, ht, sub_self]
  calc #{t : F | g₁ t = g₂ t}
      ≤ (P₁ - P₂).roots.toFinset.card := card_le_card hsub
    _ ≤ (P₁ - P₂).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P₁ - P₂).natDegree := Polynomial.card_roots' _
    _ ≤ d := hdeg

/-- Two degree-`≤ d` univariate functions agreeing on `d + 1` distinct points are equal. -/
theorem isPolyDeg_eq_of_card_eq_gt {d : ℕ} {g₁ g₂ : F → F}
    (h₁ : IsPolyDeg d g₁) (h₂ : IsPolyDeg d g₂)
    (hcard : d < #{t : F | g₁ t = g₂ t}) : g₁ = g₂ := by
  by_contra hne
  exact not_le_of_gt hcard (card_eq_le_of_isPolyDeg_ne h₁ h₂ hne)

omit [Fintype F] [DecidableEq F] in
/-- Every polynomial in `MvPolynomial.restrictDegree (Fin n) F d` evaluates to an
`IsIndividualDeg d` function. -/
theorem isIndividualDeg_eval_of_mem_restrictDegree {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P ∈ MvPolynomial.restrictDegree (Fin n) F d) :
    IsIndividualDeg d (fun x => MvPolynomial.eval x P) := by
  classical
  intro x i
  let Q : F[X] := MvPolynomial.eval₂ Polynomial.C
    (fun j : Fin n => if j = i then Polynomial.X else Polynomial.C (x j)) P
  have hQeval : ∀ t : F, Q.eval t = MvPolynomial.eval (update x i t) P := by
    intro t
    dsimp only [Q]
    change Polynomial.evalRingHom t _ = _
    rw [MvPolynomial.hom_eval₂]
    simp only [MvPolynomial.eval]
    congr 1
    · ext c; simp
    · funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have hQdeg : Q.natDegree ≤ d := by
    dsimp only [Q]
    rw [MvPolynomial.eval₂_eq']
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    have hm_le : m i ≤ d := (MvPolynomial.mem_restrictDegree (Fin n) P d).mp hP m hm i
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j : Fin n, ((if j = i then Polynomial.X else Polynomial.C (x j)) ^ m j).natDegree
        ≤ ∑ j : Fin n, if j = i then m i else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · subst hj
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
          · rw [← Polynomial.C_pow, Polynomial.natDegree_C]
      _ = m i := by simp
      _ ≤ d := hm_le
  exact ⟨Q, hQdeg, hQeval⟩

omit [DecidableEq F] in
/-- Any `IsIndividualDeg d` function over a field of size `> d` is the evaluation of a polynomial
in `MvPolynomial.restrictDegree (Fin n) F d`. -/
theorem exists_mem_restrictDegree_of_isIndividualDeg {n d : ℕ}
    (hd : d < Fintype.card F) {f : (Fin n → F) → F} (hf : IsIndividualDeg d f) :
    ∃ P ∈ MvPolynomial.restrictDegree (Fin n) F d, ∀ x, MvPolynomial.eval x P = f x := by
  classical
  have hle : d + 1 ≤ Fintype.card F := hd
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) hle
  let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
  let h : Fin (d + 1) ↪ F := ⟨fun k => (e k).val, fun a b hab => e.injective (Subtype.ext hab)⟩
  let fH : (Fin n → Fin (d + 1)) → F := fun u => f (fun i => h (u i))
  obtain ⟨P, hPdeg, hPeval, hPgrid⟩ := exists_degreeOf_le_eval_eq_lowDegreeExtension h fH
  have hPmem : P ∈ MvPolynomial.restrictDegree (Fin n) F d := by
    rw [MvPolynomial.mem_restrictDegree]
    intro m hm i
    have h1 : m i ≤ P.degreeOf i := MvPolynomial.le_degreeOf_of_mem_support i hm
    have h2 : P.degreeOf i ≤ d := by
      simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hPdeg i
    exact h1.trans h2
  have hPind : IsIndividualDeg d (fun x => MvPolynomial.eval x P) :=
    isIndividualDeg_eval_of_mem_restrictDegree hPmem
  have hagree : ∀ (k : ℕ) (x : Fin n → F),
      (∀ i : Fin n, k ≤ i.val → ∃ u : Fin (d + 1), x i = h u) →
      MvPolynomial.eval x P = f x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      choose u hu using fun i => hx i (Nat.zero_le _)
      have hx_eq : x = fun i => h (u i) := funext hu
      rw [hx_eq, hPgrid u]
    | succ k ih =>
      intro x hx
      by_cases hk : k < n
      · let i₀ : Fin n := ⟨k, hk⟩
        have hline_eq : lineRestrict (fun z => MvPolynomial.eval z P) x i₀ =
            lineRestrict f x i₀ := by
          apply isPolyDeg_eq_of_card_eq_gt (hPind x i₀) (hf x i₀)
          have hsub : S ⊆ univ.filter fun t =>
              lineRestrict (fun z => MvPolynomial.eval z P) x i₀ t = lineRestrict f x i₀ t := by
            intro t ht
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            change MvPolynomial.eval (update x i₀ t) P = f (update x i₀ t)
            apply ih (update x i₀ t)
            intro j hj
            by_cases hji : j = i₀
            · subst hji
              refine ⟨e.symm ⟨t, ht⟩, ?_⟩
              simp only [update_self, h]
              exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩).symm
            · have hlt : k + 1 ≤ j.val := by
                have : j.val ≠ k := fun hjk => hji (Fin.ext hjk)
                omega
              simpa only [Function.update_of_ne hji] using hx j hlt
          have hle_c := card_le_card hsub
          omega
        simpa [lineRestrict] using congrFun hline_eq (x i₀)
      · exact ih x fun i hi => hx i (by omega)
  exact ⟨P, hPmem, fun x => hagree n x fun i hi => absurd i.isLt (not_lt_of_ge hi)⟩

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
    have hmi : ∀ i : Fin n, m i ≤ d := (MvPolynomial.mem_restrictDegree (Fin n) P d).mp hP m hm
    calc m.sum (fun _ e => e) = ∑ i : Fin n, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
      _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hmi i
      _ = n * d := by simp
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hP0 htot
  cases n with
  | zero =>
    have hne : MvPolynomial.eval default P ≠ 0 := by simpa using hsz
    have hempty : ({x : Fin 0 → F | MvPolynomial.eval x P = 0} : Finset (Fin 0 → F)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      simpa only [Subsingleton.elim x default] using hne
    rw [hempty]
    simp
  | succ m =>
    have hpow : Fintype.card F ^ (m + 1) = Fintype.card F ^ m * Fintype.card F := pow_succ _ _
    rw [hpow, ← mul_assoc] at hsz
    exact Nat.le_of_mul_le_mul_right hsz (Fintype.card_pos (α := F))

/-! ### `δ`-approximate degree-`d` axis-line testing (generalized BFL Theorem 5.13) -/

/-- A univariate function is `δ`-approximately of degree at most `d` when some degree-`≤ d`
function agrees with it outside at most `δ * |F|` points. -/
@[expose] def IsApproxPolyDeg (d : ℕ) (δ : ℝ) (g : F → F) : Prop :=
  ∃ ℓ : F → F, IsPolyDeg d ℓ ∧ (#(univ.filter fun t => g t ≠ ℓ t) : ℝ) ≤ δ * Fintype.card F

open Classical in
/-- Points whose axis-parallel line in direction `i` is not `δ`-approximately of degree `≤ d`. -/
@[expose] noncomputable def wrongPointsApproxDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | ¬IsApproxPolyDeg d δ (lineRestrict f x i)}

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem lineRestrict_update' {n : ℕ} (f : (Fin n → F) → F) (x : Fin n → F) (i : Fin n)
    (t : F) : lineRestrict f (update x i t) i = lineRestrict f x i :=
  funext fun _ => by simp [lineRestrict]

open Classical in
private theorem mem_wrongPointsApproxDeg_update {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (x : Fin n → F) (i : Fin n) (t : F) :
    update x i t ∈ wrongPointsApproxDeg f d δ i ↔ x ∈ wrongPointsApproxDeg f d δ i := by
  simp [wrongPointsApproxDeg, lineRestrict_update']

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
    simpa [wrongPointsApproxDeg, lineRestrict_update'] using hx
  simpa [lineApproxDeg, hx'] using hx'.choose_spec.1

open Classical in
private theorem card_lineApproxDeg_disagree_le {n : ℕ} {f : (Fin n → F) → F} {d : ℕ} {δ : ℝ}
    {i : Fin n} {x : Fin n → F} (hx : x ∉ wrongPointsApproxDeg f d δ i) :
    (#(univ.filter fun t => lineRestrict f x i t ≠ lineApproxDeg f d δ i x t) : ℝ) ≤
      δ * Fintype.card F := by
  have hx' : IsApproxPolyDeg d δ (lineRestrict f (update x i 0) i) := by
    simpa [wrongPointsApproxDeg, lineRestrict_update'] using hx
  simpa [lineApproxDeg, hx', ← lineRestrict_update' f x i 0] using hx'.choose_spec.2

open Classical in
private noncomputable def corruptPointsDeg {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) (δ : ℝ)
    (i : Fin n) : Finset (Fin n → F) :=
  {x | x ∉ wrongPointsApproxDeg f d δ i ∧ f x ≠ lineApproxDeg f d δ i x (x i)}

open Classical in
private theorem card_corruptPointsDeg_le {n : ℕ} (f : (Fin n → F) → F) (d : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (i : Fin n) :
    (#(corruptPointsDeg f d δ i) : ℝ) ≤ δ * (Fintype.card F : ℝ) ^ n := by
  have hn : 0 < n := Fin.pos i
  let bases : Finset (Fin n → F) := {u | u i = 0}
  have hfib : #bases = Fintype.card F ^ (n - 1) := by
    simpa [bases, Fintype.piFinset_univ] using
      Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset F) i (mem_univ 0)
  let target : Finset ((_ : Fin n → F) × F) :=
    bases.sigma fun u =>
      if u ∈ wrongPointsApproxDeg f d δ i then ∅
      else univ.filter fun t => lineRestrict f u i t ≠ lineApproxDeg f d δ i u t
  have hinj : #(corruptPointsDeg f d δ i) ≤ #target := by
    refine card_le_card_of_injOn (fun x => ⟨update x i 0, x i⟩) ?_ ?_
    · intro x hx
      simp only [corruptPointsDeg, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      have hu : update x i 0 ∉ wrongPointsApproxDeg f d δ i := by
        simpa [mem_wrongPointsApproxDeg_update] using hx.1
      simp only [target, mem_coe, mem_sigma, bases, mem_filter, mem_univ, true_and, update_self,
        hu, ↓reduceIte, true_and]
      simpa [lineRestrict, lineApproxDeg_update] using hx.2
    · intro x _ x' _ hxx'
      have h1 : update x i 0 = update x' i 0 := congrArg Sigma.fst hxx'
      have h2 : x i = x' i := by simpa using congrArg Sigma.snd hxx'
      calc x = update (update x i 0) i (x i) := by simp
        _ = update (update x' i 0) i (x' i) := by rw [h1, h2]
        _ = x' := by simp
  have hcardTarget : (#target : ℝ) ≤ (Fintype.card F : ℝ) ^ (n - 1) * (δ * Fintype.card F) := by
    simp only [target, card_sigma, Nat.cast_sum]
    calc (∑ u ∈ bases, (if u ∈ wrongPointsApproxDeg f d δ i then (∅ : Finset F)
            else univ.filter fun t => lineRestrict f u i t ≠ lineApproxDeg f d δ i u t).card : ℝ)
        ≤ ∑ _u ∈ bases, (δ * Fintype.card F) := by
          refine sum_le_sum fun u _ => ?_
          split_ifs with hu
          · simpa using mul_nonneg hδ (Nat.cast_nonneg _)
          · exact card_lineApproxDeg_disagree_le hu
      _ = #bases * (δ * Fintype.card F) := by rw [sum_const, nsmul_eq_mul]
      _ = (Fintype.card F : ℝ) ^ (n - 1) * (δ * Fintype.card F) := by rw [hfib]; push_cast; rfl
  calc (#(corruptPointsDeg f d δ i) : ℝ) ≤ (#target : ℝ) := by exact_mod_cast hinj
    _ ≤ (Fintype.card F : ℝ) ^ (n - 1) * (δ * Fintype.card F) := hcardTarget
    _ = δ * (Fintype.card F : ℝ) ^ n := by rw [mul_left_comm, ← pow_succ, Nat.sub_add_cancel hn]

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
  let bases : Finset (Fin n → F) := {u | u i = 0}
  have hfib : #bases = Fintype.card F ^ (n - 1) := by
    simpa [bases, Fintype.piFinset_univ] using
      Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset F) i (mem_univ 0)
  let target : Finset ((_ : Fin n → F) × F) :=
    bases.sigma fun u =>
      if u ∉ wrongPointsApproxDeg f d δ i ∧ lineApproxDeg f d δ i u ≠ lineRestrict g u i then
        univ.filter fun t => lineApproxDeg f d δ i u t = lineRestrict g u i t
      else ∅
  have hinj : #(agreePointsApproxDeg f g d δ i) ≤ #target := by
    refine card_le_card_of_injOn (fun x => ⟨update x i 0, x i⟩) ?_ ?_
    · intro x hx
      simp only [agreePointsApproxDeg, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      have hu1 : update x i 0 ∉ wrongPointsApproxDeg f d δ i := by
        simpa [mem_wrongPointsApproxDeg_update] using hx.1
      have hu2 : lineApproxDeg f d δ i (update x i 0) ≠ lineRestrict g (update x i 0) i := by
        simpa [lineApproxDeg_update, lineRestrict_update'] using hx.2.1
      simp only [target, mem_coe, mem_sigma, bases, mem_filter, mem_univ, true_and, update_self,
        hu1, lineApproxDeg_update, lineRestrict_update']
      rw [ite_eq_left ⟨not_false, hx.2.1⟩]
      simp only [mem_filter, mem_univ, true_and]
      simpa [lineRestrict] using hx.2.2
    · intro x _ x' _ hxx'
      have h1 : update x i 0 = update x' i 0 := congrArg Sigma.fst hxx'
      have h2 : x i = x' i := by simpa using congrArg Sigma.snd hxx'
      calc x = update (update x i 0) i (x i) := by simp
        _ = update (update x' i 0) i (x' i) := by rw [h1, h2]
        _ = x' := by simp
  refine hinj.trans ?_
  simp only [target, card_sigma]
  calc ∑ u ∈ bases, (if u ∉ wrongPointsApproxDeg f d δ i ∧
            lineApproxDeg f d δ i u ≠ lineRestrict g u i then
          univ.filter fun t => lineApproxDeg f d δ i u t = lineRestrict g u i t else ∅).card
      ≤ ∑ _u ∈ bases, d := by
        refine sum_le_sum fun u _ => ?_
        split_ifs with hu
        · exact card_eq_le_of_isPolyDeg_ne (isPolyDeg_lineApproxDeg hu.1) (hg u i) hu.2
        · simp
    _ = #bases * d := by simp
    _ = d * Fintype.card F ^ (n - 1) := by rw [hfib, mul_comm]

/-- **Self-improvement lemma for individual degree `d`** (generalizing BFL Lemma 5.10):
if `IsIndividualDeg d g` and `2 * hammingDist f g ≤ |F| ^ n`, then
`hammingDist f g ≤ (2 n + 1) (∑ᵢ |Wᵢ| + n δ |F|^n) + 2 n^2 d |F|^{n - 1}`. -/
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
  have hB : #B = hammingDist f g := rfl
  have hcl : lineClosure S \ S ⊆ (W ∪ C) ∪ I := by
    intro y hy
    simp only [mem_sdiff, mem_lineClosure] at hy
    obtain ⟨⟨i, t, hs⟩, hyS⟩ := hy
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
      ((Nat.mul_le_mul_left 2 (card_le_card sdiff_subset)).trans (hB ▸ h))
  have hW : (#W : ℝ) ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) := by
    exact_mod_cast (card_biUnion_le : #W ≤ ∑ i, #(wrongPointsApproxDeg f d δ i))
  have hC : (#C : ℝ) ≤ n * δ * (Fintype.card F : ℝ) ^ n := by
    calc (#C : ℝ) ≤ ∑ i, (#(corruptPointsDeg f d δ i) : ℝ) := by
          exact_mod_cast (card_biUnion_le : #C ≤ ∑ i, #(corruptPointsDeg f d δ i))
      _ ≤ ∑ _i : Fin n, δ * (Fintype.card F : ℝ) ^ n :=
          sum_le_sum fun i _ => card_corruptPointsDeg_le f d hδ i
      _ = n * δ * (Fintype.card F : ℝ) ^ n := by simp [mul_assoc]
  have hWC : (#(W ∪ C) : ℝ) ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) +
      n * δ * (Fintype.card F : ℝ) ^ n :=
    ((Nat.cast_le.mpr (card_union_le W C)).trans_eq (Nat.cast_add _ _)).trans (add_le_add hW hC)
  have hI : #I ≤ n * (d * Fintype.card F ^ (n - 1)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ i, #(agreePointsApproxDeg f g d δ i)
        ≤ ∑ _i : Fin n, (d * Fintype.card F ^ (n - 1)) :=
          sum_le_sum fun i _ => card_agreePointsApproxDeg_le hg δ i
      _ = n * (d * Fintype.card F ^ (n - 1)) := by simp
  have hBS : #B ≤ #S + #(W ∪ C) :=
    (card_le_card (subset_union_left.trans_eq sdiff_union_self_eq_union.symm)).trans
      (card_union_le S (W ∪ C))
  have hcl' := (card_le_card hcl).trans (card_union_le (W ∪ C) I)
  have hnat : #B ≤ (2 * n + 1) * #(W ∪ C) + 2 * n * #I := by
    calc #B ≤ 2 * n * (#(W ∪ C) + #I) + #(W ∪ C) :=
          hBS.trans (Nat.add_le_add_right (hexp.trans (Nat.mul_le_mul_left _ hcl')) _)
      _ = (2 * n + 1) * #(W ∪ C) + 2 * n * #I := by ring
  have hIr : (#I : ℝ) ≤ (n : ℝ) * ((d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1)) := by
    exact_mod_cast hI
  rw [← hB]
  calc (#B : ℝ) ≤ (2 * (n : ℝ) + 1) * #(W ∪ C) + 2 * (n : ℝ) * #I := by exact_mod_cast hnat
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
    push_cast
    linarith only [h, mul_assoc (2 : ℝ) c ((Fintype.card F : ℝ) ^ k),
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
  · let P : F[X] := ∑ r : Fin (d + 1),
      Polynomial.C (gs r (Fin.tail x)) * Lagrange.basis univ nodes r
    refine ⟨P, ?_, fun t => ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Lagrange.natDegree_basis nodes.injective.injOn (mem_univ r), card_univ, Fintype.card_fin]
      omega
    · dsimp only [P, lagrangeSlices, lineRestrict]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  · intro j
    choose Pr hPr_deg hPr_eval using fun r => hgs r (Fin.tail x) j
    let P : F[X] := ∑ r : Fin (d + 1),
      Polynomial.C ((Lagrange.basis univ nodes r).eval (x 0)) * Pr r
    refine ⟨P, ?_, fun t => ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hPr_deg r)
    · dsimp only [P, lagrangeSlices, lineRestrict]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h0 : update x j.succ t 0 = x 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, h0,
        Fin.tail_update_succ, hPr_eval r t]
      rfl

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
    have hl_deg : IsPolyDeg d (lineApproxDeg f d δ 0 x) := isPolyDeg_lineApproxDeg hnotW
    have hxval : lineApproxDeg f d δ 0 x (x 0) = f x := by
      simp only [corruptPointsDeg, mem_filter, mem_univ, true_and, not_and, not_not] at hnotC
      exact (hnotC hnotW).symm
    have hline : lineApproxDeg f d δ 0 x = lineRestrict g x 0 := by
      apply isPolyDeg_eq_of_card_eq_gt hl_deg (hg x 0)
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
      have hcard_nodes : d + 1 = #(univ.image nodes) := by
        rw [card_image_of_injective _ nodes.injective, card_univ, Fintype.card_fin]
      have hle := card_le_card hsub_nodes
      omega
    exact hx (hxval.symm.trans (by simpa [lineRestrict] using congrFun hline (x 0)))
  have hcard (r : Fin (d + 1)) :
      #(bad r) ≤ Fintype.card F *
        (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
          #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) := by
    have hsplit : bad r = ({x | f (Fin.cons (nodes r) (Fin.tail x)) ≠ gs r (Fin.tail x)} :
          Finset (Fin (n + 1) → F)) ∪
        ({x | Fin.cons (nodes r) (Fin.tail x) ∈ corruptPointsDeg f d δ 0} :
          Finset (Fin (n + 1) → F)) :=
      Finset.ext fun _ => by simp [bad]
    rw [hsplit]
    calc #(_ ∪ _)
        ≤ #{x : Fin (n + 1) → F | f (Fin.cons (nodes r) (Fin.tail x)) ≠ gs r (Fin.tail x)} +
          #{x : Fin (n + 1) → F | Fin.cons (nodes r) (Fin.tail x) ∈ corruptPointsDeg f d δ 0} :=
          card_union_le _ _
      _ = Fintype.card F * hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
            Fintype.card F *
              #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0} := by
          rw [Fin.card_filter_zero_tail (fun _ y => f (Fin.cons (nodes r) y) ≠ gs r y),
            Fin.card_filter_zero_tail (fun _ y => Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0),
            sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul, hammingDist]
      _ = _ := by rw [← mul_add]
  have hbi : #(univ.biUnion bad) ≤ Fintype.card F * ∑ r : Fin (d + 1),
      (hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) +
        #{y : Fin n → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) := by
    refine card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hcard r
  calc hammingDist f g = #({x | f x ≠ g x} : Finset (Fin (n + 1) → F)) := rfl
    _ ≤ #(wrongPointsApproxDeg f d δ 0 ∪ corruptPointsDeg f d δ 0) + #(univ.biUnion bad) :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ #(wrongPointsApproxDeg f d δ 0) + #(corruptPointsDeg f d δ 0) + #(univ.biUnion bad) :=
        Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_left hbi _

open Classical in
/-- Dimension induction for `δ`-approximate individual-degree-`d` testing. -/
private theorem exists_isIndividualDeg_hammingDist_le_mul_approx {m d : ℕ} (hm : 0 < m)
    {δ ε₀ γ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (400 * (m : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2))
    (hqm : 40 * (m : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 ≤ Fintype.card F) (hε₀ : 0 ≤ ε₀)
    (hγ : ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ ≤ 1 / 2) :
    ∀ k : ℕ, (2 * (k : ℝ) + 1) * (ε₀ + k * δ) + 2 * (k : ℝ) ^ 2 * (d : ℝ) / Fintype.card F ≤ γ →
      ∀ h : (Fin k → F) → F, (∑ i, (#(wrongPointsApproxDeg h d δ i) : ℝ)) <
        (1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * (Fintype.card F : ℝ) ^ k →
        ∃ g, IsIndividualDeg d g ∧ (hammingDist h g : ℝ) ≤ γ * (Fintype.card F : ℝ) ^ k := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hr_nonneg : 0 ≤ 1 - 1 / (2 * (m : ℝ)) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  have hr_le_one : 1 - 1 / (2 * (m : ℝ)) ≤ 1 := sub_le_self _ (by positivity)
  intro k
  induction k with
  | zero =>
    exact fun hk h _ => ⟨h, fun _ i => i.elim0,
      by simpa [hammingDist_self] using hε₀.trans (by simpa using hk)⟩
  | succ k ih =>
    intro hk f hf
    have hk' : (2 * (k : ℝ) + 1) * (ε₀ + k * δ) +
        2 * (k : ℝ) ^ 2 * (d : ℝ) / Fintype.card F ≤ γ := by
      refine le_trans ?_ hk
      push_cast
      gcongr <;> linarith only [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * (Fintype.card F : ℝ) ^ k :=
      ⟨_, rfl⟩
    rw [← hθ] at ih
    have hT : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) <
        ((1 - 1 / (2 * (m : ℝ))) * Fintype.card F) * θ := by
      calc _ < _ := hf
        _ = ((1 - 1 / (2 * (m : ℝ))) * Fintype.card F) *
            ((1 - 1 / (2 * (m : ℝ))) ^ k * ε₀ * (Fintype.card F : ℝ) ^ k) := by ring
        _ = _ := by rw [hθ]
    have hθpos : 0 < θ := pos_of_mul_pos_right
      ((Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans_lt hT) (mul_nonneg hr_nonneg hq.le)
    let badW : Finset F :=
      {t | θ ≤ ∑ j, (#(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) : ℝ)}
    let badC : Finset F :=
      {t | (1 / (20 * ((d : ℝ) + 1))) * (Fintype.card F : ℝ) ^ k ≤
        (#{y : Fin k → F | Fin.cons t y ∈ corruptPointsDeg f d δ 0} : ℝ)}
    have hbadW : (#badW : ℝ) * θ < ((1 - 1 / (2 * (m : ℝ))) * Fintype.card F) * θ := by
      calc (#badW : ℝ) * θ
          ≤ ∑ t ∈ badW, ∑ j, (#(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) : ℝ) := by
            simpa only [nsmul_eq_mul] using
              card_nsmul_le_sum badW _ θ fun t ht => (mem_filter.1 ht).2
        _ ≤ ∑ t, ∑ j, (#(wrongPointsApproxDeg (fun y => f (Fin.cons t y)) d δ j) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ ≤ ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) := by
            exact_mod_cast sum_sum_card_wrongPointsApproxDeg_le f d δ
        _ < _ := hT
    have hbadW_lt : (#badW : ℝ) < (1 - 1 / (2 * (m : ℝ))) * Fintype.card F :=
      lt_of_mul_lt_mul_right hbadW hθpos.le
    have hsumC : ∑ t : F, (#{y : Fin k → F | Fin.cons t y ∈ corruptPointsDeg f d δ 0} : ℝ) =
        (#(corruptPointsDeg f d δ 0) : ℝ) := by
      norm_cast
      simpa [Fin.cons_self_tail] using
        (Fin.card_filter_zero_tail (fun t y => Fin.cons t y ∈ corruptPointsDeg f d δ 0)).symm
    have hbadC : (#badC : ℝ) * ((1 / (20 * ((d : ℝ) + 1))) * (Fintype.card F : ℝ) ^ k) ≤
        δ * (Fintype.card F : ℝ) ^ (k + 1) := by
      calc (#badC : ℝ) * ((1 / (20 * ((d : ℝ) + 1))) * (Fintype.card F : ℝ) ^ k)
          ≤ ∑ t ∈ badC, (#{y : Fin k → F | Fin.cons t y ∈ corruptPointsDeg f d δ 0} : ℝ) := by
            simpa only [nsmul_eq_mul] using
              card_nsmul_le_sum badC _ _ fun t ht => (mem_filter.1 ht).2
        _ ≤ ∑ t, (#{y : Fin k → F | Fin.cons t y ∈ corruptPointsDeg f d δ 0} : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ = (#(corruptPointsDeg f d δ 0) : ℝ) := hsumC
        _ ≤ δ * (Fintype.card F : ℝ) ^ (k + 1) := card_corruptPointsDeg_le f d hδ0 0
    have hbadC_le : (#badC : ℝ) ≤ 20 * ((d : ℝ) + 1) * δ * Fintype.card F := by
      have hmul : (#badC : ℝ) * (Fintype.card F : ℝ) ^ k ≤
          (20 * ((d : ℝ) + 1) * δ * Fintype.card F) * (Fintype.card F : ℝ) ^ k := by
        have hpos20 : (0 : ℝ) < 20 * ((d : ℝ) + 1) := by positivity
        have hstep := mul_le_mul_of_nonneg_left hbadC hpos20.le
        have hl : 20 * ((d : ℝ) + 1) * ((#badC : ℝ) * ((1 / (20 * ((d : ℝ) + 1))) *
            (Fintype.card F : ℝ) ^ k)) = (#badC : ℝ) * (Fintype.card F : ℝ) ^ k := by
          field_simp
        have hr : 20 * ((d : ℝ) + 1) * (δ * (Fintype.card F : ℝ) ^ (k + 1)) =
            (20 * ((d : ℝ) + 1) * δ * Fintype.card F) * (Fintype.card F : ℝ) ^ k := by
          rw [pow_succ]; ring
        linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    -- `((d : ℝ) + 1) + 20 * (d + 1) * δ * |F| ≤ |F| / (2 m)`, leaving at least `d + 1` good slices.
    have hgap : ((d : ℝ) + 1) + 20 * ((d : ℝ) + 1) * δ * Fintype.card F ≤
        Fintype.card F / (2 * m) := by
      have h1 : 400 * (m : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 * δ ≤ 1 := by
        rwa [le_div_iff₀' (by positivity)] at hδ
      have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := le_self_pow₀ hm1 two_ne_zero
      have hd_sq : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 := le_self_pow₀ hd1 two_ne_zero
      have hmd_sq : (m : ℝ) * ((d : ℝ) + 1) ≤ (m : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 :=
        mul_le_mul hm_sq hd_sq (by positivity) (by positivity)
      have h2m_d : 2 * (m : ℝ) * ((d : ℝ) + 1) ≤ Fintype.card F / 2 := by
        linarith only [hmd_sq, hqm]
      have hstep : 40 * (m : ℝ) * ((d : ℝ) + 1) * δ ≤ 1 / 2 := by
        have h80 : 80 * (m : ℝ) * ((d : ℝ) + 1) * δ ≤
            400 * (m : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 * δ := by
          have := mul_le_mul_of_nonneg_right hmd_sq hδ0
          linarith only [this, mul_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) hδ0]
        linarith only [h80, h1]
      have h2m_c : 40 * (m : ℝ) * ((d : ℝ) + 1) * δ * Fintype.card F ≤ Fintype.card F / 2 := by
        have := mul_le_mul_of_nonneg_right hstep hq.le
        linarith only [this]
      rw [le_div_iff₀ (by positivity)]
      have hmul_eq : (((d : ℝ) + 1) + 20 * ((d : ℝ) + 1) * δ * Fintype.card F) * (2 * m) =
          2 * (m : ℝ) * ((d : ℝ) + 1) + 40 * (m : ℝ) * ((d : ℝ) + 1) * δ * Fintype.card F := by
        ring
      linarith only [hmul_eq, h2m_d, h2m_c]
    have hlt : #badW + #badC + d < Fintype.card F := by
      suffices ((#badW + #badC + d : ℕ) : ℝ) < Fintype.card F from mod_cast this
      have hsub : (1 - 1 / (2 * (m : ℝ))) * Fintype.card F =
          Fintype.card F - Fintype.card F / (2 * m) := by ring
      push_cast
      linarith only [hbadW_lt, hbadC_le, hgap, hsub]
    let good : Finset F := (badW ∪ badC)ᶜ
    have hcompl_le : #goodᶜ ≤ #badW + #badC := by
      simpa [good, compl_compl] using card_union_le badW badC
    have hcard : #good + #goodᶜ = Fintype.card F := card_add_card_compl good
    have hgood_ge : d + 1 ≤ #good := by omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hgood_ge
    let e : Fin (d + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
    let nodes : Fin (d + 1) ↪ F :=
      ⟨fun r => (e r).val, fun a b hab => e.injective (Subtype.ext hab)⟩
    have hnode_good (r : Fin (d + 1)) :
        (∑ j, (#(wrongPointsApproxDeg (fun y => f (Fin.cons (nodes r) y)) d δ j) : ℝ)) < θ ∧
        (#{y : Fin k → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0} : ℝ) <
          (1 / (20 * ((d : ℝ) + 1))) * (Fintype.card F : ℝ) ^ k := by
      have hm_good : nodes r ∈ good := hSsub (e r).property
      simp only [good, badW, badC, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or,
        not_le] at hm_good
      exact hm_good
    choose gs hgs_ind hgs_dist using fun r => ih hk' _ (hnode_good r).1
    obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_le_of_slices_approx f δ nodes hgs_ind
    refine ⟨g, hg, ?_⟩
    have hpow : (1 - 1 / (2 * (m : ℝ))) ^ (k + 1) ≤ 1 := pow_le_one₀ hr_nonneg hr_le_one
    have hTle : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) ≤
        ε₀ * (Fintype.card F : ℝ) ^ (k + 1) := by
      calc _ ≤ _ := hf.le
        _ ≤ 1 * ε₀ * (Fintype.card F : ℝ) ^ (k + 1) := by gcongr
        _ = ε₀ * (Fintype.card F : ℝ) ^ (k + 1) := by ring
    have hW0 : (#(wrongPointsApproxDeg f d δ 0) : ℝ) ≤
        ∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) :=
      single_le_sum (f := fun i => (#(wrongPointsApproxDeg f d δ i) : ℝ))
        (fun _ _ => by positivity) (mem_univ (0 : Fin (k + 1)))
    have hsum_slices :
        (∑ r : Fin (d + 1), ((hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) +
          #{y : Fin k → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0})) ≤
        (((d : ℝ) + 1) * γ + 1 / 20) * (Fintype.card F : ℝ) ^ k := by
      calc _ ≤ ∑ _r : Fin (d + 1),
              (γ * (Fintype.card F : ℝ) ^ k +
                (1 / (20 * ((d : ℝ) + 1))) * (Fintype.card F : ℝ) ^ k) :=
            sum_le_sum fun r _ => add_le_add (hgs_dist r) (hnode_good r).2.le
        _ = ((d : ℝ) + 1) *
              (γ * (Fintype.card F : ℝ) ^ k +
                (1 / (20 * ((d : ℝ) + 1))) * (Fintype.card F : ℝ) ^ k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
        _ = (((d : ℝ) + 1) * γ + 1 / 20) * (Fintype.card F : ℝ) ^ k := by
            field_simp
    have hhalf : (hammingDist f g : ℝ) ≤
        (ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ) * (Fintype.card F : ℝ) ^ (k + 1) := by
      calc (hammingDist f g : ℝ)
          ≤ (#(wrongPointsApproxDeg f d δ 0) : ℝ) + (#(corruptPointsDeg f d δ 0) : ℝ) +
              (Fintype.card F : ℝ) * ∑ r : Fin (d + 1),
                ((hammingDist (fun y => f (Fin.cons (nodes r) y)) (gs r) : ℝ) +
                  #{y : Fin k → F | Fin.cons (nodes r) y ∈ corruptPointsDeg f d δ 0}) := by
            exact_mod_cast hfg
        _ ≤ ε₀ * (Fintype.card F : ℝ) ^ (k + 1) + δ * (Fintype.card F : ℝ) ^ (k + 1) +
              (Fintype.card F : ℝ) *
                ((((d : ℝ) + 1) * γ + 1 / 20) * (Fintype.card F : ℝ) ^ k) := by
            gcongr
            · exact hW0.trans hTle
            · exact card_corruptPointsDeg_le f d hδ0 0
        _ = (ε₀ + δ + 1 / 20 + ((d : ℝ) + 1) * γ) * (Fintype.card F : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
    have hself := hg.hammingDist_le_of_le_mul_approx hδ0 (by linarith only [hε₀, hδ0, hγ]) hhalf
    rw [Nat.add_sub_cancel] at hself
    calc (hammingDist f g : ℝ) ≤ _ := hself
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) *
            (ε₀ * (Fintype.card F : ℝ) ^ (k + 1) +
              ((k + 1 : ℕ) : ℝ) * δ * (Fintype.card F : ℝ) ^ (k + 1)) +
            2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) * (Fintype.card F : ℝ) ^ k := by gcongr
      _ = ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (ε₀ + ((k + 1 : ℕ) : ℝ) * δ) +
            2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) / Fintype.card F) *
            (Fintype.card F : ℝ) ^ (k + 1) := by
          field_simp; ring
      _ ≤ γ * (Fintype.card F : ℝ) ^ (k + 1) := by gcongr

/-- **Polynomial soundness of the individual-degree-`d` axis test (`δ`-approximate lines)**:
if in every direction fewer than an `ε` fraction of axis lines fail `IsApproxPolyDeg d δ`,
`|F| ≥ 40 * n ^ 2 * (d + 1) ^ 2`, `0 ≤ δ ≤ 1 / (400 * n ^ 2 * (d + 1) ^ 2)`, and
`ε ≤ 1 / (800 * n ^ 3 * (d + 1) ^ 2)`, then some `IsIndividualDeg d` function agrees with `f`
outside fewer than a `3 * n ^ 2 * (ε + δ + d / |F|)` fraction of `F ^ n`. -/
theorem exists_isIndividualDeg_hammingDist_lt_of_approx {n d : ℕ} (f : (Fin n → F) → F)
    {ε δ : ℝ} (hn : 0 < n)
    (hq : 40 * n ^ 2 * (d + 1) ^ 2 ≤ Fintype.card F) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (400 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2))
    (hε : ε ≤ 1 / (800 * (n : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2))
    (hW : ∀ i, (#(wrongPointsApproxDeg f d δ i) : ℝ) < ε * Fintype.card F ^ n) :
    ∃ g, IsIndividualDeg d g ∧
      (hammingDist f g : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hqr : 40 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 ≤ Fintype.card F := by exact_mod_cast hq
  have hεpos : 0 < ε := pos_of_mul_pos_left
    ((Nat.cast_nonneg _).trans_lt (hW ⟨0, hn⟩)) (pow_nonneg hq0.le n)
  have hsum : (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) <
      n * ε * (Fintype.card F : ℝ) ^ n := by
    calc (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ))
        < ∑ _i : Fin n, ε * (Fintype.card F : ℝ) ^ n :=
          sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ => hW i
      _ = n * ε * (Fintype.card F : ℝ) ^ n := by simp [mul_assoc]
  -- Run the induction with `ε₀ = 3 n ε` and `γ = 1 / (5 * (d + 1))`.
  let γ : ℝ := 1 / (5 * ((d : ℝ) + 1))
  have hn2 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ hnr two_ne_zero
  have hn3 : (n : ℝ) ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hnr (by decide)
  have hd_sq : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 := le_self_pow₀ hd1 two_ne_zero
  have hε_raw : 800 * (n : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 * ε ≤ 1 := by
    rwa [le_div_iff₀' (by positivity)] at hε
  have hδ_raw : 400 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 * δ ≤ 1 := by
    rwa [le_div_iff₀' (by positivity)] at hδ
  have hεn : (n : ℝ) ^ 2 * ((d : ℝ) + 1) * ε ≤ 1 / 800 := by
    have : (n : ℝ) ^ 2 * ((d : ℝ) + 1) ≤ (n : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 :=
      mul_le_mul hn3 hd_sq (by positivity) (by positivity)
    nlinarith
  have hε1 : (n : ℝ) * ε ≤ 1 / 800 := by
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 * ((d : ℝ) + 1) := by nlinarith
    nlinarith
  have hδn : (n : ℝ) ^ 2 * ((d : ℝ) + 1) * δ ≤ 1 / 400 := by
    have : (n : ℝ) ^ 2 * ((d : ℝ) + 1) ≤ (n : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by gcongr
    nlinarith
  have hδ1 : δ ≤ 1 / 400 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((d : ℝ) + 1) := by nlinarith
    nlinarith
  have hqn : 2 * (n : ℝ) ^ 2 * (d : ℝ) / Fintype.card F ≤ 1 / (20 * ((d : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hq0 (by positivity)]
    have hdl : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have : 2 * (n : ℝ) ^ 2 * (d : ℝ) * (20 * ((d : ℝ) + 1)) ≤
        40 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by nlinarith
    linarith
  have hpow : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
    have h1n : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hnr])
    have hb := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith only [h1n]) n
    have hn2n : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by
      have : (n : ℝ) ≠ 0 := mod_cast hn.ne'
      field_simp
    rw [← sub_eq_add_neg] at hb
    linarith only [hb, hn2n, mul_neg (n : ℝ) (1 / (2 * (n : ℝ)))]
  have hγ1 : 3 * (n : ℝ) * ε + δ + 1 / 20 + ((d : ℝ) + 1) * γ ≤ 1 / 2 := by
    have hdγ : ((d : ℝ) + 1) * γ = 1 / 5 := by dsimp only [γ]; field_simp
    linarith only [hε1, hδ1, hdγ]
  have hγ2 : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) +
      2 * (n : ℝ) ^ 2 * (d : ℝ) / Fintype.card F ≤ γ := by
    have h1 : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) ≤
        9 * (n : ℝ) ^ 2 * ε + 3 * (n : ℝ) ^ 2 * δ := by
      have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * n := by linarith
      have : (2 * (n : ℝ) + 1) * (3 * n * ε + n * δ) ≤ 3 * n * (3 * n * ε + n * δ) :=
        mul_le_mul_of_nonneg_right h2n1 (by positivity)
      linarith
    have h2 : (9 * (n : ℝ) ^ 2 * ε + 3 * (n : ℝ) ^ 2 * δ) * ((d : ℝ) + 1) ≤ 9 / 800 + 3 / 400 := by
      nlinarith
    have h3 : 9 * (n : ℝ) ^ 2 * ε + 3 * (n : ℝ) ^ 2 * δ ≤ (9 / 800 + 3 / 400) / ((d : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).2 h2
    have h4 : (9 / 800 + 3 / 400) / ((d : ℝ) + 1) + 1 / (20 * ((d : ℝ) + 1)) ≤ γ := by
      dsimp only [γ]
      have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [show 1 / (20 * ((d : ℝ) + 1)) = (1 / 20) / ((d : ℝ) + 1) by field_simp,
        show 1 / (5 * ((d : ℝ) + 1)) = (1 / 5) / ((d : ℝ) + 1) by field_simp, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    linarith only [h1, h3, hqn, h4]
  have hnε : (n : ℝ) * ε ≤ 1 / 2 * (3 * n * ε) := by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hεpos.le]
  obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_le_mul_approx (F := F) (d := d)
    hn hδ0 hδ hqr (by positivity) hγ1 n hγ2 f (by
      calc (∑ i, (#(wrongPointsApproxDeg f d δ i) : ℝ)) < n * ε * (Fintype.card F : ℝ) ^ n := hsum
        _ ≤ 1 / 2 * (3 * n * ε) * (Fintype.card F : ℝ) ^ n := by gcongr
        _ ≤ (1 - 1 / (2 * (n : ℝ))) ^ n * (3 * n * ε) * (Fintype.card F : ℝ) ^ n := by gcongr)
  refine ⟨g, hg, ?_⟩
  have h2γ : 2 * γ ≤ 1 := by
    dsimp only [γ]
    rw [show 2 * (1 / (5 * ((d : ℝ) + 1))) = 2 / (5 * ((d : ℝ) + 1)) by ring,
      div_le_one (by positivity)]
    linarith
  have hself' := hg.hammingDist_le_of_le_mul_approx hδ0 h2γ hfg
  have hqn1 : (Fintype.card F : ℝ) ^ (n - 1) * Fintype.card F = (Fintype.card F : ℝ) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  calc (hammingDist f g : ℝ) ≤ _ := hself'
    _ < (2 * n + 1) * (n * ε * (Fintype.card F : ℝ) ^ n +
          n * δ * (Fintype.card F : ℝ) ^ n) +
        2 * (n : ℝ) ^ 2 * (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by gcongr
    _ ≤ 3 * n ^ 2 * (ε + δ) * (Fintype.card F : ℝ) ^ n +
          2 * (n : ℝ) ^ 2 * (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
        have : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) * (ε + δ) * (Fintype.card F : ℝ) ^ n) :=
          mul_nonneg (sub_nonneg.mpr hnr) (by positivity)
        linarith
    _ ≤ 3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
        rw [← hqn1, ← sub_nonneg]; field_simp; ring_nf; positivity

/-- **Line-oracle soundness for individual-degree-`d` testing**:
if a degree-`≤ d` axis-line oracle `L` agrees with a point oracle `f` with expected rejection
probability `< ε * δ / n`, then `f` is within relative distance `3 n^2 (ε + δ + d / |F|)` of a
polynomial in `MvPolynomial.restrictDegree (Fin n) F d`. -/
theorem exists_restrictDegree_hammingDist_lt_of_lineOracle {n d : ℕ}
    (f : (Fin n → F) → F) (L : Fin n → (Fin n → F) → (F → F))
    (hL : ∀ i x, IsPolyDeg d (L i x))
    {ε δ : ℝ} (hn : 0 < n)
    (hq : 40 * n ^ 2 * (d + 1) ^ 2 ≤ Fintype.card F)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (400 * (n : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2))
    (hε : ε ≤ 1 / (800 * (n : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2))
    (hrej : (𝔼 i : Fin n, 𝔼 x : Fin n → F,
      if L i (update x i 0) (x i) = f x then (0 : ℝ) else 1) < ε * δ / n) :
    ∃ P ∈ MvPolynomial.restrictDegree (Fin n) F d,
      (hammingDist f (fun x => MvPolynomial.eval x P) : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
  classical
  have hq' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hsum_rej : (∑ i : Fin n, (#({x | L i (update x i 0) (x i) ≠ f x} :
      Finset (Fin n → F)) : ℝ)) < ε * δ * (Fintype.card F : ℝ) ^ n := by
    have hexp (i : Fin n) :
        (𝔼 x : Fin n → F, if L i (update x i 0) (x i) = f x then (0 : ℝ) else (1 : ℝ)) =
          (#({x : Fin n → F | L i (update x i 0) (x i) ≠ f x} : Finset (Fin n → F)) : ℝ) /
            (Fintype.card F : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Finset.natCast_card_filter]
      exact congrArg (· / _) (Finset.sum_congr rfl fun x _ => by simp [ite_not])
    simp_rw [hexp] at hrej
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div, div_div,
      div_lt_iff₀ (by positivity)] at hrej
    rwa [mul_comm (_ ^ n) (n : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hrej
  have happrox : ∃ g, IsIndividualDeg d g ∧
      (hammingDist f g : ℝ) <
        3 * (n : ℝ) ^ 2 * (ε + δ + (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
    refine exists_isIndividualDeg_hammingDist_lt_of_approx f hn hq hδ0 hδ hε fun i => ?_
    let D : Finset (Fin n → F) := {x | L i (update x i 0) (x i) ≠ f x}
    have hDi : (#D : ℝ) < ε * δ * (Fintype.card F : ℝ) ^ n :=
      (Finset.single_le_sum (f := fun j => (#({x | L j (update x j 0) (x j) ≠ f x} :
        Finset (Fin n → F)) : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i)).trans_lt hsum_rej
    let τ : (Fin n → F) × F → (Fin n → F) × F := fun p => (update p.1 i p.2, p.1 i)
    have hτ : Function.Involutive τ := fun p => by simp [τ]
    let g : (Fin n → F) × F → ℝ := fun p =>
      if p.1 ∈ wrongPointsApproxDeg f d δ i ∧ L i (update p.1 i 0) (p.1 i) ≠ f p.1 then 1 else 0
    have hsum_eq : ∑ p : (Fin n → F) × F, g p = ∑ p : (Fin n → F) × F, g (τ p) :=
      (Fintype.sum_equiv hτ.toPerm _ _ fun _ => rfl).symm
    have hLHS : ∑ p : (Fin n → F) × F, g p ≤ (Fintype.card F : ℝ) * (#D : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hsplit (x : Fin n → F) : (∑ _t : F, g (x, _t)) =
          if x ∈ wrongPointsApproxDeg f d δ i ∩ D then (Fintype.card F : ℝ) else 0 := by
        by_cases hx : x ∈ wrongPointsApproxDeg f d δ i ∧ L i (update x i 0) (x i) ≠ f x <;>
          simp [g, D, hx]
      simp_rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_comm _ (Fintype.card F : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hq'.le
    have hRHS : (#(wrongPointsApproxDeg f d δ i) : ℝ) * (δ * Fintype.card F) ≤
        ∑ p : (Fin n → F) × F, g (τ p) := by
      rw [Fintype.sum_prod_type]
      have hτ_apply (x : Fin n → F) (t : F) :
          g (τ (x, t)) = if x ∈ wrongPointsApproxDeg f d δ i ∧
            lineRestrict f x i t ≠ L i (update x i 0) t then 1 else 0 := by
        by_cases hx : x ∈ wrongPointsApproxDeg f d δ i <;>
          by_cases heq : f (update x i t) = L i (update x i 0) t <;>
          simp [g, τ, mem_wrongPointsApproxDeg_update, lineRestrict, hx, heq, ne_comm]
      simp_rw [hτ_apply]
      calc (#(wrongPointsApproxDeg f d δ i) : ℝ) * (δ * Fintype.card F) =
            ∑ _x ∈ wrongPointsApproxDeg f d δ i, (δ * Fintype.card F) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ wrongPointsApproxDeg f d δ i,
              ∑ t : F, if x ∈ wrongPointsApproxDeg f d δ i ∧
                lineRestrict f x i t ≠ L i (update x i 0) t then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun x hx => ?_
              simp only [hx, true_and, ← Finset.natCast_card_filter]
              by_contra! hle
              exact (by simpa [wrongPointsApproxDeg] using hx :
                  ¬IsApproxPolyDeg d δ (lineRestrict f x i))
                ⟨L i (update x i 0), hL i (update x i 0), hle.le⟩
        _ ≤ ∑ x : Fin n → F, ∑ t : F, if x ∈ wrongPointsApproxDeg f d δ i ∧
                lineRestrict f x i t ≠ L i (update x i 0) t then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => by positivity
    have hδW : δ * (#(wrongPointsApproxDeg f d δ i) : ℝ) ≤ (#D : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hq'
      linarith only [hsum_eq, hLHS, hRHS,
        mul_left_comm (#(wrongPointsApproxDeg f d δ i) : ℝ) δ (Fintype.card F),
        mul_comm (Fintype.card F : ℝ) (#D : ℝ)]
    exact lt_of_mul_lt_mul_left
      (by linarith only [hδW, hDi, mul_left_comm δ ε ((Fintype.card F : ℝ) ^ n)]) hδ0
  obtain ⟨g, hg, hfg⟩ := happrox
  have hd_lt : d < Fintype.card F := by
    have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have hd1 : d + 1 ≤ (d + 1) ^ 2 := Nat.le_self_pow (by decide) (d + 1)
    nlinarith
  obtain ⟨P, hP, hPeval⟩ := exists_mem_restrictDegree_of_isIndividualDeg hd_lt hg
  refine ⟨P, hP, ?_⟩
  have hfun : (fun x => MvPolynomial.eval x P) = g := funext hPeval
  rwa [hfun]

end Cslib.Code
