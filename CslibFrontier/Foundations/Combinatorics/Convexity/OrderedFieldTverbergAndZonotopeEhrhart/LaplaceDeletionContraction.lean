/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.MinorGcdAndUnimodular

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Laplace Deletion–Contraction for Zonotope Minor-GCDs, Ehrhart Polynomials, and Rank

Purely algebraic, zero-`Real` (`assert_not_exists Real`) deletion–contraction identities for
integer generator families `V : Fin (m + 1) → Fin (d' + 1) → ℤ` whose last generator has been
unimodularly reduced to either `0` or a positive multiple `g · e_{d'}` of the last standard basis
vector:

1. **Order-embedding bookkeeping:** compatibility of `Finset.orderEmbOfFin` with `finCongr`,
   `Fin.castSuccEmb`, and inserting `Fin.last`.
2. **Laplace expansion of minor GCDs & Ehrhart polynomials:**
   `minorGcd_insert_last_basis`, `zonotopeEhrhartPoly_snoc_zero`, and
   `zonotopeEhrhartPoly_snoc_last_basis` (`L_{Z(V)}(X) = L_{Z(V')}(X) + g · X · L_{Z(πV')}(X)`).
3. **Rank deletion–contraction dichotomy:** `generatorRank_snoc_zero` and
   `generatorRank_snoc_last_basis_cases` distinguishing the non-coloop (`rank V = rank V'`,
   `rank V' = rank πV' + 1`) and coloop (`rank V = rank V' + 1`, `rank V' = rank πV'`) cases.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.orderEmbOfFin_finCongr`: invariance of
  `Finset.orderEmbOfFin` under cardinality reindexing.
* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly_snoc_zero`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly_snoc_last_basis`: deletion and
  deletion–contraction identities for `zonotopeEhrhartPoly`.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_snoc_zero`,
  `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_snoc_last_basis_cases`: rank
  deletion–contraction identities for `generatorRank`.

## Implementation notes

Laplace expansion along the last row (`Matrix.det_succ_row`) reduces every `(|J| + 1) × (|J| + 1)`
minor containing the basis generator `g · e_{d'}` to `g` times the corresponding `|J| × |J|` minor
of the projected matrix `πV'`, yielding both `minorGcd_insert_last_basis` and the polynomial
deletion–contraction identity without determinant sign bookkeeping.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Order-Embedding Bookkeeping -/

section OrderEmbHelpers

/-- Reindexing `Finset.orderEmbOfFin` along two proofs of the cardinality of `s`. -/
theorem orderEmbOfFin_finCongr {α : Type*} [LinearOrder α] {s : Finset α} {k₁ k₂ : ℕ}
    (h₁ : s.card = k₁) (h₂ : s.card = k₂) (r : Fin k₂) :
    s.orderEmbOfFin h₁ ((finCongr (h₁.symm.trans h₂)).symm r) = s.orderEmbOfFin h₂ r := by
  obtain rfl := h₁.symm.trans h₂
  rfl

private theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hst : s = t) (hs : s.card = k) (ht : t.card = k) (r : Fin k) :
    s.orderEmbOfFin hs r = t.orderEmbOfFin ht r := by
  subst hst
  rfl

private theorem orderEmbOfFin_map_castSucc {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (hmap : (J.map Fin.castSuccEmb).card = k) (r : Fin k) :
    (J.map Fin.castSuccEmb).orderEmbOfFin hmap r =
      Fin.castSucc (J.orderEmbOfFin hJ r) := by
  let g : Fin k ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono (fun r => Fin.castSucc (J.orderEmbOfFin hJ r))
      (fun a b h => Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin hJ).strictMono h))
  have hrange : Set.range g = (J.map Fin.castSuccEmb : Set (Fin (n + 1))) := by
    ext x
    simp only [Set.mem_range, g, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨r', rfl⟩
      exact ⟨J.orderEmbOfFin hJ r', J.orderEmbOfFin_mem hJ r', rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hmem : a ∈ Set.range (J.orderEmbOfFin hJ) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      obtain ⟨r', hr'⟩ := hmem
      exact ⟨r', congrArg Fin.castSucc hr'⟩
  have heq : (g : Fin k → Fin (n + 1)) = (J.map Fin.castSuccEmb).orderEmbOfFin hmap :=
    Finset.orderEmbOfFin_unique hmap (fun r' => by
      have hgmem : g r' ∈ Set.range g := ⟨r', rfl⟩
      rw [hrange] at hgmem
      exact hgmem) g.strictMono
  exact (congrFun heq r).symm

private theorem orderEmbOfFin_insert_last {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (hins : (insert (Fin.last n) (J.map Fin.castSuccEmb)).card = k + 1) :
    (∀ r : Fin k,
      (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins r.castSucc =
        Fin.castSucc (J.orderEmbOfFin hJ r)) ∧
    (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins (Fin.last k) =
      Fin.last n := by
  let f : Fin (k + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) fun r => Fin.castSucc (J.orderEmbOfFin hJ r)
  have hf_strict : StrictMono f := by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ ?_ a
    · intro hab
      exact (not_lt_of_ge (Fin.le_last b) hab).elim
    · intro a'
      refine Fin.lastCases ?_ ?_ b
      · intro _
        simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact Fin.castSucc_lt_last _
      · intro b' hab
        simp only [f, Fin.lastCases_castSucc]
        have hab' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
        exact Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin hJ).strictMono hab')
  have hf_mem : ∀ i : Fin (k + 1),
      f i ∈ insert (Fin.last n) (J.map Fin.castSuccEmb) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [f]
    · intro r
      simp only [f, Fin.lastCases_castSucc, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      right
      exact ⟨J.orderEmbOfFin hJ r, J.orderEmbOfFin_mem hJ r, rfl⟩
  have heq : f = (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins :=
    Finset.orderEmbOfFin_unique hins hf_mem hf_strict
  refine ⟨fun r => ?_, ?_⟩
  · rw [← heq]
    simp [f]
  · rw [← heq]
    simp [f]

end OrderEmbHelpers

/-! ### Laplace Expansion and Ehrhart Deletion–Contraction -/

section EhrhartDeletionContraction

private theorem minorGcd_map_castSucc {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (J : Finset (Fin m)) :
    minorGcd V (J.map Fin.castSuccEmb) = minorGcd (fun i => V i.castSucc) J := by
  unfold minorGcd
  have hcard : (J.map Fin.castSuccEmb).card = J.card := Finset.card_map _
  have hfilt : (univ.filter fun C : Finset (Fin d) =>
      C.card = (J.map Fin.castSuccEmb).card) =
      (univ.filter fun C : Finset (Fin d) => C.card = J.card) := by
    ext C
    simp [hcard]
  rw [hfilt]
  refine Finset.gcd_congr rfl fun C hC => ?_
  have hCcard : C.card = J.card := (Finset.mem_filter.mp hC).right
  have hCcard' : C.card = (J.map Fin.castSuccEmb).card := hCcard.trans hcard.symm
  rw [dite_eq_left hCcard', dite_eq_left hCcard]
  have hmat_det :
      (Matrix.of fun (r c : Fin (J.map Fin.castSuccEmb).card) =>
        V ((J.map Fin.castSuccEmb).orderEmbOfFin rfl r)
          (C.orderEmbOfFin hCcard' c)).det =
      (Matrix.of fun (r c : Fin J.card) =>
        V (J.orderEmbOfFin rfl r).castSucc (C.orderEmbOfFin hCcard c)).det := by
    let e : Fin (J.map Fin.castSuccEmb).card ≃ Fin J.card := finCongr hcard
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    have hrow : (J.map Fin.castSuccEmb).orderEmbOfFin rfl (e.symm r) =
        (J.orderEmbOfFin rfl r).castSucc := by
      rw [orderEmbOfFin_finCongr rfl hcard r, orderEmbOfFin_map_castSucc J rfl hcard r]
    have hcol : C.orderEmbOfFin hCcard' (e.symm c) = C.orderEmbOfFin hCcard c :=
      orderEmbOfFin_finCongr hCcard' hCcard c
    rw [hrow, hcol]
  rw [hmat_det]

private theorem minorGcd_insert_last_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) (I : Finset (Fin (m + 1))) (hmem : Fin.last m ∈ I) :
    minorGcd V I = 0 := by
  unfold minorGcd
  rw [Finset.gcd_eq_zero_iff]
  intro C hC
  have hCcard : C.card = I.card := (Finset.mem_filter.mp hC).right
  rw [dite_eq_left hCcard]
  have hr : ∃ r : Fin I.card, I.orderEmbOfFin rfl r = Fin.last m := by
    have hmem' : Fin.last m ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    exact hmem'
  obtain ⟨r, hr⟩ := hr
  have hdet0 : (Matrix.of fun (r' c : Fin I.card) =>
      V (I.orderEmbOfFin rfl r') (C.orderEmbOfFin hCcard c)).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero r fun c => ?_
    simp [hr, hzero]
  rw [hdet0]
  rfl

/-- Preimage of a column set `C ⊆ Fin (d' + 1)` under `Fin.castSucc`. -/
private def initCols {d' : ℕ} (C : Finset (Fin (d' + 1))) : Finset (Fin d') :=
  univ.filter fun j : Fin d' => j.castSucc ∈ C

/-- Laplace expansion along the last basis row `g · e_{d'}` for a single `|I| × |I|` minor. -/
private theorem det_insert_last_basis_abs {m d' : ℕ} (V : Fin (m + 1) → Fin (d' + 1) → ℤ)
    (g : ℕ) (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (J : Finset (Fin m)) (C : Finset (Fin (d' + 1)))
    (hC : C.card = (insert (Fin.last m) (J.map Fin.castSuccEmb)).card) :
    (Matrix.of fun (r c : Fin (insert (Fin.last m) (J.map Fin.castSuccEmb)).card) =>
      V ((insert (Fin.last m) (J.map Fin.castSuccEmb)).orderEmbOfFin rfl r)
        (C.orderEmbOfFin hC c)).det.natAbs =
    if Fin.last d' ∈ C then
      g * (if hC' : (initCols C).card = J.card then
        (Matrix.of fun (r c : Fin J.card) =>
          V (J.orderEmbOfFin rfl r).castSucc
            ((initCols C).orderEmbOfFin hC' c).castSucc).det.natAbs
      else 0)
    else 0 := by
  let I := insert (Fin.last m) (J.map Fin.castSuccEmb)
  have hIcard : I.card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  have hCsucc : C.card = J.card + 1 := hC.trans hIcard
  let eI : Fin I.card ≃ Fin (J.card + 1) := finCongr hIcard
  have hdet_reindex :
      (Matrix.of fun (r c : Fin I.card) =>
        V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det =
      (Matrix.of fun (r c : Fin (J.card + 1)) =>
        V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)).det := by
    rw [← Matrix.det_reindex_self eI]
    apply congrArg Matrix.det
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rw [orderEmbOfFin_finCongr rfl hIcard r, orderEmbOfFin_finCongr hC hCsucc c]
  change (Matrix.of fun (r c : Fin I.card) =>
      V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det.natAbs = _
  rw [hdet_reindex]
  have hIemb := orderEmbOfFin_insert_last J rfl hIcard
  by_cases hlastC : Fin.last d' ∈ C
  · -- Column set `C` contains `Fin.last d'`: expand along the last row `g · e_{d'}`.
    rw [ite_eq_left hlastC]
    let C' := initCols C
    have hC_eq : C = insert (Fin.last d') (C'.map Fin.castSuccEmb) := by
      ext x
      refine Fin.lastCases (by simp [hlastC]) (fun x' => ?_) x
      simp [C', initCols, (Fin.castSucc_lt_last x').ne]
    have hC'card : C'.card = J.card := by
      have h1 : C.card = C'.card + 1 := by
        rw [hC_eq, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
      omega
    rw [dite_eq_left hC'card]
    have hCemb_aux := orderEmbOfFin_insert_last C' hC'card (by rwa [← hC_eq])
    have hCemb_cast : ∀ c : Fin J.card,
        C.orderEmbOfFin hCsucc c.castSucc = (C'.orderEmbOfFin hC'card c).castSucc := fun c => by
      rw [orderEmbOfFin_congr hC_eq hCsucc (by rwa [← hC_eq]) c.castSucc, hCemb_aux.left c]
    have hCemb_last : C.orderEmbOfFin hCsucc (Fin.last J.card) = Fin.last d' := by
      rw [orderEmbOfFin_congr hC_eq hCsucc (by rwa [← hC_eq]) (Fin.last J.card), hCemb_aux.right]
    let A : Matrix (Fin (J.card + 1)) (Fin (J.card + 1)) ℤ :=
      Matrix.of fun r c => V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)
    have hdet_A : A.det = (g : ℤ) * (Matrix.of fun (r c : Fin J.card) =>
        V (J.orderEmbOfFin rfl r).castSucc (C'.orderEmbOfFin hC'card c).castSucc).det := by
      rw [Matrix.det_succ_row A (Fin.last J.card), Finset.sum_eq_single (Fin.last J.card)]
      · have hsign : (-1 : ℤ) ^ ((Fin.last J.card : ℕ) + (Fin.last J.card : ℕ)) = 1 :=
          Even.neg_one_pow ⟨J.card, by simp⟩
        have hentry : A (Fin.last J.card) (Fin.last J.card) = (g : ℤ) := by
          simp [A, I, hIemb.right, hCemb_last, hlast]
        have hsub : A.submatrix (Fin.last J.card).succAbove (Fin.last J.card).succAbove =
            Matrix.of fun (r c : Fin J.card) =>
              V (J.orderEmbOfFin rfl r).castSucc (C'.orderEmbOfFin hC'card c).castSucc := by
          ext r c
          simp [A, I, Fin.succAbove_last, hIemb.left r, hCemb_cast c]
        rw [hsign, one_mul, hentry, hsub]
      · intro c _ hc
        have hval : C.orderEmbOfFin hCsucc c ≠ Fin.last d' := fun h =>
          hc ((C.orderEmbOfFin hCsucc).injective (h.trans hCemb_last.symm))
        have hentry0 : A (Fin.last J.card) c = 0 := by simp [A, I, hIemb.right, hlast, hval]
        simp [hentry0]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    change A.det.natAbs = _
    rw [hdet_A, Int.natAbs_mul, Int.natAbs_natCast]
  · -- Column set `C` misses `Fin.last d'`: the last row is identically zero.
    rw [ite_eq_right hlastC]
    have hdet0 : (Matrix.of fun (r c : Fin (J.card + 1)) =>
        V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last J.card) fun c => ?_
      have hne : C.orderEmbOfFin hCsucc c ≠ Fin.last d' := fun h =>
        hlastC (h ▸ C.orderEmbOfFin_mem hCsucc c)
      simp [I, hIemb.right, hlast, hne]
    rw [hdet0]
    rfl

private theorem minorGcd_insert_last_basis {m d' : ℕ} (V : Fin (m + 1) → Fin (d' + 1) → ℤ)
    (g : ℕ) (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (J : Finset (Fin m)) :
    minorGcd V (insert (Fin.last m) (J.map Fin.castSuccEmb)) =
      g * minorGcd (fun i j => V i.castSucc j.castSucc) J := by
  let I := insert (Fin.last m) (J.map Fin.castSuccEmb)
  have hIcard : I.card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  let πV' : Fin m → Fin d' → ℤ := fun i j => V i.castSucc j.castSucc
  apply Nat.dvd_antisymm
  · conv_rhs => unfold minorGcd
    rw [← normalize_eq g, ← Finset.gcd_mul_left, Finset.dvd_gcd_iff]
    intro C' hC'
    have hC'card : C'.card = J.card := (Finset.mem_filter.mp hC').right
    let C := insert (Fin.last d') (C'.map Fin.castSuccEmb)
    have hCcard : C.card = I.card := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        hC'card, hIcard]
    have hdvd : minorGcd V I ∣
        (Matrix.of fun (r c : Fin I.card) =>
          V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hCcard c)).det.natAbs :=
      minorGcd_dvd_det V I C hCcard
    rw [det_insert_last_basis_abs V g hlast J C hCcard,
      ite_eq_left (Finset.mem_insert_self _ _)] at hdvd
    have hC'_recover : initCols C = C' := by
      ext j
      simp [C, initCols]
    simp only [hC'_recover, dite_eq_left hC'card] at hdvd ⊢
    exact hdvd
  · conv_rhs => unfold minorGcd
    rw [Finset.dvd_gcd_iff]
    intro C hC
    have hCcard : C.card = I.card := (Finset.mem_filter.mp hC).right
    rw [dite_eq_left hCcard, det_insert_last_basis_abs V g hlast J C hCcard]
    by_cases hlastC : Fin.last d' ∈ C
    · rw [ite_eq_left hlastC]
      by_cases hC'card : (initCols C).card = J.card
      · rw [dite_eq_left hC'card]
        exact Nat.mul_dvd_mul_left g (minorGcd_dvd_det πV' J (initCols C) hC'card)
      · rw [dite_eq_right hC'card, mul_zero]
        exact dvd_zero _
    · rw [ite_eq_right hlastC]
      exact dvd_zero _

private theorem sum_zonotopeEhrhartPoly_notMem_last {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ) :
    ∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => Fin.last m ∉ I),
      Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card =
    zonotopeEhrhartPoly (fun i => V i.castSucc) := by
  unfold zonotopeEhrhartPoly
  refine Finset.sum_bij (fun I _ => univ.filter fun i : Fin m => i.castSucc ∈ I) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro I₁ hI₁ I₂ hI₂ heq
    have hn1 : Fin.last m ∉ I₁ := (Finset.mem_filter.mp hI₁).right
    have hn2 : Fin.last m ∉ I₂ := (Finset.mem_filter.mp hI₂).right
    ext x
    refine Fin.lastCases ?_ ?_ x
    · simp [hn1, hn2]
    · intro i
      have := Finset.ext_iff.mp heq i
      simpa using this
  · intro J _
    refine ⟨J.map Fin.castSuccEmb, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_ne_last]⟩
    · ext i
      simp
  · intro I hI
    have hn : Fin.last m ∉ I := (Finset.mem_filter.mp hI).right
    let J := univ.filter fun i : Fin m => i.castSucc ∈ I
    have hIeq : I = J.map Fin.castSuccEmb := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · exact iff_of_false hn (by simp [Fin.castSucc_ne_last])
      · intro i
        simp [J]
    conv_lhs => rw [hIeq]
    rw [minorGcd_map_castSucc V J, Finset.card_map]

/-- Dropping a zero last generator leaves `zonotopeEhrhartPoly` unchanged. -/
theorem zonotopeEhrhartPoly_snoc_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) :
    zonotopeEhrhartPoly V = zonotopeEhrhartPoly (fun i => V i.castSucc) := by
  unfold zonotopeEhrhartPoly
  let P : Finset (Fin (m + 1)) → Prop := fun I => Fin.last m ∈ I
  rw [← Finset.sum_filter_add_sum_filter_not univ P]
  have h1 : ∑ I ∈ univ.filter P, Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [minorGcd_insert_last_zero V hzero I (Finset.mem_filter.mp hI).right]
    simp
  rw [h1, zero_add]
  exact sum_zonotopeEhrhartPoly_notMem_last V

/-- Deletion–contraction for `zonotopeEhrhartPoly` when the last generator is `g · e_{d'}`. -/
theorem zonotopeEhrhartPoly_snoc_last_basis {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    zonotopeEhrhartPoly V =
      zonotopeEhrhartPoly (fun i => V i.castSucc) +
        Polynomial.C (g : ℤ) * Polynomial.X *
          zonotopeEhrhartPoly (fun i j => V i.castSucc j.castSucc) := by
  unfold zonotopeEhrhartPoly
  let P : Finset (Fin (m + 1)) → Prop := fun I => Fin.last m ∉ I
  rw [← Finset.sum_filter_add_sum_filter_not univ P]
  congr 1
  · exact sum_zonotopeEhrhartPoly_notMem_last V
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun I _ => univ.filter fun i : Fin m => i.castSucc ∈ I) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro I₁ hI₁ I₂ hI₂ heq
      have hm1 : Fin.last m ∈ I₁ := not_not.mp (Finset.mem_filter.mp hI₁).right
      have hm2 : Fin.last m ∈ I₂ := not_not.mp (Finset.mem_filter.mp hI₂).right
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hm1, hm2]
      · intro i
        have := Finset.ext_iff.mp heq i
        simpa using this
    · intro J _
      refine ⟨insert (Fin.last m) (J.map Fin.castSuccEmb), ?_, ?_⟩
      · simp [P]
      · ext i
        simp
    · intro I hI
      have hm : Fin.last m ∈ I := not_not.mp (Finset.mem_filter.mp hI).right
      let J := univ.filter fun i : Fin m => i.castSucc ∈ I
      have hIeq : I = insert (Fin.last m) (J.map Fin.castSuccEmb) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hm]
        · intro i
          have hne : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          simp [J, hne]
      conv_lhs => rw [hIeq]
      rw [minorGcd_insert_last_basis V g hlast J,
        Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
      push_cast
      rw [map_mul, pow_succ]
      ring

end EhrhartDeletionContraction

/-! ### Rank Deletion–Contraction Formulas -/

section RankDeletionContraction

private theorem generatorRank_eq_finrank_span {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    generatorRank V =
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d) => (V i j : ℚ))) := by
  let rows : Fin m → Fin d → ℚ := fun i j => (V i j : ℚ)
  obtain ⟨_, hmax, I, hIli, hIcard⟩ := generatorRank_spec V
  have hle1 : generatorRank V ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range rows)) := by
    rw [← hIcard]
    have hsub : Submodule.span ℚ (Set.range fun i : I => rows i.val) ≤
        Submodule.span ℚ (Set.range rows) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    have hfr := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hIli, Fintype.card_coe] at hfr
  have hle2 : Module.finrank ℚ (Submodule.span ℚ (Set.range rows)) ≤ generatorRank V := by
    have hsub : Submodule.span ℚ (Set.range rows) ≤
        Submodule.span ℚ (Set.range fun i : I => rows i.val) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i₀, rfl⟩
      by_cases hi₀ : i₀ ∈ I
      · exact Submodule.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩
      · by_contra hnot
        have hli_ins : LinearIndependent ℚ (fun i : ↥(insert i₀ I) => rows i.val) := by
          have hnot' : rows i₀ ∉ Submodule.span ℚ (rows '' (I : Set (Fin m))) := by
            simpa [Set.image_eq_range] using hnot
          have h := LinearIndepOn.insert (v := rows) (s := (I : Set (Fin m))) hIli hnot'
          rwa [← Finset.coe_insert] at h
        have hle := hmax (insert i₀ I) hli_ins
        rw [Finset.card_insert_of_notMem hi₀, hIcard] at hle
        omega
    have hfr := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hIli, Fintype.card_coe, hIcard] at hfr
  exact le_antisymm hle1 hle2

/-- Dropping a zero last generator preserves `generatorRank`. -/
theorem generatorRank_snoc_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) :
    generatorRank V = generatorRank (fun i => V i.castSucc) := by
  rw [generatorRank_eq_finrank_span, generatorRank_eq_finrank_span]
  have hspan : Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin d) => (V i j : ℚ)) =
      Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d) => (V i.castSucc j : ℚ)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · have h0 : (fun j : Fin d => (V (Fin.last m) j : ℚ)) = 0 := by
          funext j
          simp [hzero]
        dsimp only
        rw [h0]
        exact Submodule.zero_mem _
      · intro i'
        exact Submodule.subset_span ⟨i', rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨i', rfl⟩
      exact ⟨i'.castSucc, rfl⟩
  rw [hspan]

private theorem span_snoc_last_basis_eq {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ) (hg : 0 < g)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin (d' + 1)) => (V i j : ℚ)) =
      Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V i.castSucc j : ℚ)) ⊔
        Submodule.span ℚ ({fun j : Fin (d' + 1) => if j = Fin.last d' then (1 : ℚ) else 0}) := by
  let eL : Fin (d' + 1) → ℚ := fun j => if j = Fin.last d' then 1 else 0
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i' => Submodule.mem_sup_left (Submodule.subset_span ⟨i', rfl⟩)) i
    apply Submodule.mem_sup_right
    have hvec : (fun j : Fin (d' + 1) => (V (Fin.last m) j : ℚ)) = (g : ℚ) • eL :=
      funext fun j => by
      simp only [hlast, eL, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    dsimp only
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine sup_le (Submodule.span_mono fun _ ⟨i', h⟩ => ⟨i'.castSucc, h⟩) (Submodule.span_le.mpr ?_)
    rintro _ rfl
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hvec : eL = ((g : ℚ)⁻¹) • (fun j : Fin (d' + 1) => (V (Fin.last m) j : ℚ)) :=
      funext fun j => by
        simp only [hlast, eL, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · simp only [Int.cast_natCast]
          exact (inv_mul_cancel₀ hgQ).symm
        · simp only [Int.cast_zero, mul_zero]
    change eL ∈ _
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩)

private theorem lastBasis_mem_span_iff {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ) :
    (fun j : Fin (d' + 1) => if j = Fin.last d' then (1 : ℚ) else 0) ∈
        Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V' i j : ℚ)) ↔
      ∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0 := by
  let eL : Fin (d' + 1) → ℚ := fun j => if j = Fin.last d' then 1 else 0
  let SV' := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V' i j : ℚ))
  constructor
  · intro hmem
    have hex : ∀ v ∈ SV', ∃ c : Fin m → ℚ, v = ∑ i : Fin m, c i • (fun j => (V' i j : ℚ)) := by
      intro v hv
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        refine ⟨fun k => if k = i then 1 else 0, funext fun j => ?_⟩
        simp [Finset.sum_apply, apply_ite (fun f : Fin (d' + 1) → ℚ => f j)]
      · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, funext fun j => ?_⟩
        simp [add_mul, Finset.sum_add_distrib]
      · rintro a _ _ ⟨c, rfl⟩
        refine ⟨a • c, funext fun j => ?_⟩
        simp [mul_assoc, Finset.mul_sum]
    obtain ⟨c, hc⟩ := hex eL hmem
    refine ⟨c, fun j => ?_, ?_⟩
    · have hj := congrFun hc.symm j.castSucc
      simpa [eL, (Fin.castSucc_lt_last j).ne] using hj
    · have hL := congrFun hc.symm (Fin.last d')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eL, ↓reduceIte] at hL
      rw [hL]
      exact one_ne_zero
  · rintro ⟨c, hc_proj, hc_last⟩
    let s := ∑ i, c i * (V' i (Fin.last d') : ℚ)
    have heL_comb : ∑ i : Fin m, (c i / s) • (fun j => (V' i j : ℚ)) = eL := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eL]
      refine Fin.lastCases ?_ ?_ j
      · simp only [↓reduceIte]
        have h1 : ∑ i : Fin m, c i / s * (V' i (Fin.last d') : ℚ) = s / s := by
          sum_ring [s]
        rw [h1, div_self hc_last]
      · intro j'
        simp only [(Fin.castSucc_lt_last j').ne, ↓reduceIte]
        have h1 : ∑ i : Fin m, c i / s * (V' i j'.castSucc : ℚ) =
            (∑ i : Fin m, c i * (V' i j'.castSucc : ℚ)) / s := by
          sum_ring
        rw [h1, hc_proj j', zero_div]
    change eL ∈ _
    rw [← heL_comb]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Rank deletion–contraction dichotomy when the last generator is `g · e_{d'}` (`g > 0`):
in the non-coloop case `rank V = rank V' = rank πV' + 1`, while in the coloop case
`rank V = rank V' + 1` and `rank V' = rank πV'`. -/
theorem generatorRank_snoc_last_basis_cases {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ) (hg : 0 < g)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    ((∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V i.castSucc j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V i.castSucc (Fin.last d') : ℚ) ≠ 0) →
      generatorRank V = generatorRank (fun i => V i.castSucc) ∧
        generatorRank (fun i => V i.castSucc) =
          generatorRank (fun i j => V i.castSucc j.castSucc) + 1) ∧
    ((¬ ∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V i.castSucc j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V i.castSucc (Fin.last d') : ℚ) ≠ 0) →
      generatorRank V = generatorRank (fun i => V i.castSucc) + 1 ∧
        generatorRank (fun i => V i.castSucc) =
          generatorRank (fun i j => V i.castSucc j.castSucc)) := by
  let V' : Fin m → Fin (d' + 1) → ℤ := fun i => V i.castSucc
  let πV' : Fin m → Fin d' → ℤ := fun i j => V' i j.castSucc
  let eL : Fin (d' + 1) → ℚ := fun j => if j = Fin.last d' then 1 else 0
  have heL_ne : eL ≠ 0 := fun h0 => by
    have hv := congrFun h0 (Fin.last d')
    simp [eL] at hv
  let SV := Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin (d' + 1)) => (V i j : ℚ))
  let SV' := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V' i j : ℚ))
  let Sπ := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d') => (πV' i j : ℚ))
  have hSV_eq : SV = SV' ⊔ Submodule.span ℚ {eL} := span_snoc_last_basis_eq V g hg hlast
  -- Apply rank-nullity to the coordinate projection `πLin : SV' →ₗ[ℚ] ℚ^{d'}`.
  let πLin : SV' →ₗ[ℚ] (Fin d' → ℚ) :=
    { toFun := fun v j => v.val j.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range πLin = Sπ := by
    apply le_antisymm
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      refine Submodule.span_induction (fun _ ⟨i, h⟩ => Submodule.subset_span ⟨i, h ▸ rfl⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
        (fun a _ _ => Submodule.smul_mem _ a) hv
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨fun j => (V' i j : ℚ), Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  have hker_char : ∀ v : SV', v ∈ LinearMap.ker πLin ↔ ∃ a : ℚ, v.val = a • eL := fun v => by
    simp only [LinearMap.mem_ker, πLin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h0
      refine ⟨v.val (Fin.last d'), funext fun j => Fin.lastCases (by simp [eL]) (fun j' => ?_) j⟩
      simp [eL, (Fin.castSucc_lt_last j').ne, congrFun h0 j']
    · rintro ⟨a, ha⟩
      funext j'
      have hj' := congrFun ha j'.castSucc
      simpa [eL, (Fin.castSucc_lt_last j').ne] using hj'
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker πLin
  rw [hrange] at hrank_nullity
  rw [generatorRank_eq_finrank_span V, generatorRank_eq_finrank_span V',
    generatorRank_eq_finrank_span πV']
  change ((_ → Module.finrank ℚ SV = Module.finrank ℚ SV' ∧
      Module.finrank ℚ SV' = Module.finrank ℚ Sπ + 1) ∧
    (_ → Module.finrank ℚ SV = Module.finrank ℚ SV' + 1 ∧
      Module.finrank ℚ SV' = Module.finrank ℚ Sπ))
  constructor
  · -- Non-coloop case: `eL ∈ SV'`, so `ker πLin = span {eL}` has dimension `1` and `SV = SV'`.
    intro hnc
    have heL_in : eL ∈ SV' := (lastBasis_mem_span_iff V').mpr hnc
    have hSV_eq' : SV = SV' := by
      rw [hSV_eq, sup_eq_left]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heL_in)
    have hker_eq : LinearMap.ker πLin = Submodule.span ℚ {⟨eL, heL_in⟩} := by
      ext v
      rw [hker_char, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha.symm⟩,
        fun ⟨a, ha⟩ => ⟨a, (congrArg Subtype.val ha).symm⟩⟩
    have hker_dim : Module.finrank ℚ (LinearMap.ker πLin) = 1 := by
      rw [hker_eq]
      exact finrank_span_singleton (fun h => heL_ne (congrArg Subtype.val h))
    rw [hker_dim] at hrank_nullity
    exact ⟨by rw [hSV_eq'], by omega⟩
  · -- Coloop case: `eL ∉ SV'`, so `ker πLin = ⊥` and `SV = SV' ⊕ span {eL}`.
    intro hcol
    have heL_notin : eL ∉ SV' := fun h => hcol ((lastBasis_mem_span_iff V').mp h)
    have hker_bot : LinearMap.ker πLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨a, ha⟩ := (hker_char v).mp hv
      have ha0 : a = 0 := by
        by_contra hne0
        apply heL_notin
        have hmem : a⁻¹ • v.val ∈ SV' := Submodule.smul_mem _ _ v.property
        rwa [ha, smul_smul, inv_mul_cancel₀ hne0, one_smul] at hmem
      apply Subtype.ext
      rw [ha, ha0, zero_smul]
      rfl
    rw [hker_bot, finrank_bot, add_zero] at hrank_nullity
    have hdisj : SV' ⊓ Submodule.span ℚ {eL} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv.right
      by_cases ha0 : a = 0
      · simp [ha0]
      · exfalso
        apply heL_notin
        have hmem : a⁻¹ • (a • eL) ∈ SV' := Submodule.smul_mem _ _ hv.left
        rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at hmem
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq SV' (Submodule.span ℚ {eL})
    rw [← hSV_eq, hdisj, finrank_bot, add_zero, finrank_span_singleton heL_ne] at hsup
    exact ⟨hsup, hrank_nullity.symm⟩

end RankDeletionContraction

end Cslib.Combinatorics.OrderedFieldConvexity
