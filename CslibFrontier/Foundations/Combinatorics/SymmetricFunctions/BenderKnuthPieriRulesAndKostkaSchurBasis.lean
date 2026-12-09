/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

/-!
# Bender–Knuth Involution, All-CommRing Pieri Rules, Kostka Numbers, and the Integral Schur Basis

Develops the strictly zero-`Real` and zero-`Complex` combinatorial module theory of Schur
polynomials over arbitrary commutative rings (including `ℤ`, `ZMod 1`, `ZMod 2`, and `ZMod 4`)
directly on Mathlib's `YoungDiagram`, `SemistandardYoungTableau`, `Nat.Partition`,
`MvPolynomial.hsymm`, `MvPolynomial.esymm`, and `MvPolynomial.symmetricSubalgebra`:

* **Bender–Knuth (1972) involution (`benderKnuthSwap`):** computable adjacent-letter involution
  on `SemistandardYoungTableau lam` preserving non-`{r, r + 1}` and vertically paired entries
  while swapping the multiplicities of `r` and `r + 1`, yielding `S_m`-symmetry
  (`isSymmetric_schurMvPoly`) and exact vanishing (`schurMvPoly_eq_zero_iff`) of `schurMvPoly`.
* **All-`CommRing` horizontal and vertical Pieri (1893) rules (`pieri_horizontal_schur`,
  `pieri_vertical_schur`):** bijective Schensted row-bumping proofs of
  `s_λ * h_d = ∑_{μ/λ horiz d-strip} s_μ` and `s_λ * e_d = ∑_{μ/λ vert d-strip} s_μ` against
  Mathlib's `MvPolynomial.hsymm` and `MvPolynomial.esymm`.
* **Kostka (1882) dominance unitriangularity and free `R`-module Schur basis (`kostkaNum`,
  `kostkaNum_self`, `dominatedBy_of_kostkaNum_ne_zero`, `schurBasisSymmetricSubalgebra`):**
  computable Kostka numbers `K_{λ, μ}`, unitriangularity `K_{λ, λ} = 1` and `K_{λ, μ} ≠ 0 → μ ⊴ λ`,
  and the free `R`-module basis `{s_λ : ℓ(λ) ≤ m}` of `MvPolynomial.symmetricSubalgebra (Fin m) R`.

Complements `CslibFrontier.Foundations.Combinatorics.LindstromGesselViennotAndJacobiTrudi`
(Lindström–Gessel–Viennot, Cauchy bialternant, and Jacobi–Trudi identities) and
`CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK` (Robinson–Schensted–Knuth and Cauchy
identities).
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PieriAndKostkaSchurBasis

open scoped BigOperators

universe u

namespace Internal

/-! ### Internal list-based implementation -/

/-- Canonical integer partition / Young diagram: weakly decreasing list of strictly positive row
lengths. -/
structure YoungShape where
  /-- Weakly decreasing list of strictly positive row lengths. -/
  parts : List ℕ
  /-- Row lengths are weakly decreasing. -/
  sorted : parts.Pairwise (fun a b => b ≤ a)
  /-- Every listed row has length at least `1`. -/
  pos : ∀ r ∈ parts, 1 ≤ r
  deriving DecidableEq

/-- The empty Young diagram `∅` of size `0`. -/
def emptyYoungShape : YoungShape :=
  { parts := [], sorted := List.Pairwise.nil, pos := fun _ h => nomatch h }

/-- Total number of boxes `|λ| = ∑_i λ_i` of `lam`. -/
def shapeSize (lam : YoungShape) : ℕ :=
  lam.parts.sum

/-- Row length `λ_i` (returning `0` for `i ≥ lam.parts.length`). -/
def shapePart (lam : YoungShape) (i : ℕ) : ℕ :=
  lam.parts.getD i 0

/-- Computable finset of `(row, col)` cells of `lam`. -/
def youngCells (lam : YoungShape) : Finset (ℕ × ℕ) :=
  (Finset.range lam.parts.length).biUnion fun i =>
    (Finset.range (shapePart lam i)).image fun j => (i, j)

/-- Computable finite type of boxes of `lam`. -/
abbrev YoungBox (lam : YoungShape) : Type :=
  { c : ℕ × ℕ // c ∈ youngCells lam }

private theorem shapePart_eq_zero_of_ge (lam : YoungShape) {i : ℕ} (hi : lam.parts.length ≤ i) :
    shapePart lam i = 0 := by
  simp only [shapePart, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem shapePart_pos_of_lt (lam : YoungShape) {i : ℕ} (hi : i < lam.parts.length) :
    1 ≤ shapePart lam i := by
  simp only [shapePart, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact lam.pos _ (List.getElem_mem hi)

private theorem shapePart_antitone (lam : YoungShape) {i j : ℕ} (hij : i ≤ j) :
    shapePart lam j ≤ shapePart lam i := by
  by_cases hj : j < lam.parts.length
  · have hi : i < lam.parts.length := lt_of_le_of_lt hij hj
    simp only [shapePart, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp lam.sorted i j hi hj hlt
  · rw [shapePart_eq_zero_of_ge lam (not_lt.mp hj)]
    exact Nat.zero_le _

private theorem mem_youngCells_iff (lam : YoungShape) (c : ℕ × ℕ) :
    c ∈ youngCells lam ↔ c.snd < shapePart lam c.fst := by
  simp only [youngCells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, _, j, hj, hEq⟩
    have h1 : i = c.fst := congrArg Prod.fst hEq
    have h2 : j = c.snd := congrArg Prod.snd hEq
    rw [← h1, ← h2]
    exact hj
  · intro hc
    have hlt : c.fst < lam.parts.length := by
      by_contra hge
      rw [shapePart_eq_zero_of_ge lam (not_lt.mp hge)] at hc
      omega
    exact ⟨c.fst, hlt, c.snd, hc, Prod.eta c⟩

private theorem youngShape_ext {lam mu : YoungShape}
    (h : ∀ i : ℕ, shapePart lam i = shapePart mu i) : lam = mu := by
  cases lam with
  | mk lp ls lpos =>
    cases mu with
    | mk mp ms mpos =>
      suffices hp : lp = mp by subst hp; rfl
      have hlen : lp.length = mp.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := h lp.length
          have hzero : shapePart ⟨lp, ls, lpos⟩ lp.length = 0 :=
            shapePart_eq_zero_of_ge ⟨lp, ls, lpos⟩ le_rfl
          have hpos : 1 ≤ shapePart ⟨mp, ms, mpos⟩ lp.length :=
            shapePart_pos_of_lt ⟨mp, ms, mpos⟩ hlt
          omega
        · have h1 := h mp.length
          have hzero : shapePart ⟨mp, ms, mpos⟩ mp.length = 0 :=
            shapePart_eq_zero_of_ge ⟨mp, ms, mpos⟩ le_rfl
          have hpos : 1 ≤ shapePart ⟨lp, ls, lpos⟩ mp.length :=
            shapePart_pos_of_lt ⟨lp, ls, lpos⟩ hgt
          omega
      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
      have hi := h i
      simp only [shapePart, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2, Option.getD_some] at hi
      exact hi

private theorem shapeSize_eq_sum_range (lam : YoungShape) {k : ℕ} (hk : lam.parts.length ≤ k) :
    shapeSize lam = ∑ i ∈ Finset.range k, shapePart lam i := by
  have hlen : shapeSize lam = ∑ i ∈ Finset.range lam.parts.length, shapePart lam i := by
    have haux : ∀ (l : List ℕ), l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
      intro l
      induction l with
      | nil => simp only [List.sum_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
      | cons a t ih =>
        rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [ih, add_comm]
    exact haux lam.parts
  rw [hlen]
  exact Finset.sum_subset (f := shapePart lam) (Finset.range_mono hk) fun i _ hi => by
    rw [Finset.mem_range] at hi
    exact shapePart_eq_zero_of_ge lam (not_lt.mp hi)

private theorem card_youngCells (lam : YoungShape) :
    (youngCells lam).card = shapeSize lam := by
  unfold youngCells
  rw [Finset.card_biUnion]
  · rw [shapeSize_eq_sum_range lam le_rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_image] at hc1 hc2
    obtain ⟨_, _, rfl⟩ := hc1
    obtain ⟨_, _, hEq⟩ := hc2
    exact hij (Prod.mk.inj hEq).1.symm

private def buildBoundedShapes : ℕ → ℕ → List YoungShape
  | 0, _ => [emptyYoungShape]
  | k + 1, bound =>
    (List.range (min (k + 1) bound)).flatMap fun d =>
      (buildBoundedShapes (k - d) (d + 1)).filterMap fun tail =>
        if h : ∀ x ∈ tail.parts, x ≤ d + 1 then
          some
            { parts := (d + 1) :: tail.parts
              sorted := List.pairwise_cons.mpr ⟨h, tail.sorted⟩
              pos := fun r hr => by
                rcases List.mem_cons.mp hr with rfl | ht
                · omega
                · exact tail.pos r ht }
        else none
termination_by budget _ => budget

/-- Computable finset of all `YoungShape`s of size `n`. -/
def youngShapesOfSize (n : ℕ) : Finset YoungShape :=
  (buildBoundedShapes n n).toFinset

/-- Exact membership specification for `youngShapesOfSize`. -/
theorem mem_youngShapesOfSize_iff (n : ℕ) (lam : YoungShape) :
    lam ∈ youngShapesOfSize n ↔ shapeSize lam = n := by
  have haux : ∀ (budget bound : ℕ) (mu : YoungShape),
      mu ∈ buildBoundedShapes budget bound ↔
        shapeSize mu = budget ∧ ∀ x ∈ mu.parts, x ≤ bound := by
    intro budget
    induction budget using Nat.strongRecOn with
    | ind budget ih =>
      intro bound mu
      cases budget with
      | zero =>
        simp only [buildBoundedShapes, List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨rfl, fun _ h => nomatch h⟩
        · rintro ⟨hsz, _⟩
          apply youngShape_ext
          intro i
          have h0 : mu.parts = [] := by
            cases hp : mu.parts with
            | nil => rfl
            | cons a t =>
              have ha := mu.pos a (hp ▸ List.mem_cons_self)
              simp only [shapeSize, hp, List.sum_cons] at hsz
              omega
          simp only [shapePart, h0, emptyYoungShape]
      | succ k =>
        simp only [buildBoundedShapes, List.mem_flatMap, List.mem_range, List.mem_filterMap]
        constructor
        · rintro ⟨d, hd, tail, htail, hsome⟩
          split_ifs at hsome with hle
          injection hsome with hmu
          subst hmu
          obtain ⟨htsz, _⟩ := (ih (k - d) (by omega) (d + 1) tail).mp htail
          refine ⟨?_, fun x hx => ?_⟩
          · simp only [shapeSize, List.sum_cons] at htsz ⊢
            omega
          · rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · exact le_trans (hle x hxt) (by omega)
        · rintro ⟨hsz, hbd⟩
          cases hp : mu.parts with
          | nil =>
            simp only [shapeSize, hp, List.sum_nil] at hsz
            omega
          | cons a t =>
            have ha1 : 1 ≤ a := mu.pos a (hp ▸ List.mem_cons_self)
            have hab : a ≤ bound := hbd a (hp ▸ List.mem_cons_self)
            have hpw := List.pairwise_cons.mp (hp ▸ mu.sorted)
            let tail : YoungShape :=
              ⟨t, hpw.2, fun r hr => mu.pos r (hp ▸ List.mem_cons_of_mem a hr)⟩
            have htsz : shapeSize tail = k - (a - 1) := by
              simp only [shapeSize, hp, List.sum_cons] at hsz
              simp only [shapeSize, tail]
              omega
            have ha_le_k : a ≤ k + 1 := by
              simp only [shapeSize, hp, List.sum_cons] at hsz; omega
            refine ⟨a - 1, lt_min (by omega) (by omega), tail, ?_, ?_⟩
            · exact (ih (k - (a - 1)) (by omega) (a - 1 + 1) tail).mpr
                ⟨htsz, fun x hx => by have := hpw.1 x hx; omega⟩
            · have hle : ∀ x ∈ tail.parts, x ≤ a - 1 + 1 := fun x hx => by
                have := hpw.1 x hx; omega
              split_ifs
              congr 1
              cases mu with
              | mk mp ms mpos =>
                cases hp
                have ha_eq : a - 1 + 1 = a := by omega
                simp only [ha_eq, tail]
  unfold youngShapesOfSize
  rw [List.mem_toFinset, haux]
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  have hle : x ≤ lam.parts.sum := List.le_sum_of_mem hx
  rw [← h]
  exact hle

/-- Semistandard Young tableau predicate (weakly increasing rows, strictly increasing columns)
with entries in `Fin m`. -/
def IsSemiStdYoungTab {lam : YoungShape} {m : ℕ} (T : YoungBox lam → Fin m) : Prop :=
  (∀ a b : YoungBox lam, a.val.fst = b.val.fst → a.val.snd ≤ b.val.snd → T a ≤ T b) ∧
    (∀ a b : YoungBox lam, a.val.fst < b.val.fst → a.val.snd = b.val.snd → T a < T b)

instance instDecidablePredIsSemiStdYoungTab {lam : YoungShape} {m : ℕ} :
    DecidablePred (@IsSemiStdYoungTab lam m) :=
  fun T => inferInstanceAs (Decidable (
    (∀ a b : YoungBox lam, a.val.fst = b.val.fst → a.val.snd ≤ b.val.snd → T a ≤ T b) ∧
      (∀ a b : YoungBox lam, a.val.fst < b.val.fst → a.val.snd = b.val.snd → T a < T b)))

/-- Computable finset of semistandard Young tableaux of shape `lam` with entries in `Fin m`. -/
def semiStdYoungTabFinset (lam : YoungShape) (m : ℕ) : Finset (YoungBox lam → Fin m) :=
  Finset.univ.filter IsSemiStdYoungTab

/-- Computable finite type of semistandard Young tableaux of shape `lam` in alphabet `Fin m`. -/
abbrev SemiStdYoungTab (lam : YoungShape) (m : ℕ) : Type :=
  { T : YoungBox lam → Fin m // T ∈ semiStdYoungTabFinset lam m }

/-- Combinatorial Schur polynomial `s_λ(X_0, …, X_{m-1})` over any commutative ring `R`. -/
noncomputable def schurMvPoly (R : Type u) [CommRing R] (m : ℕ) (lam : YoungShape) :
    MvPolynomial (Fin m) R :=
  ∑ T : SemiStdYoungTab lam m, ∏ c : YoungBox lam, MvPolynomial.X (T.val c)

/-- Complete homogeneous symmetric polynomial `h_d(X_0, …, X_{m-1})` over any commutative
ring `R`. -/
noncomputable def completeHomogMvPoly (R : Type u) [CommRing R] (m d : ℕ) :
    MvPolynomial (Fin m) R :=
  ∑ f ∈ (Finset.univ : Finset (Fin d → Fin m)).filter (fun f => ∀ a b : Fin d, a ≤ b → f a ≤ f b),
    ∏ r : Fin d, MvPolynomial.X (f r)

/-- Elementary symmetric polynomial `e_d(X_0, …, X_{m-1})` over any commutative ring `R`. -/
noncomputable def elemSymmMvPoly (R : Type u) [CommRing R] (m d : ℕ) :
    MvPolynomial (Fin m) R :=
  ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard d, ∏ i ∈ s, MvPolynomial.X i

/-! #### Private Bender–Knuth involution implementation -/

private theorem mem_semiStdYoungTabFinset_iff {lam : YoungShape} {m : ℕ}
    (T : YoungBox lam → Fin m) :
    T ∈ semiStdYoungTabFinset lam m ↔ IsSemiStdYoungTab T := by
  simp only [semiStdYoungTabFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private def bkIsPaired {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Bool :=
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  if T c = a then
    if hdown : (c.val.fst + 1, c.val.snd) ∈ youngCells lam then
      decide (T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ = b)
    else false
  else if T c = b then
    if 0 < c.val.fst then
      if hup : (c.val.fst - 1, c.val.snd) ∈ youngCells lam then
        decide (T ⟨(c.val.fst - 1, c.val.snd), hup⟩ = a)
      else false
    else false
  else false

private theorem bkIsPaired_a_iff {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hTa : T c = ⟨r, Nat.lt_of_succ_lt hr⟩) :
    bkIsPaired r hr T c = true ↔
      ∃ hd : (c.val.fst + 1, c.val.snd) ∈ youngCells lam,
        T ⟨(c.val.fst + 1, c.val.snd), hd⟩ = ⟨r + 1, hr⟩ := by
  unfold bkIsPaired
  simp only [hTa, ↓reduceIte]
  split_ifs with hd
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hd, h⟩, fun ⟨_, h⟩ => h⟩
  · exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd h hd⟩

private theorem bkIsPaired_b_iff {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hTb : T c = ⟨r + 1, hr⟩) :
    bkIsPaired r hr T c = true ↔
      0 < c.val.fst ∧ ∃ hu : (c.val.fst - 1, c.val.snd) ∈ youngCells lam,
        T ⟨(c.val.fst - 1, c.val.snd), hu⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := by
  have hne : (⟨r + 1, hr⟩ : Fin m) ≠ ⟨r, Nat.lt_of_succ_lt hr⟩ := by
    intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
  unfold bkIsPaired
  simp only [hTb, hne, ↓reduceIte]
  split_ifs with hpos hu
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hpos, hu, h⟩, fun ⟨_, _, h⟩ => h⟩
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => absurd h hu⟩
  · exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd h hpos⟩

private theorem bkIsPaired_eq_false_of_ne {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (h1 : T c ≠ ⟨r, Nat.lt_of_succ_lt hr⟩) (h2 : T c ≠ ⟨r + 1, hr⟩) :
    bkIsPaired r hr T c = false := by
  unfold bkIsPaired
  simp only [h1, h2, ↓reduceIte]

private def bkIsFreeA {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Bool :=
  decide (T c = ⟨r, Nat.lt_of_succ_lt hr⟩) && !bkIsPaired r hr T c

private def bkIsFreeB {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Bool :=
  decide (T c = ⟨r + 1, hr⟩) && !bkIsPaired r hr T c

private def bkRowFreeACols {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) : Finset ℕ :=
  (Finset.range (shapePart lam i)).filter fun j =>
    if h : (i, j) ∈ youngCells lam then bkIsFreeA r hr T ⟨(i, j), h⟩ else false

private def bkRowFreeBCols {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) : Finset ℕ :=
  (Finset.range (shapePart lam i)).filter fun j =>
    if h : (i, j) ∈ youngCells lam then bkIsFreeB r hr T ⟨(i, j), h⟩ else false

private def bkRowFreeCols {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) : Finset ℕ :=
  bkRowFreeACols r hr T i ∪ bkRowFreeBCols r hr T i

private def bkSwapFn {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) : Fin m :=
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  let i := c.val.fst
  let j := c.val.snd
  let freeA := bkRowFreeACols r hr T i
  let freeB := bkRowFreeBCols r hr T i
  let freeAll := freeA ∪ freeB
  if hj : j ∈ freeAll then
    let lo := freeAll.min' ⟨j, hj⟩
    if j < lo + freeB.card then a else b
  else T c

private theorem bk_mem_freeACols_iff {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i j : ℕ) :
    j ∈ bkRowFreeACols r hr T i ↔
      ∃ h : (i, j) ∈ youngCells lam,
        T ⟨(i, j), h⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ ∧
          bkIsPaired r hr T ⟨(i, j), h⟩ = false := by
  simp only [bkRowFreeACols, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hpred⟩
    have hcell : (i, j) ∈ youngCells lam := (mem_youngCells_iff lam (i, j)).mpr hj
    simp only [hcell, ↓reduceDIte, bkIsFreeA, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hpred
    exact ⟨hcell, hpred.1, hpred.2⟩
  · rintro ⟨hcell, hTa, hnp⟩
    refine ⟨(mem_youngCells_iff lam (i, j)).mp hcell, ?_⟩
    simp only [hcell, ↓reduceDIte, bkIsFreeA, hTa, hnp, decide_true, Bool.not_false, Bool.and_self]

private theorem bk_mem_freeBCols_iff {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i j : ℕ) :
    j ∈ bkRowFreeBCols r hr T i ↔
      ∃ h : (i, j) ∈ youngCells lam,
        T ⟨(i, j), h⟩ = ⟨r + 1, hr⟩ ∧
          bkIsPaired r hr T ⟨(i, j), h⟩ = false := by
  simp only [bkRowFreeBCols, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hpred⟩
    have hcell : (i, j) ∈ youngCells lam := (mem_youngCells_iff lam (i, j)).mpr hj
    simp only [hcell, ↓reduceDIte, bkIsFreeB, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hpred
    exact ⟨hcell, hpred.1, hpred.2⟩
  · rintro ⟨hcell, hTb, hnp⟩
    refine ⟨(mem_youngCells_iff lam (i, j)).mp hcell, ?_⟩
    simp only [hcell, ↓reduceDIte, bkIsFreeB, hTb, hnp, decide_true, Bool.not_false, Bool.and_self]

private theorem bk_freeA_lt_freeB {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T) (i j₁ j₂ : ℕ)
    (h1 : j₁ ∈ bkRowFreeACols r hr T i) (h2 : j₂ ∈ bkRowFreeBCols r hr T i) :
    j₁ < j₂ := by
  obtain ⟨hc1, hTa, _⟩ := (bk_mem_freeACols_iff r hr T i j₁).mp h1
  obtain ⟨hc2, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T i j₂).mp h2
  by_contra hge
  have hle : (T ⟨(i, j₂), hc2⟩).val ≤ (T ⟨(i, j₁), hc1⟩).val :=
    hT.1 ⟨(i, j₂), hc2⟩ ⟨(i, j₁), hc1⟩ rfl (by dsimp only; omega)
  rw [hTa, hTb] at hle
  dsimp only at hle
  omega

private theorem bk_freeA_disjoint_freeB {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (i : ℕ) :
    Disjoint (bkRowFreeACols r hr T i) (bkRowFreeBCols r hr T i) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  obtain ⟨hc1, hTa, _⟩ := (bk_mem_freeACols_iff r hr T i j).mp h1
  obtain ⟨hc2, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T i j).mp h2
  have hval : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m).val = (⟨r + 1, hr⟩ : Fin m).val :=
    congrArg Fin.val (hTa.symm.trans hTb)
  dsimp only at hval
  omega

private theorem bk_free_cell_info {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam) :
    c.val.snd ∈ bkRowFreeCols r hr T c.val.fst ↔
      (T c = ⟨r, Nat.lt_of_succ_lt hr⟩ ∨ T c = ⟨r + 1, hr⟩) ∧
        bkIsPaired r hr T c = false := by
  have hcEq : (⟨(c.val.fst, c.val.snd), c.prop⟩ : YoungBox lam) = c :=
    Subtype.ext (Prod.eta c.val)
  simp only [bkRowFreeCols, Finset.mem_union, bk_mem_freeACols_iff, bk_mem_freeBCols_iff]
  constructor
  · rintro (⟨_, hTa, hnp⟩ | ⟨_, hTb, hnp⟩)
    · rw [hcEq] at hTa hnp; exact ⟨Or.inl hTa, hnp⟩
    · rw [hcEq] at hTb hnp; exact ⟨Or.inr hTb, hnp⟩
  · rintro ⟨hTa | hTb, hnp⟩
    · left; exact ⟨c.prop, hcEq.symm ▸ hTa, hcEq.symm ▸ hnp⟩
    · right; exact ⟨c.prop, hcEq.symm ▸ hTb, hcEq.symm ▸ hnp⟩

private theorem bk_freeCols_interval {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T) (i j₁ j₂ j : ℕ)
    (h1 : j₁ ∈ bkRowFreeCols r hr T i) (h2 : j₂ ∈ bkRowFreeCols r hr T i)
    (hj1 : j₁ ≤ j) (hj2 : j ≤ j₂) :
    j ∈ bkRowFreeCols r hr T i := by
  have hc1_mem : (i, j₁) ∈ youngCells lam := by
    rcases Finset.mem_union.mp h1 with h | h
    · exact ((bk_mem_freeACols_iff r hr T i j₁).mp h).1
    · exact ((bk_mem_freeBCols_iff r hr T i j₁).mp h).1
  have hc2_mem : (i, j₂) ∈ youngCells lam := by
    rcases Finset.mem_union.mp h2 with h | h
    · exact ((bk_mem_freeACols_iff r hr T i j₂).mp h).1
    · exact ((bk_mem_freeBCols_iff r hr T i j₂).mp h).1
  have hcj : (i, j) ∈ youngCells lam := by
    rw [mem_youngCells_iff] at hc2_mem ⊢
    dsimp only at hc2_mem ⊢
    omega
  have hinfo1 := (bk_free_cell_info r hr T ⟨(i, j₁), hc1_mem⟩).mp h1
  have hinfo2 := (bk_free_cell_info r hr T ⟨(i, j₂), hc2_mem⟩).mp h2
  have hle1 : (T ⟨(i, j₁), hc1_mem⟩).val ≤ (T ⟨(i, j), hcj⟩).val :=
    hT.1 ⟨(i, j₁), hc1_mem⟩ ⟨(i, j), hcj⟩ rfl hj1
  have hle2 : (T ⟨(i, j), hcj⟩).val ≤ (T ⟨(i, j₂), hc2_mem⟩).val :=
    hT.1 ⟨(i, j), hcj⟩ ⟨(i, j₂), hc2_mem⟩ rfl hj2
  have hge : r ≤ (T ⟨(i, j), hcj⟩).val := by
    rcases hinfo1.1 with h | h <;> rw [h] at hle1 <;> dsimp only at hle1 <;> omega
  have hle : (T ⟨(i, j), hcj⟩).val ≤ r + 1 := by
    rcases hinfo2.1 with h | h <;> rw [h] at hle2 <;> dsimp only at hle2 <;> omega
  refine (bk_free_cell_info r hr T ⟨(i, j), hcj⟩).mpr ?_
  rcases Nat.eq_or_lt_of_le hge with hEqA | hgtA
  · have hTa : T ⟨(i, j), hcj⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext hEqA.symm
    refine ⟨Or.inl hTa, Bool.eq_false_iff.mpr fun hp => ?_⟩
    obtain ⟨hdown, hdownB⟩ := (bkIsPaired_a_iff r hr T ⟨(i, j), hcj⟩ hTa).mp hp
    have hTa1 : T ⟨(i, j₁), hc1_mem⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := by
      rcases hinfo1.1 with h | h
      · exact h
      · rw [h, hTa] at hle1; dsimp only at hle1; omega
    have hdown1 : (i + 1, j₁) ∈ youngCells lam := by
      rw [mem_youngCells_iff] at hdown ⊢; dsimp only at hdown ⊢; omega
    have hgt : (T ⟨(i, j₁), hc1_mem⟩).val < (T ⟨(i + 1, j₁), hdown1⟩).val :=
      hT.2 ⟨(i, j₁), hc1_mem⟩ ⟨(i + 1, j₁), hdown1⟩ (by dsimp only; omega) rfl
    have hle' : (T ⟨(i + 1, j₁), hdown1⟩).val ≤ (T ⟨(i + 1, j), hdown⟩).val :=
      hT.1 ⟨(i + 1, j₁), hdown1⟩ ⟨(i + 1, j), hdown⟩ rfl hj1
    rw [hTa1] at hgt; rw [hdownB] at hle'; dsimp only at hgt hle'
    have hEq1 : T ⟨(i + 1, j₁), hdown1⟩ = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
    have hp1 : bkIsPaired r hr T ⟨(i, j₁), hc1_mem⟩ = true :=
      (bkIsPaired_a_iff r hr T ⟨(i, j₁), hc1_mem⟩ hTa1).mpr ⟨hdown1, hEq1⟩
    rw [hinfo1.2] at hp1
    exact Bool.noConfusion hp1
  · have hTb : T ⟨(i, j), hcj⟩ = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
    refine ⟨Or.inr hTb, Bool.eq_false_iff.mpr fun hp => ?_⟩
    obtain ⟨hpos, hup, hupA⟩ := (bkIsPaired_b_iff r hr T ⟨(i, j), hcj⟩ hTb).mp hp
    dsimp only at hpos
    have hTb2 : T ⟨(i, j₂), hc2_mem⟩ = ⟨r + 1, hr⟩ := by
      rcases hinfo2.1 with h | h
      · rw [h, hTb] at hle2; dsimp only at hle2; omega
      · exact h
    have hup2 : (i - 1, j₂) ∈ youngCells lam := by
      rw [mem_youngCells_iff] at hc2_mem ⊢
      dsimp only at hc2_mem ⊢
      exact lt_of_lt_of_le hc2_mem (shapePart_antitone lam (by omega))
    have hle' : (T ⟨(i - 1, j), hup⟩).val ≤ (T ⟨(i - 1, j₂), hup2⟩).val :=
      hT.1 ⟨(i - 1, j), hup⟩ ⟨(i - 1, j₂), hup2⟩ rfl hj2
    have hlt' : (T ⟨(i - 1, j₂), hup2⟩).val < (T ⟨(i, j₂), hc2_mem⟩).val :=
      hT.2 ⟨(i - 1, j₂), hup2⟩ ⟨(i, j₂), hc2_mem⟩ (by dsimp only; omega) rfl
    rw [hupA] at hle'; rw [hTb2] at hlt'; dsimp only at hle' hlt'
    have hEq2 : T ⟨(i - 1, j₂), hup2⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by dsimp only; omega)
    have hp2 : bkIsPaired r hr T ⟨(i, j₂), hc2_mem⟩ = true :=
      (bkIsPaired_b_iff r hr T ⟨(i, j₂), hc2_mem⟩ hTb2).mpr ⟨hpos, hup2, hEq2⟩
    rw [hinfo2.2] at hp2
    exact Bool.noConfusion hp2

private theorem bk_freeCols_eq_Ico {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T) (i : ℕ)
    (hne : (bkRowFreeCols r hr T i).Nonempty) :
    let lo := (bkRowFreeCols r hr T i).min' hne
    ∀ j : ℕ, j ∈ bkRowFreeCols r hr T i ↔
      lo ≤ j ∧ j < lo + (bkRowFreeCols r hr T i).card := by
  intro lo
  let S := bkRowFreeCols r hr T i
  let hi := S.max' hne
  have hsub : S ⊆ Finset.Icc lo hi := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
  have hsup : Finset.Icc lo hi ⊆ S := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact bk_freeCols_interval r hr hT i lo hi j (Finset.min'_mem S hne) (Finset.max'_mem S hne)
      h1 h2
  have hEq : S = Finset.Icc lo hi := Finset.Subset.antisymm hsub hsup
  have hlo_le : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hne)
  intro j
  change j ∈ S ↔ lo ≤ j ∧ j < lo + S.card
  rw [hEq, Finset.mem_Icc, Nat.card_Icc]
  omega

private theorem bk_free_up_lt {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T)
    {i j : ℕ} (hj : j ∈ bkRowFreeCols r hr T i)
    (hpos : 0 < i) (hup : (i - 1, j) ∈ youngCells lam) :
    (T ⟨(i - 1, j), hup⟩).val < r := by
  rcases Finset.mem_union.mp hj with ha | hb
  · obtain ⟨hc, hTa, _⟩ := (bk_mem_freeACols_iff r hr T i j).mp ha
    have hlt : (T ⟨(i - 1, j), hup⟩).val < (T ⟨(i, j), hc⟩).val :=
      hT.2 ⟨(i - 1, j), hup⟩ ⟨(i, j), hc⟩ (by dsimp only; omega) rfl
    rw [hTa] at hlt; exact hlt
  · obtain ⟨hc, hTb, hnp⟩ := (bk_mem_freeBCols_iff r hr T i j).mp hb
    have hlt : (T ⟨(i - 1, j), hup⟩).val < (T ⟨(i, j), hc⟩).val :=
      hT.2 ⟨(i - 1, j), hup⟩ ⟨(i, j), hc⟩ (by dsimp only; omega) rfl
    rw [hTb] at hlt; dsimp only at hlt
    by_contra hge
    have hEq : T ⟨(i - 1, j), hup⟩ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by dsimp only; omega)
    have hp : bkIsPaired r hr T ⟨(i, j), hc⟩ = true :=
      (bkIsPaired_b_iff r hr T ⟨(i, j), hc⟩ hTb).mpr ⟨hpos, hup, hEq⟩
    rw [hnp] at hp
    exact Bool.noConfusion hp

private theorem bk_free_down_gt {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T)
    {i j : ℕ} (hj : j ∈ bkRowFreeCols r hr T i)
    (hdown : (i + 1, j) ∈ youngCells lam) :
    r + 1 < (T ⟨(i + 1, j), hdown⟩).val := by
  rcases Finset.mem_union.mp hj with ha | hb
  · obtain ⟨hc, hTa, hnp⟩ := (bk_mem_freeACols_iff r hr T i j).mp ha
    have hlt : (T ⟨(i, j), hc⟩).val < (T ⟨(i + 1, j), hdown⟩).val :=
      hT.2 ⟨(i, j), hc⟩ ⟨(i + 1, j), hdown⟩ (by dsimp only; omega) rfl
    rw [hTa] at hlt; dsimp only at hlt
    by_contra hle
    have hEq : T ⟨(i + 1, j), hdown⟩ = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
    have hp : bkIsPaired r hr T ⟨(i, j), hc⟩ = true :=
      (bkIsPaired_a_iff r hr T ⟨(i, j), hc⟩ hTa).mpr ⟨hdown, hEq⟩
    rw [hnp] at hp
    exact Bool.noConfusion hp
  · obtain ⟨hc, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T i j).mp hb
    have hlt : (T ⟨(i, j), hc⟩).val < (T ⟨(i + 1, j), hdown⟩).val :=
      hT.2 ⟨(i, j), hc⟩ ⟨(i + 1, j), hdown⟩ (by dsimp only; omega) rfl
    rw [hTb] at hlt; exact hlt

private theorem bkSwapFn_val_of_not_free {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hnot : c.val.snd ∉ bkRowFreeCols r hr T c.val.fst) :
    bkSwapFn r hr T c = T c := by
  unfold bkSwapFn
  simp only [bkRowFreeCols] at hnot
  simp only [hnot, ↓reduceDIte]

private theorem bkSwapFn_mem_ab_of_free {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    (T : YoungBox lam → Fin m) (c : YoungBox lam)
    (hfree : c.val.snd ∈ bkRowFreeCols r hr T c.val.fst) :
    bkSwapFn r hr T c = ⟨r, Nat.lt_of_succ_lt hr⟩ ∨ bkSwapFn r hr T c = ⟨r + 1, hr⟩ := by
  unfold bkSwapFn
  simp only [bkRowFreeCols] at hfree
  simp only [hfree, ↓reduceDIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bkSwapFn_isSemiStd {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T) :
    IsSemiStdYoungTab (bkSwapFn r hr T) := by
  have hab_le : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m) ≤ ⟨r + 1, hr⟩ := by
    change r ≤ r + 1; omega
  constructor
  · intro c₁ c₂ hrow hcol
    by_cases h1 : c₁.val.snd ∈ bkRowFreeCols r hr T c₁.val.fst <;>
      by_cases h2 : c₂.val.snd ∈ bkRowFreeCols r hr T c₂.val.fst
    · unfold bkSwapFn
      have h1' : c₁.val.snd ∈ bkRowFreeACols r hr T c₁.val.fst ∪ bkRowFreeBCols r hr T c₁.val.fst :=
        h1
      have h2' : c₂.val.snd ∈ bkRowFreeACols r hr T c₂.val.fst ∪ bkRowFreeBCols r hr T c₂.val.fst :=
        h2
      simp only [h1', h2', ↓reduceDIte]
      have hmin_eq :
          (bkRowFreeACols r hr T c₂.val.fst ∪
            bkRowFreeBCols r hr T c₂.val.fst).min' ⟨c₂.val.snd, h2'⟩ =
          (bkRowFreeACols r hr T c₁.val.fst ∪
            bkRowFreeBCols r hr T c₁.val.fst).min' ⟨c₁.val.snd, h1'⟩ := by
        congr 1; rw [hrow]
      have hcard_eq : (bkRowFreeBCols r hr T c₂.val.fst).card =
          (bkRowFreeBCols r hr T c₁.val.fst).card := by
        rw [hrow]
      rw [hmin_eq, hcard_eq]
      split_ifs with ha hb hb
      · exact le_rfl
      · exact hab_le
      · omega
      · exact le_rfl
    · rw [bkSwapFn_val_of_not_free r hr T c₂ h2]
      have hinfo1 := (bk_free_cell_info r hr T c₁).mp h1
      have hle12 : (T c₁).val ≤ (T c₂).val := hT.1 c₁ c₂ hrow hcol
      have hT1_ge : r ≤ (T c₁).val := by
        rcases hinfo1.1 with h | h
        · rw [h]
        · rw [h]; change r ≤ r + 1; omega
      have hT2_ge : r + 1 ≤ (T c₂).val := by
        by_contra hlt2
        have hT2_eqA : T c₂ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by dsimp only; omega)
        have hT1_eqA : T c₁ = ⟨r, Nat.lt_of_succ_lt hr⟩ := Fin.ext (by dsimp only; omega)
        have hp2 : bkIsPaired r hr T c₂ = true := by
          by_contra hnp2
          exact h2 ((bk_free_cell_info r hr T c₂).mpr ⟨Or.inl hT2_eqA, Bool.eq_false_iff.mpr hnp2⟩)
        obtain ⟨hdown2, hdownB⟩ := (bkIsPaired_a_iff r hr T c₂ hT2_eqA).mp hp2
        have hdown1 : (c₁.val.fst + 1, c₁.val.snd) ∈ youngCells lam := by
          rw [mem_youngCells_iff] at hdown2 ⊢; dsimp only at hdown2 ⊢; rw [hrow]; omega
        have hgt : (T c₁).val < (T ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩).val :=
          hT.2 c₁ ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ (by dsimp only; omega) rfl
        have hle' : (T ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩).val ≤
            (T ⟨(c₂.val.fst + 1, c₂.val.snd), hdown2⟩).val :=
          hT.1 ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩
            ⟨(c₂.val.fst + 1, c₂.val.snd), hdown2⟩ (by dsimp only; omega) hcol
        rw [hT1_eqA] at hgt; rw [hdownB] at hle'; dsimp only at hgt hle'
        have hp1 : bkIsPaired r hr T c₁ = true :=
          (bkIsPaired_a_iff r hr T c₁ hT1_eqA).mpr ⟨hdown1, Fin.ext (by dsimp only; omega)⟩
        rw [hinfo1.2] at hp1
        exact Bool.noConfusion hp1
      rcases bkSwapFn_mem_ab_of_free r hr T c₁ h1 with h | h
      · rw [h]; change r ≤ (T c₂).val; omega
      · rw [h]; exact hT2_ge
    · rw [bkSwapFn_val_of_not_free r hr T c₁ h1]
      have hinfo2 := (bk_free_cell_info r hr T c₂).mp h2
      have hle12 : (T c₁).val ≤ (T c₂).val := hT.1 c₁ c₂ hrow hcol
      have hT2_le : (T c₂).val ≤ r + 1 := by
        rcases hinfo2.1 with h | h
        · rw [h]; change r ≤ r + 1; omega
        · rw [h]
      have hT1_le : (T c₁).val ≤ r := by
        by_contra hgt1
        have hT1_eqB : T c₁ = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
        have hT2_eqB : T c₂ = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
        have hp1 : bkIsPaired r hr T c₁ = true := by
          by_contra hnp1
          exact h1 ((bk_free_cell_info r hr T c₁).mpr ⟨Or.inr hT1_eqB, Bool.eq_false_iff.mpr hnp1⟩)
        obtain ⟨hpos1, hup1, hupA⟩ := (bkIsPaired_b_iff r hr T c₁ hT1_eqB).mp hp1
        have hup2 : (c₂.val.fst - 1, c₂.val.snd) ∈ youngCells lam := by
          rw [mem_youngCells_iff]
          dsimp only
          exact lt_of_lt_of_le ((mem_youngCells_iff lam c₂.val).mp c₂.prop)
            (shapePart_antitone lam (by omega))
        have hle' : (T ⟨(c₁.val.fst - 1, c₁.val.snd), hup1⟩).val ≤
            (T ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩).val :=
          hT.1 ⟨(c₁.val.fst - 1, c₁.val.snd), hup1⟩
            ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ (by dsimp only; omega) hcol
        have hlt' : (T ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩).val < (T c₂).val :=
          hT.2 ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ c₂ (by dsimp only; omega) rfl
        rw [hupA] at hle'; rw [hT2_eqB] at hlt'; dsimp only at hle' hlt'
        have hp2 : bkIsPaired r hr T c₂ = true :=
          (bkIsPaired_b_iff r hr T c₂ hT2_eqB).mpr ⟨by omega, hup2, Fin.ext (by dsimp only; omega)⟩
        rw [hinfo2.2] at hp2
        exact Bool.noConfusion hp2
      rcases bkSwapFn_mem_ab_of_free r hr T c₂ h2 with h | h
      · rw [h]; exact hT1_le
      · rw [h]; change (T c₁).val ≤ r + 1; omega
    · rw [bkSwapFn_val_of_not_free r hr T c₁ h1, bkSwapFn_val_of_not_free r hr T c₂ h2]
      exact hT.1 c₁ c₂ hrow hcol
  · intro c₁ c₂ hrow hcol
    by_cases h1 : c₁.val.snd ∈ bkRowFreeCols r hr T c₁.val.fst
    · have hdown1 : (c₁.val.fst + 1, c₁.val.snd) ∈ youngCells lam := by
        rw [mem_youngCells_iff]
        have hc2 := (mem_youngCells_iff lam c₂.val).mp c₂.prop
        rw [← hcol] at hc2
        exact lt_of_lt_of_le hc2 (shapePart_antitone lam (by omega))
      have hgt1 := bk_free_down_gt r hr hT h1 hdown1
      have hT2_gt : r + 1 < (T c₂).val := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrow) with hEq | hlt
        · have hcEq : c₂ = ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ :=
            Subtype.ext (Prod.ext hEq.symm hcol.symm)
          rw [hcEq]; exact hgt1
        · have h2gt : (T ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩).val < (T c₂).val :=
            hT.2 ⟨(c₁.val.fst + 1, c₁.val.snd), hdown1⟩ c₂ hlt hcol
          omega
      have h2 : c₂.val.snd ∉ bkRowFreeCols r hr T c₂.val.fst := by
        intro hf2
        rcases ((bk_free_cell_info r hr T c₂).mp hf2).1 with h | h <;>
          rw [h] at hT2_gt <;> dsimp only at hT2_gt <;> omega
      rw [bkSwapFn_val_of_not_free r hr T c₂ h2]
      rcases bkSwapFn_mem_ab_of_free r hr T c₁ h1 with h | h
      · rw [h]; change r < (T c₂).val; omega
      · rw [h]; exact hT2_gt
    · by_cases h2 : c₂.val.snd ∈ bkRowFreeCols r hr T c₂.val.fst
      · have hpos2 : 0 < c₂.val.fst := by omega
        have hup2 : (c₂.val.fst - 1, c₂.val.snd) ∈ youngCells lam := by
          rw [mem_youngCells_iff]
          dsimp only
          exact lt_of_lt_of_le ((mem_youngCells_iff lam c₂.val).mp c₂.prop)
            (shapePart_antitone lam (by omega))
        have hlt2 := bk_free_up_lt r hr hT h2 hpos2 hup2
        have hT1_lt : (T c₁).val < r := by
          rcases eq_or_lt_of_le (show c₁.val.fst ≤ c₂.val.fst - 1 by omega) with hEq | hlt
          · have hcEq : c₁ = ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ :=
              Subtype.ext (Prod.ext hEq hcol)
            rw [hcEq]; exact hlt2
          · have h1lt : (T c₁).val < (T ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩).val :=
              hT.2 c₁ ⟨(c₂.val.fst - 1, c₂.val.snd), hup2⟩ hlt hcol
            omega
        rw [bkSwapFn_val_of_not_free r hr T c₁ h1]
        rcases bkSwapFn_mem_ab_of_free r hr T c₂ h2 with h | h
        · rw [h]; exact hT1_lt
        · rw [h]; change (T c₁).val < r + 1; omega
      · rw [bkSwapFn_val_of_not_free r hr T c₁ h1, bkSwapFn_val_of_not_free r hr T c₂ h2]
        exact hT.2 c₁ c₂ hrow hcol

private theorem bkSwapFn_paired_eq {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T) (c : YoungBox lam) :
    bkIsPaired r hr (bkSwapFn r hr T) c = bkIsPaired r hr T c := by
  by_cases hf : c.val.snd ∈ bkRowFreeCols r hr T c.val.fst
  · have horig : bkIsPaired r hr T c = false := ((bk_free_cell_info r hr T c).mp hf).2
    rw [horig, Bool.eq_false_iff]
    intro hp
    rcases bkSwapFn_mem_ab_of_free r hr T c hf with hA | hB
    · obtain ⟨hdown, hdownB⟩ := (bkIsPaired_a_iff r hr (bkSwapFn r hr T) c hA).mp hp
      have hgt := bk_free_down_gt r hr hT hf hdown
      have hnf_down : c.val.snd ∉ bkRowFreeCols r hr T (c.val.fst + 1) := by
        intro hfd
        rcases ((bk_free_cell_info r hr T ⟨(c.val.fst + 1, c.val.snd), hdown⟩).mp hfd).1 with
          h | h <;> rw [h] at hgt <;> dsimp only at hgt <;> omega
      rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ hnf_down] at hdownB
      rw [hdownB] at hgt; dsimp only at hgt; omega
    · obtain ⟨hpos, hup, hupA⟩ := (bkIsPaired_b_iff r hr (bkSwapFn r hr T) c hB).mp hp
      have hlt := bk_free_up_lt r hr hT hf hpos hup
      have hnf_up : c.val.snd ∉ bkRowFreeCols r hr T (c.val.fst - 1) := by
        intro hfu
        rcases ((bk_free_cell_info r hr T ⟨(c.val.fst - 1, c.val.snd), hup⟩).mp hfu).1 with
          h | h <;> rw [h] at hlt <;> dsimp only at hlt <;> omega
      rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst - 1, c.val.snd), hup⟩ hnf_up] at hupA
      rw [hupA] at hlt; dsimp only at hlt; omega
  · have hEqc : bkSwapFn r hr T c = T c := bkSwapFn_val_of_not_free r hr T c hf
    by_cases hA : T c = ⟨r, Nat.lt_of_succ_lt hr⟩
    · apply Bool.eq_iff_iff.mpr
      rw [bkIsPaired_a_iff r hr _ c (hEqc.trans hA), bkIsPaired_a_iff r hr _ c hA]
      have hnf_down : c.val.snd ∉ bkRowFreeCols r hr T (c.val.fst + 1) := by
        intro hfd
        have hup : (c.val.fst + 1 - 1, c.val.snd) ∈ youngCells lam := by
          simpa only [Nat.add_sub_cancel] using c.prop
        have hlt := bk_free_up_lt r hr hT hfd (Nat.succ_pos _) hup
        have hcEq : (⟨(c.val.fst + 1 - 1, c.val.snd), hup⟩ : YoungBox lam) = c :=
          Subtype.ext (Prod.ext (Nat.add_sub_cancel _ _) rfl)
        rw [hcEq, hA] at hlt; dsimp only at hlt; omega
      constructor <;> rintro ⟨hdown, hB⟩
      · rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ hnf_down] at hB
        exact ⟨hdown, hB⟩
      · refine ⟨hdown, ?_⟩
        rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst + 1, c.val.snd), hdown⟩ hnf_down]
        exact hB
    · by_cases hB : T c = ⟨r + 1, hr⟩
      · apply Bool.eq_iff_iff.mpr
        rw [bkIsPaired_b_iff r hr _ c (hEqc.trans hB), bkIsPaired_b_iff r hr _ c hB]
        have hnf_up : 0 < c.val.fst → c.val.snd ∉ bkRowFreeCols r hr T (c.val.fst - 1) := by
          intro hpos hfu
          have hdown : (c.val.fst - 1 + 1, c.val.snd) ∈ youngCells lam := by
            have hsub : c.val.fst - 1 + 1 = c.val.fst := by omega
            simpa only [hsub] using c.prop
          have hgt := bk_free_down_gt r hr hT hfu hdown
          have hcEq : (⟨(c.val.fst - 1 + 1, c.val.snd), hdown⟩ : YoungBox lam) = c :=
            Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
          rw [hcEq, hB] at hgt; dsimp only at hgt; omega
        constructor <;> rintro ⟨hpos, hup, hA'⟩
        · rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst - 1, c.val.snd), hup⟩
            (hnf_up hpos)] at hA'
          exact ⟨hpos, hup, hA'⟩
        · refine ⟨hpos, hup, ?_⟩
          rw [bkSwapFn_val_of_not_free r hr T ⟨(c.val.fst - 1, c.val.snd), hup⟩ (hnf_up hpos)]
          exact hA'
      · rw [bkIsPaired_eq_false_of_ne r hr _ c (hEqc.symm ▸ hA) (hEqc.symm ▸ hB),
          bkIsPaired_eq_false_of_ne r hr _ c hA hB]

private theorem bkSwapFn_freeCols_swap {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m)
    {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T) (i : ℕ) :
    bkRowFreeACols r hr (bkSwapFn r hr T) i ∪ bkRowFreeBCols r hr (bkSwapFn r hr T) i =
      bkRowFreeCols r hr T i ∧
    (bkRowFreeACols r hr (bkSwapFn r hr T) i).card = (bkRowFreeBCols r hr T i).card ∧
    (bkRowFreeBCols r hr (bkSwapFn r hr T) i).card = (bkRowFreeACols r hr T i).card := by
  have hunion : bkRowFreeACols r hr (bkSwapFn r hr T) i ∪ bkRowFreeBCols r hr (bkSwapFn r hr T) i =
      bkRowFreeCols r hr T i := by
    ext j
    by_cases hc : (i, j) ∈ youngCells lam
    · have h1 := bk_free_cell_info r hr (bkSwapFn r hr T) ⟨(i, j), hc⟩
      have h2 := bk_free_cell_info r hr T ⟨(i, j), hc⟩
      change j ∈ bkRowFreeCols r hr (bkSwapFn r hr T) i ↔ j ∈ bkRowFreeCols r hr T i
      dsimp only at h1 h2
      rw [h1, h2, bkSwapFn_paired_eq r hr hT]
      constructor
      · rintro ⟨hab, hnp⟩
        by_contra hnf
        have hnf' : j ∉ bkRowFreeCols r hr T i := fun hf => hnf (h2.mp hf)
        rw [bkSwapFn_val_of_not_free r hr T ⟨(i, j), hc⟩ hnf'] at hab
        exact hnf ⟨hab, hnp⟩
      · rintro ⟨hab, hnp⟩
        exact ⟨bkSwapFn_mem_ab_of_free r hr T ⟨(i, j), hc⟩ (h2.mpr ⟨hab, hnp⟩), hnp⟩
    · simp only [bkRowFreeCols, Finset.mem_union, bk_mem_freeACols_iff, bk_mem_freeBCols_iff]
      constructor <;> rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h hc
  have hcardA : (bkRowFreeACols r hr (bkSwapFn r hr T) i).card =
      (bkRowFreeBCols r hr T i).card := by
    by_cases hne : (bkRowFreeCols r hr T i).Nonempty
    · let lo := (bkRowFreeCols r hr T i).min' hne
      have hico := bk_freeCols_eq_Ico r hr hT i hne
      have hcard_tot : (bkRowFreeCols r hr T i).card =
          (bkRowFreeACols r hr T i).card + (bkRowFreeBCols r hr T i).card :=
        Finset.card_union_of_disjoint (bk_freeA_disjoint_freeB r hr T i)
      have hAeq : bkRowFreeACols r hr (bkSwapFn r hr T) i =
          Finset.Ico lo (lo + (bkRowFreeBCols r hr T i).card) := by
        ext j
        rw [bk_mem_freeACols_iff, Finset.mem_Ico]
        constructor
        · rintro ⟨hc, hTa, hnp⟩
          have hf : j ∈ bkRowFreeCols r hr T i :=
            hunion ▸ Finset.mem_union_left _
              ((bk_mem_freeACols_iff r hr (bkSwapFn r hr T) i j).mpr ⟨hc, hTa, hnp⟩)
          have hbounds := (hico j).mp hf
          refine ⟨hbounds.1, ?_⟩
          unfold bkSwapFn at hTa
          simp only [bkRowFreeCols] at hf
          simp only [hf, ↓reduceDIte] at hTa
          change (if j < lo + (bkRowFreeBCols r hr T i).card then _ else _) = _ at hTa
          by_contra hge
          simp only [hge, ↓reduceIte] at hTa
          have hval := congrArg Fin.val hTa
          dsimp only at hval
          omega
        · rintro ⟨h1, h2⟩
          have hf : j ∈ bkRowFreeCols r hr T i := (hico j).mpr ⟨h1, by omega⟩
          have hc : (i, j) ∈ youngCells lam := by
            rcases Finset.mem_union.mp hf with ha | hb
            · exact ((bk_mem_freeACols_iff r hr T i j).mp ha).1
            · exact ((bk_mem_freeBCols_iff r hr T i j).mp hb).1
          have hnp : bkIsPaired r hr (bkSwapFn r hr T) ⟨(i, j), hc⟩ = false := by
            rw [bkSwapFn_paired_eq r hr hT]
            exact ((bk_free_cell_info r hr T ⟨(i, j), hc⟩).mp hf).2
          refine ⟨hc, ?_, hnp⟩
          unfold bkSwapFn
          simp only [bkRowFreeCols] at hf
          simp only [hf, ↓reduceDIte]
          change (if j < lo + (bkRowFreeBCols r hr T i).card then _ else _) = _
          simp only [h2, ↓reduceIte]
      rw [hAeq, Nat.card_Ico]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hB0 : bkRowFreeBCols r hr T i = ∅ :=
        Finset.subset_empty.mp (hne ▸ Finset.subset_union_right)
      have hA0 : bkRowFreeACols r hr (bkSwapFn r hr T) i = ∅ :=
        Finset.subset_empty.mp (hne ▸ hunion ▸ Finset.subset_union_left)
      rw [hA0, hB0]
  have htot1 : (bkRowFreeACols r hr (bkSwapFn r hr T) i).card +
      (bkRowFreeBCols r hr (bkSwapFn r hr T) i).card = (bkRowFreeCols r hr T i).card := by
    rw [← Finset.card_union_of_disjoint (bk_freeA_disjoint_freeB r hr (bkSwapFn r hr T) i), hunion]
  have htot2 : (bkRowFreeACols r hr T i).card + (bkRowFreeBCols r hr T i).card =
      (bkRowFreeCols r hr T i).card :=
    (Finset.card_union_of_disjoint (bk_freeA_disjoint_freeB r hr T i)).symm
  exact ⟨hunion, hcardA, by omega⟩

/-- E. A. Bender and D. E. Knuth's (1972) computable adjacent-letter involution swapping the
multiplicities of `r` and `r + 1` in a semistandard Young tableau. -/
def benderKnuthSwap {lam : YoungShape} {m : ℕ} (r : ℕ) (hr : r + 1 < m) :
    SemiStdYoungTab lam m → SemiStdYoungTab lam m :=
  fun T =>
    ⟨bkSwapFn r hr T.val,
      (mem_semiStdYoungTabFinset_iff _).mpr
        (bkSwapFn_isSemiStd r hr ((mem_semiStdYoungTabFinset_iff _).mp T.prop))⟩

/-- Involution and exact weight-swapping specification for `benderKnuthSwap`. -/
theorem benderKnuthSwap_involutive_and_weight {lam : YoungShape} {m : ℕ} (r : ℕ)
    (hr : r + 1 < m) (T : SemiStdYoungTab lam m) :
    benderKnuthSwap r hr (benderKnuthSwap r hr T) = T ∧
      (Finset.univ.filter fun c : YoungBox lam =>
        (benderKnuthSwap r hr T).val c = ⟨r, Nat.lt_of_succ_lt hr⟩).card =
        (Finset.univ.filter fun c : YoungBox lam => T.val c = ⟨r + 1, hr⟩).card ∧
      (Finset.univ.filter fun c : YoungBox lam =>
        (benderKnuthSwap r hr T).val c = ⟨r + 1, hr⟩).card =
        (Finset.univ.filter fun c : YoungBox lam => T.val c = ⟨r, Nat.lt_of_succ_lt hr⟩).card ∧
      (∀ a : Fin m, a.val ≠ r → a.val ≠ r + 1 →
        (Finset.univ.filter fun c : YoungBox lam => (benderKnuthSwap r hr T).val c = a).card =
          (Finset.univ.filter fun c : YoungBox lam => T.val c = a).card) := by
  have hT : IsSemiStdYoungTab T.val := (mem_semiStdYoungTabFinset_iff _).mp T.prop
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  have hinv : benderKnuthSwap r hr (benderKnuthSwap r hr T) = T := by
    apply Subtype.ext
    funext c
    change bkSwapFn r hr (bkSwapFn r hr T.val) c = T.val c
    obtain ⟨hunion, _, hcardB⟩ := bkSwapFn_freeCols_swap r hr hT c.val.fst
    by_cases hf : c.val.snd ∈ bkRowFreeCols r hr T.val c.val.fst
    · have hf' : c.val.snd ∈ bkRowFreeCols r hr (bkSwapFn r hr T.val) c.val.fst := by
        rw [bkRowFreeCols, hunion]; exact hf
      let S := bkRowFreeCols r hr T.val c.val.fst
      let SA := bkRowFreeACols r hr T.val c.val.fst
      let lo := S.min' ⟨c.val.snd, hf⟩
      have hico := bk_freeCols_eq_Ico r hr hT c.val.fst ⟨c.val.snd, hf⟩
      have hSA_eq : SA = Finset.Ico lo (lo + SA.card) := by
        have hsub : SA ⊆ Finset.Ico lo (lo + SA.card) := by
          intro x hx
          have hxb := (hico x).mp (Finset.mem_union_left _ hx)
          refine Finset.mem_Ico.mpr ⟨hxb.1, ?_⟩
          have hdown : Finset.Ico lo (x + 1) ⊆ SA := by
            intro y hy
            have hyb := Finset.mem_Ico.mp hy
            have hyS : y ∈ S := (hico y).mpr ⟨hyb.1, by omega⟩
            rcases Finset.mem_union.mp hyS with hya | hyb'
            · exact hya
            · have hlt := bk_freeA_lt_freeB r hr hT c.val.fst x y hx hyb'
              omega
          have hcard := Finset.card_le_card hdown
          rw [Nat.card_Ico] at hcard
          omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico]; omega)
      have hf_u : c.val.snd ∈
          bkRowFreeACols r hr (bkSwapFn r hr T.val) c.val.fst ∪
            bkRowFreeBCols r hr (bkSwapFn r hr T.val) c.val.fst := hf'
      have hminEq : (bkRowFreeACols r hr (bkSwapFn r hr T.val) c.val.fst ∪
            bkRowFreeBCols r hr (bkSwapFn r hr T.val) c.val.fst).min' ⟨c.val.snd, hf_u⟩ = lo := by
        congr 1
      have hval2 : bkSwapFn r hr (bkSwapFn r hr T.val) c =
          if c.val.snd < lo + SA.card then a else b := by
        let U := bkSwapFn r hr T.val
        change bkSwapFn r hr U c = _
        unfold bkSwapFn
        have hf_u' : c.val.snd ∈
            bkRowFreeACols r hr U c.val.fst ∪ bkRowFreeBCols r hr U c.val.fst := hf_u
        simp only [hf_u', ↓reduceDIte]
        have hminEq' : (bkRowFreeACols r hr U c.val.fst ∪
            bkRowFreeBCols r hr U c.val.fst).min' ⟨c.val.snd, hf_u'⟩ = lo := hminEq
        have hcardB' : (bkRowFreeBCols r hr U c.val.fst).card = SA.card := hcardB
        rw [hminEq', hcardB']
      rw [hval2]
      split_ifs with hlt
      · have hcA : c.val.snd ∈ SA := by
          rw [hSA_eq, Finset.mem_Ico]
          exact ⟨((hico c.val.snd).mp hf).1, hlt⟩
        obtain ⟨hc, hTa, _⟩ := (bk_mem_freeACols_iff r hr T.val c.val.fst c.val.snd).mp hcA
        have hcEq : c = ⟨(c.val.fst, c.val.snd), hc⟩ := Subtype.ext (Prod.eta c.val).symm
        rw [hcEq, hTa]
      · have hcNotA : c.val.snd ∉ SA := by
          rw [hSA_eq, Finset.mem_Ico]; omega
        have hcB : c.val.snd ∈ bkRowFreeBCols r hr T.val c.val.fst :=
          (Finset.mem_union.mp hf).resolve_left hcNotA
        obtain ⟨hc, hTb, _⟩ := (bk_mem_freeBCols_iff r hr T.val c.val.fst c.val.snd).mp hcB
        have hcEq : c = ⟨(c.val.fst, c.val.snd), hc⟩ := Subtype.ext (Prod.eta c.val).symm
        rw [hcEq, hTb]
    · have hf' : c.val.snd ∉ bkRowFreeCols r hr (bkSwapFn r hr T.val) c.val.fst := by
        rw [bkRowFreeCols, hunion]; exact hf
      rw [bkSwapFn_val_of_not_free r hr _ c hf', bkSwapFn_val_of_not_free r hr _ c hf]
  have hpair_card_eq :
      (Finset.univ.filter fun c : YoungBox lam =>
        T.val c = a ∧ bkIsPaired r hr T.val c = true).card =
      (Finset.univ.filter fun c : YoungBox lam =>
        T.val c = b ∧ bkIsPaired r hr T.val c = true).card := by
    refine Finset.card_bij
      (fun c hc =>
        ⟨(c.val.fst + 1, c.val.snd), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact ((bkIsPaired_a_iff r hr T.val c hc.1).mp hc.2).1⟩)
      ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨hdown, hTb⟩ := (bkIsPaired_a_iff r hr T.val c hc.1).mp hc.2
      refine ⟨hTb, (bkIsPaired_b_iff r hr T.val ⟨(c.val.fst + 1, c.val.snd), hdown⟩ hTb).mpr ?_⟩
      have hup : (c.val.fst + 1 - 1, c.val.snd) ∈ youngCells lam := by
        simpa only [Nat.add_sub_cancel] using c.prop
      have hcEq : (⟨(c.val.fst + 1 - 1, c.val.snd), hup⟩ : YoungBox lam) = c :=
        Subtype.ext (Prod.ext (Nat.add_sub_cancel _ _) rfl)
      exact ⟨Nat.succ_pos _, hup, hcEq.symm ▸ hc.1⟩
    · intro c₁ _ c₂ _ hEq
      have hp : (c₁.val.fst + 1, c₁.val.snd) = (c₂.val.fst + 1, c₂.val.snd) :=
        congrArg Subtype.val hEq
      exact Subtype.ext (Prod.ext (Nat.succ.inj (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hpos, hup, hTa⟩ := (bkIsPaired_b_iff r hr T.val c hc.1).mp hc.2
      let c' : YoungBox lam := ⟨(c.val.fst - 1, c.val.snd), hup⟩
      have hc'down : (c'.val.fst + 1, c'.val.snd) ∈ youngCells lam := by
        have hsub : c.val.fst - 1 + 1 = c.val.fst := by omega
        simpa only [c', hsub] using c.prop
      have hc'Eq : (⟨(c'.val.fst + 1, c'.val.snd), hc'down⟩ : YoungBox lam) = c :=
        Subtype.ext (Prod.ext (by dsimp only [c']; omega) rfl)
      refine ⟨c', ?_, hc'Eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hTa, (bkIsPaired_a_iff r hr T.val c' hTa).mpr ⟨hc'down, hc'Eq.symm ▸ hc.1⟩⟩
  have hcount_split : ∀ (U : YoungBox lam → Fin m) (val : Fin m),
      (Finset.univ.filter fun c : YoungBox lam => U c = val).card =
        (Finset.univ.filter fun c : YoungBox lam =>
          U c = val ∧ bkIsPaired r hr U c = true).card +
        (Finset.univ.filter fun c : YoungBox lam =>
          U c = val ∧ bkIsPaired r hr U c = false).card := by
    intro U val
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h : bkIsPaired r hr U c = true
      · simp only [h, and_true, Bool.true_eq_false, and_false, or_false]
      · have hf' : bkIsPaired r hr U c = false := Bool.eq_false_iff.mpr h
        simp only [hf', Bool.false_eq_true, and_false, and_true, false_or]
    · rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hfree_sum : ∀ (U : YoungBox lam → Fin m) (val : Fin m)
      (cols : ℕ → Finset ℕ),
      (∀ i j, j ∈ cols i ↔
        ∃ h : (i, j) ∈ youngCells lam, U ⟨(i, j), h⟩ = val ∧
          bkIsPaired r hr U ⟨(i, j), h⟩ = false) →
      (Finset.univ.filter fun c : YoungBox lam =>
        U c = val ∧ bkIsPaired r hr U c = false).card =
      ∑ i ∈ Finset.range lam.parts.length, (cols i).card := by
    intro U val cols hcols
    have hbij : (Finset.univ.filter fun c : YoungBox lam =>
        U c = val ∧ bkIsPaired r hr U c = false).card =
      ((Finset.range lam.parts.length).biUnion fun i =>
        (cols i).image fun j => (i, j)).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hlt : c.val.fst < lam.parts.length := by
          by_contra hge
          have hcm := (mem_youngCells_iff lam c.val).mp c.prop
          rw [shapePart_eq_zero_of_ge lam (not_lt.mp hge)] at hcm
          omega
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨c.val.fst, hlt, c.val.snd,
          (hcols c.val.fst c.val.snd).mpr ⟨c.prop, hc.1, hc.2⟩, Prod.eta c.val⟩
      · intro c₁ _ c₂ _ hEq; exact Subtype.ext hEq
      · intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
        obtain ⟨i, _, j, hj, rfl⟩ := hp
        obtain ⟨hc, hUval, hnp⟩ := (hcols i j).mp hj
        exact ⟨⟨(i, j), hc⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hUval, hnp⟩, rfl⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, hEq⟩ := h2
      exact hne (Prod.mk.inj hEq).1.symm
  have hpaired_same : ∀ (val : Fin m),
      (Finset.univ.filter fun c : YoungBox lam =>
        bkSwapFn r hr T.val c = val ∧ bkIsPaired r hr (bkSwapFn r hr T.val) c = true) =
      (Finset.univ.filter fun c : YoungBox lam =>
        T.val c = val ∧ bkIsPaired r hr T.val c = true) := by
    intro val
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bkSwapFn_paired_eq r hr hT c]
    constructor <;> rintro ⟨h1, h2⟩
    · have hnf : c.val.snd ∉ bkRowFreeCols r hr T.val c.val.fst := fun hf =>
        Bool.noConfusion (h2.symm.trans ((bk_free_cell_info r hr T.val c).mp hf).2)
      rw [bkSwapFn_val_of_not_free r hr T.val c hnf] at h1
      exact ⟨h1, h2⟩
    · have hnf : c.val.snd ∉ bkRowFreeCols r hr T.val c.val.fst := fun hf =>
        Bool.noConfusion (h2.symm.trans ((bk_free_cell_info r hr T.val c).mp hf).2)
      rw [bkSwapFn_val_of_not_free r hr T.val c hnf]
      exact ⟨h1, h2⟩
  refine ⟨hinv, ?_, ?_, ?_⟩
  · change (Finset.univ.filter fun c : YoungBox lam => bkSwapFn r hr T.val c = a).card = _
    rw [hcount_split _ a, hcount_split _ b, hpaired_same a, hpair_card_eq,
      hfree_sum _ a _ (bk_mem_freeACols_iff r hr _),
      hfree_sum _ b _ (bk_mem_freeBCols_iff r hr _)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (bkSwapFn_freeCols_swap r hr hT i).2.1)
  · change (Finset.univ.filter fun c : YoungBox lam => bkSwapFn r hr T.val c = b).card = _
    rw [hcount_split _ b, hcount_split _ a, hpaired_same b, ← hpair_card_eq,
      hfree_sum _ b _ (bk_mem_freeBCols_iff r hr _),
      hfree_sum _ a _ (bk_mem_freeACols_iff r hr _)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (bkSwapFn_freeCols_swap r hr hT i).2.2)
  · intro x hxr hxrp
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change bkSwapFn r hr T.val c = x ↔ T.val c = x
    by_cases hf : c.val.snd ∈ bkRowFreeCols r hr T.val c.val.fst
    · constructor
      · intro h
        rcases bkSwapFn_mem_ab_of_free r hr T.val c hf with hA | hB
        · exact absurd (congrArg Fin.val (h.symm.trans hA)) hxr
        · exact absurd (congrArg Fin.val (h.symm.trans hB)) hxrp
      · intro h
        rcases ((bk_free_cell_info r hr T.val c).mp hf).1 with hA | hB
        · exact absurd (congrArg Fin.val (h.symm.trans hA)) hxr
        · exact absurd (congrArg Fin.val (h.symm.trans hB)) hxrp
    · rw [bkSwapFn_val_of_not_free r hr T.val c hf]

/-! #### `S_m`-symmetry and vanishing criterion for `schurMvPoly` -/

private theorem equivFunOnFinite_symm_apply {m : ℕ} (f : Fin m → ℕ) (a : Fin m) :
    (Finsupp.equivFunOnFinite.symm f) a = f a :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) a

private theorem prod_X_finset_eq_monomial {R : Type u} [CommRing R] {m : ℕ}
    {ι : Type*} (S : Finset ι) (T : ι → Fin m) :
    (∏ c ∈ S, (MvPolynomial.X (T c) : MvPolynomial (Fin m) R)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a : Fin m =>
          (S.filter fun c => T c = a).card) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin m => (0 : ℕ)) = 0 := by
      ext a; rfl
    rw [h0, MvPolynomial.monomial_zero']
    rfl
  | @insert c s hcs ih =>
    rw [Finset.prod_insert hcs, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
    ext a
    rw [Finsupp.add_apply, equivFunOnFinite_symm_apply, equivFunOnFinite_symm_apply,
      Finsupp.single_apply]
    by_cases hEq : T c = a
    · have hfilt : (insert c s).filter (fun x => T x = a) =
          insert c (s.filter (fun x => T x = a)) := by
        rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h => absurd hEq h]
      rw [hfilt, ite_eq_left_iff.mpr fun h => absurd hEq h,
        Finset.card_insert_of_notMem (by simp only [Finset.mem_filter]; exact fun h => hcs h.1)]
      omega
    · have hfilt : (insert c s).filter (fun x => T x = a) = s.filter (fun x => T x = a) := by
        rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h => absurd h hEq]
      rw [hfilt, ite_eq_right_iff.mpr fun h => absurd h hEq, zero_add]

private theorem prod_X_eq_monomial {R : Type u} [CommRing R] {m : ℕ} {lam : YoungShape}
    (T : YoungBox lam → Fin m) :
    (∏ c : YoungBox lam, (MvPolynomial.X (T c) : MvPolynomial (Fin m) R)) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a : Fin m =>
          (Finset.univ.filter fun c : YoungBox lam => T c = a).card) 1 :=
  prod_X_finset_eq_monomial Finset.univ T

private theorem rename_swap_adj_schurMvPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : YoungShape) (r : ℕ) (hr : r + 1 < m) :
    MvPolynomial.rename (Equiv.swap (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m) ⟨r + 1, hr⟩)
      (schurMvPoly R m lam) = schurMvPoly R m lam := by
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  unfold schurMvPoly
  rw [map_sum]
  refine Finset.sum_equiv
    { toFun := benderKnuthSwap r hr
      invFun := benderKnuthSwap r hr
      left_inv := fun T => (benderKnuthSwap_involutive_and_weight r hr T).1
      right_inv := fun T => (benderKnuthSwap_involutive_and_weight r hr T).1 }
    (fun _ => by simp only [Finset.mem_univ]) fun T _ => ?_
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  change (∏ c : YoungBox lam,
      (MvPolynomial.X (Equiv.swap a b (T.val c)) : MvPolynomial (Fin m) R)) =
    ∏ c : YoungBox lam, MvPolynomial.X ((benderKnuthSwap r hr T).val c)
  rw [prod_X_eq_monomial (fun c => Equiv.swap a b (T.val c)),
    prod_X_eq_monomial (benderKnuthSwap r hr T).val]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  ext x
  rw [equivFunOnFinite_symm_apply, equivFunOnFinite_symm_apply]
  obtain ⟨_, hwA, hwB, hwOther⟩ := benderKnuthSwap_involutive_and_weight r hr T
  have hfilter : (Finset.univ.filter fun c : YoungBox lam => Equiv.swap a b (T.val c) = x) =
      Finset.univ.filter fun c : YoungBox lam => T.val c = Equiv.swap a b x := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.swap a b).eq_symm_apply.symm
  rw [hfilter]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left]
    exact hwA.symm
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right]
      exact hwB.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact (hwOther x (fun h => hxa (Fin.ext h)) (fun h => hxb (Fin.ext h))).symm

private theorem rename_swap_schurMvPoly (R : Type u) [CommRing R] (m : ℕ) (lam : YoungShape) :
    ∀ (i j : Fin m),
      MvPolynomial.rename (Equiv.swap i j) (schurMvPoly R m lam) = schurMvPoly R m lam := by
  suffices hlt : ∀ d (i j : Fin m), j.val - i.val = d → i.val < j.val →
      MvPolynomial.rename (Equiv.swap i j) (schurMvPoly R m lam) = schurMvPoly R m lam by
    intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hlt (j.val - i.val) i j rfl h
    · have hEq : i = j := Fin.ext h
      subst hEq
      simp only [Equiv.swap_self, Equiv.coe_refl, MvPolynomial.rename_id]
      rfl
    · rw [Equiv.swap_comm]
      exact hlt (i.val - j.val) j i rfl h
  intro d
  induction d with
  | zero => intro i j hd hlt; omega
  | succ k ih =>
    intro i j hd hlt
    cases k with
    | zero =>
      have hlt_m : i.val + 1 < m := by have := j.isLt; omega
      have hjEq : j = ⟨i.val + 1, hlt_m⟩ := Fin.ext (by dsimp only; omega)
      rw [hjEq]
      exact rename_swap_adj_schurMvPoly R m lam i.val hlt_m
    | succ k' =>
      have him : i.val < m := i.isLt
      have hjm : j.val < m := j.isLt
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      have h1 : MvPolynomial.rename (Equiv.swap i prev) (schurMvPoly R m lam) =
          schurMvPoly R m lam :=
        ih i prev (by dsimp only [prev]; omega) (by dsimp only [prev]; omega)
      have h2 : MvPolynomial.rename (Equiv.swap prev j) (schurMvPoly R m lam) =
          schurMvPoly R m lam := by
        have hpm : prev.val + 1 < m := by dsimp only [prev]; omega
        have hjEq : j = ⟨prev.val + 1, hpm⟩ := Fin.ext (by dsimp only [prev]; omega)
        rw [hjEq]
        exact rename_swap_adj_schurMvPoly R m lam prev.val hpm
      have hcomp : (Equiv.swap i j : Fin m → Fin m) =
          (Equiv.swap prev j : Fin m → Fin m) ∘ (Equiv.swap i prev : Fin m → Fin m) ∘
            (Equiv.swap prev j : Fin m → Fin m) := by
        funext x
        dsimp only [Function.comp_apply]
        have hip : i ≠ prev := by
          intro h; have hv := congrArg Fin.val h; dsimp only [prev] at hv; omega
        have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; omega
        have hpj : prev ≠ j := by
          intro h; have hv := congrArg Fin.val h; dsimp only [prev] at hv; omega
        by_cases hxi : x = i
        · subst hxi
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hip hij,
            Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hxj : x = j
          · subst hxj
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hip hij]
          · by_cases hxp : x = prev
            · subst hxp
              rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hip) hpj, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hpj), Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj,
                Equiv.swap_apply_of_ne_of_ne hxp hxj,
                Equiv.swap_apply_of_ne_of_ne hxi hxp,
                Equiv.swap_apply_of_ne_of_ne hxp hxj]
      rw [hcomp, ← MvPolynomial.rename_rename, ← MvPolynomial.rename_rename, h2, h1, h2]

private theorem ssyt_row_le_val {lam : YoungShape} {m : ℕ} {T : YoungBox lam → Fin m}
    (hT : IsSemiStdYoungTab T) :
    ∀ c : YoungBox lam, c.val.fst ≤ (T c).val := by
  intro c
  rcases c with ⟨⟨i, j⟩, hc⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev : (k, j) ∈ youngCells lam := by
      rw [mem_youngCells_iff] at hc ⊢
      dsimp only at hc ⊢
      exact lt_of_lt_of_le hc (shapePart_antitone lam (by omega))
    have h1 := ih hprev
    have hlt : (T ⟨(k, j), hprev⟩).val < (T ⟨(k + 1, j), hc⟩).val :=
      hT.2 ⟨(k, j), hprev⟩ ⟨(k + 1, j), hc⟩ (by dsimp only; omega) rfl
    dsimp only at h1 ⊢
    omega

private theorem card_youngBox_row_eq {lam : YoungShape} (r : ℕ) :
    (Finset.univ.filter fun c : YoungBox lam => c.val.fst = r).card = shapePart lam r := by
  have hbij : (Finset.univ.filter fun c : YoungBox lam => c.val.fst = r).card =
      (Finset.range (shapePart lam r)).card := by
    refine Finset.card_bij (fun x _ => x.val.snd) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range, ← hx]
      exact (mem_youngCells_iff lam x.val).mp x.prop
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact Subtype.ext (Prod.ext (hx₁.trans hx₂.symm) hEq)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨(r, j), (mem_youngCells_iff lam (r, j)).mpr hj⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩
  rw [hbij, Finset.card_range]

private theorem ssyt_eq_canonical_of_weight {lam : YoungShape} {m : ℕ}
    (hlen : lam.parts.length ≤ m) {T : YoungBox lam → Fin m} (hT : IsSemiStdYoungTab T)
    (hwt : ∀ a : Fin m,
      (Finset.univ.filter fun c : YoungBox lam => T c = a).card = shapePart lam a.val) :
    ∀ c : YoungBox lam, (T c).val = c.val.fst := by
  have haux : ∀ k, ∀ c : YoungBox lam, c.val.fst < k → (T c).val = c.val.fst := by
    intro k
    induction k with
    | zero => intro _ hc; omega
    | succ r ih =>
      intro c hcr
      by_cases hlt : c.val.fst < r
      · exact ih c hlt
      · have hEqr : c.val.fst = r := by omega
        have hrm : r < m := by
          have hcm := (mem_youngCells_iff lam c.val).mp c.prop
          have hrlen : r < lam.parts.length := by
            by_contra hge
            rw [hEqr, shapePart_eq_zero_of_ge lam (not_lt.mp hge)] at hcm
            omega
          omega
        let S_val := Finset.univ.filter fun x : YoungBox lam => T x = ⟨r, hrm⟩
        let S_row := Finset.univ.filter fun x : YoungBox lam => x.val.fst = r
        have hsub : S_val ⊆ S_row := by
          intro x hx
          simp only [S_val, S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hge := ssyt_row_le_val hT x
          rw [hx] at hge; dsimp only at hge
          by_contra hne
          have hlt' : x.val.fst < r := by omega
          have hprev := ih x hlt'
          rw [hx] at hprev; dsimp only at hprev
          omega
        have hEq_set : S_val = S_row :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [card_youngBox_row_eq]; exact (hwt ⟨r, hrm⟩).ge)
        have hc_mem : c ∈ S_val := by
          rw [hEq_set]
          simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hEqr
        simp only [S_val, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
        rw [hc_mem, hEqr]
  intro c
  exact haux (c.val.fst + 1) c (Nat.lt_succ_self _)

private theorem canonical_ssyt_exists {lam : YoungShape} {m : ℕ} (hlen : lam.parts.length ≤ m) :
    ∃ T₀ : SemiStdYoungTab lam m,
      (∀ c : YoungBox lam, (T₀.val c).val = c.val.fst) ∧
      ∀ a : Fin m, (Finset.univ.filter fun c : YoungBox lam => T₀.val c = a).card =
        shapePart lam a.val := by
  have hcan_mem : ∀ c : YoungBox lam, c.val.fst < m := fun c => by
    have hcm := (mem_youngCells_iff lam c.val).mp c.prop
    have hlt : c.val.fst < lam.parts.length := by
      by_contra hge
      rw [shapePart_eq_zero_of_ge lam (not_lt.mp hge)] at hcm
      omega
    omega
  let T₀_fn : YoungBox lam → Fin m := fun c => ⟨c.val.fst, hcan_mem c⟩
  have hT₀ : IsSemiStdYoungTab T₀_fn :=
    ⟨fun _ _ hrow _ => le_of_eq (Fin.ext hrow), fun _ _ hrow _ => hrow⟩
  refine ⟨⟨T₀_fn, (mem_semiStdYoungTabFinset_iff _).mpr hT₀⟩, fun _ => rfl, fun a => ?_⟩
  have hEq_filt : (Finset.univ.filter fun c : YoungBox lam => T₀_fn c = a) =
      Finset.univ.filter fun c : YoungBox lam => c.val.fst = a.val := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T₀_fn, Fin.ext_iff]
  rw [hEq_filt, card_youngBox_row_eq]

/-- Direct combinatorial `S_m`-symmetry (from `benderKnuthSwap` on adjacent transpositions) and
exact vanishing criterion for `schurMvPoly R m lam`. -/
theorem schurMvPoly_rename_perm_and_eq_zero_iff (R : Type u) [CommRing R] (m : ℕ)
    (lam : YoungShape) :
    (∀ σ : Equiv.Perm (Fin m),
      MvPolynomial.rename σ (schurMvPoly R m lam) = schurMvPoly R m lam) ∧
      (Nontrivial R → (schurMvPoly R m lam = 0 ↔ m < lam.parts.length)) := by
  constructor
  · intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      change MvPolynomial.rename id (schurMvPoly R m lam) = schurMvPoly R m lam
      rw [MvPolynomial.rename_id]
      rfl
    | swap_mul τ x y hxy ih =>
      have hcomp : (⇑(Equiv.swap x y * τ) : Fin m → Fin m) = ⇑(Equiv.swap x y) ∘ ⇑τ := rfl
      rw [hcomp, ← MvPolynomial.rename_rename, ih, rename_swap_schurMvPoly]
  · intro hnt
    constructor
    · intro hzero
      by_contra hle
      have hlen : lam.parts.length ≤ m := not_lt.mp hle
      let w : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a : Fin m => shapePart lam a.val
      have hcoeff : (schurMvPoly R m lam).coeff w = (1 : R) := by
        unfold schurMvPoly
        rw [MvPolynomial.coeff_sum]
        obtain ⟨T₀, hT₀_val, hT₀_wt_fn⟩ := canonical_ssyt_exists hlen
        have hT₀_wt : (Finsupp.equivFunOnFinite.symm fun a : Fin m =>
            (Finset.univ.filter fun c : YoungBox lam => T₀.val c = a).card) = w := by
          ext a
          simp only [w, equivFunOnFinite_symm_apply]
          exact hT₀_wt_fn a
        rw [Finset.sum_eq_single T₀]
        · rw [prod_X_eq_monomial, hT₀_wt, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]
        · intro T _ hne
          rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hEq
          · exfalso
            apply hne
            apply Subtype.ext
            funext c
            have hwt : ∀ a : Fin m,
                (Finset.univ.filter fun x : YoungBox lam => T.val x = a).card =
                  shapePart lam a.val := fun a => by
              have ha := congrArg (fun d : Fin m →₀ ℕ => d a) hEq
              simp only [w, equivFunOnFinite_symm_apply] at ha
              exact ha
            exact Fin.ext ((ssyt_eq_canonical_of_weight hlen
              ((mem_semiStdYoungTabFinset_iff _).mp T.prop) hwt c).trans (hT₀_val c).symm)
          · rfl
        · intro hnot
          exact absurd (Finset.mem_univ T₀) hnot
      rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      exact zero_ne_one hcoeff
    · intro hlt
      unfold schurMvPoly
      refine Finset.sum_eq_zero fun T _ => ?_
      exfalso
      have hpos : 1 ≤ shapePart lam m := shapePart_pos_of_lt lam hlt
      have hcell : (m, 0) ∈ youngCells lam :=
        (mem_youngCells_iff lam (m, 0)).mpr (by dsimp only; omega)
      have hle := ssyt_row_le_val ((mem_semiStdYoungTabFinset_iff _).mp T.prop) ⟨(m, 0), hcell⟩
      dsimp only at hle
      have hlt' := (T.val ⟨(m, 0), hcell⟩).isLt
      omega

/-! ### 2. Pieri's (1893) horizontal and vertical rules, Kostka numbers, and free `R`-Schur basis -/

/-- Skew shape `μ / λ` is a horizontal `d`-strip (at most one box per column, `|μ| = |λ| + d`). -/
def IsHorizStrip (lam mu : YoungShape) (d : ℕ) : Prop :=
  (∀ i : ℕ, shapePart lam i ≤ shapePart mu i) ∧
    (∀ i : ℕ, shapePart mu (i + 1) ≤ shapePart lam i) ∧
    shapeSize mu = shapeSize lam + d

instance instDecidableIsHorizStrip (lam mu : YoungShape) (d : ℕ) :
    Decidable (IsHorizStrip lam mu d) :=
  let N := max lam.parts.length mu.parts.length
  decidable_of_iff
    ((∀ i : Fin N, shapePart lam i.val ≤ shapePart mu i.val) ∧
      (∀ i : Fin N, shapePart mu (i.val + 1) ≤ shapePart lam i.val) ∧
      shapeSize mu = shapeSize lam + d)
    (by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i => ?_, fun i => ?_, h3⟩
        · by_cases hi : i < N
          · exact h1 ⟨i, hi⟩
          · rw [shapePart_eq_zero_of_ge lam (by omega)]
            exact Nat.zero_le _
        · by_cases hi : i < N
          · exact h2 ⟨i, hi⟩
          · rw [shapePart_eq_zero_of_ge mu (by omega)]
            exact Nat.zero_le _
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun i => h1 i.val, fun i => h2 i.val, h3⟩)

/-- Skew shape `μ / λ` is a vertical `d`-strip (at most one box per row, `|μ| = |λ| + d`). -/
def IsVertStrip (lam mu : YoungShape) (d : ℕ) : Prop :=
  (∀ i : ℕ, shapePart lam i ≤ shapePart mu i ∧ shapePart mu i ≤ shapePart lam i + 1) ∧
    shapeSize mu = shapeSize lam + d

instance instDecidableIsVertStrip (lam mu : YoungShape) (d : ℕ) :
    Decidable (IsVertStrip lam mu d) :=
  let N := max lam.parts.length mu.parts.length
  decidable_of_iff
    ((∀ i : Fin N, shapePart lam i.val ≤ shapePart mu i.val ∧
        shapePart mu i.val ≤ shapePart lam i.val + 1) ∧
      shapeSize mu = shapeSize lam + d)
    (by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i => ?_, h2⟩
        by_cases hi : i < N
        · exact h1 ⟨i, hi⟩
        · rw [shapePart_eq_zero_of_ge lam (by omega), shapePart_eq_zero_of_ge mu (by omega)]
          omega
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => h1 i.val, h2⟩)

/-! #### Private Schensted row-bumping, reverse-bumping, and Pieri bijections -/

private def RowBelow {m : ℕ} (r₁ r₂ : List (Fin m)) : Prop :=
  r₂.length ≤ r₁.length ∧
    ∀ (j : ℕ) (h₂ : j < r₂.length) (h₁ : j < r₁.length), r₁[j] < r₂[j]

private def IsValidRows {m : ℕ} : List (List (Fin m)) → Prop
  | [] => True
  | [r] => 1 ≤ r.length ∧ r.Pairwise (· ≤ ·)
  | r₁ :: r₂ :: rest =>
    1 ≤ r₁.length ∧ r₁.Pairwise (· ≤ ·) ∧ RowBelow r₁ r₂ ∧ IsValidRows (r₂ :: rest)

private theorem isValidRows_cons_tail {m : ℕ} {r : List (Fin m)} {rest : List (List (Fin m))}
    (h : IsValidRows (r :: rest)) :
    1 ≤ r.length ∧ r.Pairwise (· ≤ ·) ∧ IsValidRows rest := by
  cases rest with
  | nil => exact ⟨h.1, h.2, trivial⟩
  | cons r₂ t => exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem isValidRows_cons_head_rowBelow {m : ℕ} {r₁ r₂ : List (Fin m)}
    {rest : List (List (Fin m))} (h : IsValidRows (r₁ :: r₂ :: rest)) :
    RowBelow r₁ r₂ :=
  h.2.2.1

private theorem isValidRows_lengths_pairwise {m : ℕ} :
    ∀ (rows : List (List (Fin m))), IsValidRows rows →
      (rows.map List.length).Pairwise (fun a b => b ≤ a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | r₁ :: r₂ :: rest, h => by
    have htail := isValidRows_lengths_pairwise (r₂ :: rest) h.2.2.2
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, htail⟩
    intro x hx
    rw [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact h.2.2.1.1
    · have h2 := (List.pairwise_cons.mp htail).1 x hmem
      exact le_trans h2 h.2.2.1.1

private theorem isValidRows_mem_pos_and_pw {m : ℕ} :
    ∀ {rows : List (List (Fin m))}, IsValidRows rows →
      ∀ r ∈ rows, 1 ≤ r.length ∧ r.Pairwise (· ≤ ·)
  | [], _, _, hr => nomatch hr
  | [r₀], h, r, hr => by
    rw [List.mem_singleton.mp hr]; exact h
  | r₁ :: r₂ :: rest, h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact ⟨h.1, h.2.1⟩
    · exact isValidRows_mem_pos_and_pw h.2.2.2 r hmem

private theorem isValidRows_col_lt {m : ℕ} :
    ∀ {rows : List (List (Fin m))}, IsValidRows rows →
      ∀ (i₁ i₂ j : ℕ) (h1 : i₁ < rows.length) (h2 : i₂ < rows.length),
        i₁ < i₂ → ∀ (hj₂ : j < rows[i₂].length) (hj₁ : j < rows[i₁].length),
          rows[i₁][j] < rows[i₂][j]
  | [], _, _, _, _, h1, _, _, _, _ => nomatch h1
  | [_], _, i₁, i₂, _, h1, h2, hlt, _, _ => by
    simp only [List.length_singleton] at h1 h2; omega
  | r₁ :: r₂ :: rest, h, i₁, i₂, j, h1, h2, hlt, hj₂, hj₁ => by
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          exact h.2.2.1.2 j hj₂ hj₁
        | succ k' =>
          have h2' : k' + 1 < (r₂ :: rest).length := by simp only [List.length_cons] at h2 ⊢; omega
          have hpw := isValidRows_lengths_pairwise (r₂ :: rest) h.2.2.2
          have hle_len : (r₂ :: rest)[k' + 1].length ≤ r₂.length := by
            have := List.pairwise_iff_getElem.mp hpw 0 (k' + 1)
              (by simp only [List.length_map, List.length_cons]; omega)
              (by simp only [List.length_map]; exact h2') (Nat.succ_pos k')
            simpa only [List.getElem_map, List.getElem_cons_zero] using this
          have hj_r2 : j < r₂.length := lt_of_lt_of_le hj₂ hle_len
          have hstep1 : r₁[j] < r₂[j] := h.2.2.1.2 j hj_r2 hj₁
          have hstep2 := isValidRows_col_lt h.2.2.2 0 (k' + 1) j (Nat.succ_pos _) h2'
            (Nat.succ_pos _) hj₂ hj_r2
          exact lt_trans hstep1 hstep2
    | succ k₁ =>
      cases i₂ with
      | zero => omega
      | succ k₂ =>
        exact isValidRows_col_lt h.2.2.2 k₁ k₂ j
          (by simp only [List.length_cons] at h1 ⊢; omega)
          (by simp only [List.length_cons] at h2 ⊢; omega) (by omega) hj₂ hj₁

private def rowsToShape {m : ℕ} (rows : List (List (Fin m))) (h : IsValidRows rows) :
    YoungShape where
  parts := rows.map List.length
  sorted := isValidRows_lengths_pairwise rows h
  pos := fun r hr => by
    rw [List.mem_map] at hr
    obtain ⟨row, hrow, rfl⟩ := hr
    exact (isValidRows_mem_pos_and_pw h row hrow).1

private theorem rowsToShape_parts {m : ℕ} (rows : List (List (Fin m))) (h : IsValidRows rows) :
    rows.map List.length = (rowsToShape rows h).parts := rfl

private def ssytToRows {lam : YoungShape} {m : ℕ} (T : SemiStdYoungTab lam m) :
    List (List (Fin m)) :=
  (List.finRange lam.parts.length).map fun i =>
    (List.finRange (shapePart lam i.val)).map fun j =>
      T.val ⟨(i.val, j.val), (mem_youngCells_iff lam (i.val, j.val)).mpr j.isLt⟩

private theorem ssytToRows_length {lam : YoungShape} {m : ℕ} (T : SemiStdYoungTab lam m) :
    (ssytToRows T).map List.length = lam.parts := by
  refine List.ext_getElem (by simp only [ssytToRows, List.length_map, List.length_finRange])
    fun i h1 h2 => ?_
  simp only [ssytToRows, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map,
    List.length_finRange, shapePart, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

private theorem ssytToRows_getElem {lam : YoungShape} {m : ℕ} (T : SemiStdYoungTab lam m)
    (i j : ℕ) (hi : i < (ssytToRows T).length) (hj : j < (ssytToRows T)[i].length) :
    (ssytToRows T)[i][j] =
      T.val ⟨(i, j), (mem_youngCells_iff lam (i, j)).mpr (by
        have hlen := congrArg (fun l : List ℕ => l.getD i 0) (ssytToRows_length T)
        simp only [shapePart]
        rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        exact hj)⟩ := by
  simp only [ssytToRows, List.getElem_map, List.getElem_finRange, Fin.val_cast]

private theorem ssytToRows_valid {lam : YoungShape} {m : ℕ} (T : SemiStdYoungTab lam m) :
    IsValidRows (ssytToRows T) := by
  have hT := (mem_semiStdYoungTabFinset_iff _).mp T.prop
  have haux : ∀ (rows : List (List (Fin m))),
      (rows.map List.length).Pairwise (fun a b => b ≤ a) →
      (∀ r ∈ rows, 1 ≤ r.length ∧ r.Pairwise (· ≤ ·)) →
      (∀ (i j : ℕ) (hi1 : i + 1 < rows.length) (hj : j < rows[i + 1].length)
          (hj0 : j < rows[i].length), rows[i][j] < rows[i + 1][j]) →
      IsValidRows rows := by
    intro rows
    induction rows with
    | nil => intro _ _ _; trivial
    | cons r₁ rest ih =>
      intro hpw hmem hcol
      cases rest with
      | nil => exact hmem r₁ List.mem_cons_self
      | cons r₂ t =>
        have h1 := hmem r₁ List.mem_cons_self
        have hlen12 : r₂.length ≤ r₁.length :=
          (List.pairwise_cons.mp hpw).1 r₂.length (List.mem_cons_self)
        refine ⟨h1.1, h1.2, ⟨hlen12, fun j h2 h1' =>
          hcol 0 j (by simp only [List.length_cons]; omega) h2 h1'⟩, ?_⟩
        exact ih (List.pairwise_cons.mp hpw).2
          (fun r hr => hmem r (List.mem_cons_of_mem r₁ hr))
          (fun i j hi1 hj hj0 => hcol (i + 1) j (by simp only [List.length_cons] at hi1 ⊢; omega)
            hj hj0)
  refine haux (ssytToRows T) (ssytToRows_length T ▸ lam.sorted) ?_ ?_
  · intro r hr
    simp only [ssytToRows, List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    refine ⟨by
        simp only [List.length_map, List.length_finRange]
        exact shapePart_pos_of_lt lam i.isLt, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_map, List.getElem_finRange]
    exact hT.1 _ _ rfl (le_of_lt hab)
  · intro i j hi1 hj hj0
    rw [ssytToRows_getElem T i j (Nat.lt_of_succ_lt hi1) hj0, ssytToRows_getElem T (i + 1) j hi1 hj]
    exact hT.2 _ _ (by dsimp only; omega) rfl

private theorem shapePart_eq_row_length {m : ℕ} {lam : YoungShape} {rows : List (List (Fin m))}
    (hshape : rows.map List.length = lam.parts) {i : ℕ} (hi : i < rows.length) :
    shapePart lam i = rows[i].length := by
  rw [shapePart, ← hshape, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private theorem youngBox_fst_lt_rows_length {m : ℕ} {lam : YoungShape}
    {rows : List (List (Fin m))} (hshape : rows.map List.length = lam.parts)
    (c : YoungBox lam) : c.val.fst < rows.length := by
  have hc := (mem_youngCells_iff lam c.val).mp c.prop
  rw [← List.length_map (f := List.length), hshape]
  by_contra hge
  rw [shapePart_eq_zero_of_ge lam (not_lt.mp hge)] at hc
  omega

private def rowsToSSYT {lam : YoungShape} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : IsValidRows rows) (hshape : rows.map List.length = lam.parts) :
    SemiStdYoungTab lam m :=
  let fn : YoungBox lam → Fin m := fun c =>
    have hi : c.val.fst < rows.length := youngBox_fst_lt_rows_length hshape c
    have hj : c.val.snd < rows[c.val.fst].length :=
      shapePart_eq_row_length hshape hi ▸ (mem_youngCells_iff lam c.val).mp c.prop
    rows[c.val.fst][c.val.snd]
  ⟨fn, (mem_semiStdYoungTabFinset_iff _).mpr ⟨fun a b hrow hcol => by
    dsimp only [fn]
    have hEq : a.val.fst = b.val.fst := hrow
    rcases eq_or_lt_of_le hcol with hcolEq | hcolLt
    · have hab : a = b := Subtype.ext (Prod.ext hEq hcolEq)
      subst hab; exact le_rfl
    · have hia : a.val.fst < rows.length := youngBox_fst_lt_rows_length hshape a
      have hib : b.val.fst < rows.length := youngBox_fst_lt_rows_length hshape b
      have hpw := (isValidRows_mem_pos_and_pw hvalid _ (List.getElem_mem hia)).2
      have hja : a.val.snd < rows[a.val.fst].length :=
        shapePart_eq_row_length hshape hia ▸ (mem_youngCells_iff lam a.val).mp a.prop
      have hjb : b.val.snd < rows[a.val.fst].length := by
        simp only [hEq]
        exact shapePart_eq_row_length hshape hib ▸ (mem_youngCells_iff lam b.val).mp b.prop
      have h1 := List.pairwise_iff_getElem.mp hpw a.val.snd b.val.snd hja hjb hcolLt
      convert h1 using 1
      simp only [hEq],
    fun a b hrow hcol => by
      dsimp only [fn]
      have hia : a.val.fst < rows.length := youngBox_fst_lt_rows_length hshape a
      have hib : b.val.fst < rows.length := youngBox_fst_lt_rows_length hshape b
      have hja : a.val.snd < rows[a.val.fst].length :=
        shapePart_eq_row_length hshape hia ▸ (mem_youngCells_iff lam a.val).mp a.prop
      have hjb : a.val.snd < rows[b.val.fst].length := by
        rw [hcol]
        exact shapePart_eq_row_length hshape hib ▸ (mem_youngCells_iff lam b.val).mp b.prop
      have h1 := isValidRows_col_lt hvalid a.val.fst b.val.fst a.val.snd hia hib hrow hjb hja
      convert h1 using 1
      simp only [hcol]⟩⟩

private theorem rowsToSSYT_ssytToRows {lam : YoungShape} {m : ℕ} (T : SemiStdYoungTab lam m) :
    rowsToSSYT (ssytToRows T) (ssytToRows_valid T) (ssytToRows_length T) = T := by
  apply Subtype.ext
  funext c
  dsimp only [rowsToSSYT]
  rw [ssytToRows_getElem]

private theorem ssytToRows_rowsToSSYT {lam : YoungShape} {m : ℕ} (rows : List (List (Fin m)))
    (hvalid : IsValidRows rows) (hshape : rows.map List.length = lam.parts) :
    ssytToRows (rowsToSSYT rows hvalid hshape) = rows := by
  have hlen : (ssytToRows (rowsToSSYT rows hvalid hshape)).length = rows.length := by
    simp only [ssytToRows, List.length_map, List.length_finRange, ← hshape]
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hrlen : (ssytToRows (rowsToSSYT rows hvalid hshape))[i].length = rows[i].length := by
    rw [← shapePart_eq_row_length (ssytToRows_length _) h1, shapePart_eq_row_length hshape h2]
  refine List.ext_getElem hrlen fun j hj1 hj2 => ?_
  rw [ssytToRows_getElem]
  rfl

private theorem ssyt_count_eq_flatten_count {lam : YoungShape} {m : ℕ}
    (T : SemiStdYoungTab lam m) (a : Fin m) :
    (Finset.univ.filter fun c : YoungBox lam => T.val c = a).card =
      (ssytToRows T).flatten.count a := by
  have haux : ∀ (rows : List (List (Fin m))),
      rows.flatten.count a = ∑ i ∈ Finset.range rows.length, (rows.getD i []).count a := by
    intro rows
    induction rows with
    | nil => simp only [List.flatten_nil, List.count_nil, List.length_nil, Finset.range_zero,
        Finset.sum_empty]
    | cons r t ih =>
      rw [List.flatten_cons, List.count_append, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      omega
  rw [haux]
  have hrow_card : ∀ i (hi : i < lam.parts.length),
      (Finset.univ.filter fun c : YoungBox lam => c.val.fst = i ∧ T.val c = a).card =
        ((ssytToRows T).getD i []).count a := by
    intro i hi
    have hi' : i < (ssytToRows T).length := by
      simp only [ssytToRows, List.length_map, List.length_finRange]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have hrow_eq : (ssytToRows T)[i] =
        (List.finRange (shapePart lam i)).map fun j =>
          T.val ⟨(i, j.val), (mem_youngCells_iff lam (i, j.val)).mpr j.isLt⟩ := by
      have hl : (ssytToRows T)[i].length =
          ((List.finRange (shapePart lam i)).map fun j =>
            T.val ⟨(i, j.val), (mem_youngCells_iff lam (i, j.val)).mpr j.isLt⟩).length := by
        rw [← shapePart_eq_row_length (ssytToRows_length T) hi', List.length_map,
          List.length_finRange]
      refine List.ext_getElem hl fun j hj1 hj2 => ?_
      rw [ssytToRows_getElem T i j hi' hj1]
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rw [hrow_eq, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    have hbij : (Finset.univ.filter fun c : YoungBox lam => c.val.fst = i ∧ T.val c = a).card =
        ((List.finRange (shapePart lam i)).filter fun j =>
          T.val ⟨(i, j.val), (mem_youngCells_iff lam (i, j.val)).mpr j.isLt⟩ == a).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      refine Finset.card_bij
        (fun c hc => ⟨c.val.snd, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [← hc.1]
          exact (mem_youngCells_iff lam c.val).mp c.prop⟩)
        ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        have hcEq : (⟨(i, c.val.snd),
            (mem_youngCells_iff lam (i, c.val.snd)).mpr (by
              rw [← hc.1]; exact (mem_youngCells_iff lam c.val).mp c.prop)⟩ : YoungBox lam) = c :=
          Subtype.ext (Prod.ext hc.1.symm rfl)
        simp only [hcEq, hc.2, beq_self_eq_true]
      · intro c₁ hc₁ c₂ hc₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        exact Subtype.ext (Prod.ext (hc₁.1.trans hc₂.1.symm) (congrArg Fin.val hEq))
      · intro j hj
        rw [List.mem_toFinset, List.mem_filter] at hj
        simp only [beq_iff_eq] at hj
        exact ⟨⟨(i, j.val), (mem_youngCells_iff lam (i, j.val)).mpr j.isLt⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj.2,
          Fin.ext rfl⟩
    simpa only [Function.comp_def] using hbij
  have hlen : (ssytToRows T).length = lam.parts.length := by
    simp only [ssytToRows, List.length_map, List.length_finRange]
  rw [hlen]
  have hpart : (Finset.univ.filter fun c : YoungBox lam => T.val c = a) =
      (Finset.range lam.parts.length).biUnion fun i =>
        Finset.univ.filter fun c : YoungBox lam => c.val.fst = i ∧ T.val c = a := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h
      have hlt : c.val.fst < lam.parts.length := by
        have hc := (mem_youngCells_iff lam c.val).mp c.prop
        by_contra hge; rw [shapePart_eq_zero_of_ge lam (not_lt.mp hge)] at hc; omega
      exact ⟨c.val.fst, hlt, rfl, h⟩
    · rintro ⟨_, _, _, h⟩; exact h
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i hi => hrow_card i (Finset.mem_range.mp hi)
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    exact hne (hc1.1.symm.trans hc2.1)

/-! ##### Single-row bump and unbump -/

private def pieriBumpRow {m : ℕ} (x : Fin m) :
    List (Fin m) → List (Fin m) × Option (Fin m) × ℕ
  | [] => ([x], none, 0)
  | y :: ys =>
    if x < y then
      (x :: ys, some y, 0)
    else
      (y :: (pieriBumpRow x ys).fst, (pieriBumpRow x ys).snd.fst,
        (pieriBumpRow x ys).snd.snd + 1)

private theorem pieriBumpRow_none_spec {m : ℕ} (x : Fin m) :
    ∀ (row : List (Fin m)),
      (pieriBumpRow x row).snd.fst = none →
      (pieriBumpRow x row).fst = row ++ [x] ∧
        (pieriBumpRow x row).snd.snd = row.length ∧
        ∀ u ∈ row, u ≤ x
  | [], _ => ⟨rfl, rfl, fun _ h => nomatch h⟩
  | y :: ys, h => by
    by_cases hxy : x < y
    · simp only [pieriBumpRow, hxy, ↓reduceIte] at h
      cases h
    · simp only [pieriBumpRow, hxy, ↓reduceIte] at h ⊢
      obtain ⟨h1, h2, h3⟩ := pieriBumpRow_none_spec x ys h
      refine ⟨by simp only [h1, List.cons_append], by simp only [h2, List.length_cons],
        fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact not_lt.mp hxy
      · exact h3 u hmem

private theorem pieriBumpRow_some_spec {m : ℕ} (x : Fin m) :
    ∀ (row : List (Fin m)) (b : Fin m),
      (pieriBumpRow x row).snd.fst = some b →
      let col := (pieriBumpRow x row).snd.snd
      let row' := (pieriBumpRow x row).fst
      ∃ (hc : col < row.length),
        row'.length = row.length ∧
        x < b ∧
        row[col]'hc = b ∧
        row' = row.set col x ∧
        ∀ (k : ℕ) (hk : k < col), row[k]'(lt_trans hk hc) ≤ x
  | [], _, h => by simp only [pieriBumpRow] at h; cases h
  | y :: ys, b, h => by
    by_cases hxy : x < y
    · simp only [pieriBumpRow, hxy, ↓reduceIte] at h ⊢
      injection h with hby
      subst hby
      exact ⟨Nat.succ_pos _, rfl, hxy, rfl, rfl, fun _ hk => nomatch hk⟩
    · simp only [pieriBumpRow, hxy, ↓reduceIte] at h ⊢
      obtain ⟨hc, hlen, hxb, hget, hset, hle⟩ := pieriBumpRow_some_spec x ys b h
      refine ⟨Nat.succ_lt_succ hc, by simp only [List.length_cons, hlen], hxb, hget,
        by simp only [List.set_cons_succ, hset], fun k hk => ?_⟩
      cases k with
      | zero => exact not_lt.mp hxy
      | succ k' => exact hle k' (Nat.lt_of_succ_lt_succ hk)

private theorem pieriBumpRow_pairwise {m : ℕ} (x : Fin m) {row : List (Fin m)}
    (hpw : row.Pairwise (· ≤ ·)) :
    (pieriBumpRow x row).fst.Pairwise (· ≤ ·) := by
  cases hopt : (pieriBumpRow x row).snd.fst with
  | none =>
    obtain ⟨h1, _, h3⟩ := pieriBumpRow_none_spec x row hopt
    rw [h1, List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact h3 a ha⟩
  | some b =>
    obtain ⟨hc, hlen, hxb, hget, hset, hle⟩ := pieriBumpRow_some_spec x row b hopt
    rw [hset, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_set] at hi hj
    rw [List.getElem_set, List.getElem_set]
    split_ifs with h1 h2 h2
    · omega
    · subst h1
      have hbj := List.pairwise_iff_getElem.mp hpw _ j hc hj hij
      rw [hget] at hbj
      exact le_trans (le_of_lt hxb) hbj
    · subst h2
      exact hle i hij
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hij

private theorem pieriBumpRow_count {m : ℕ} (x : Fin m) (row : List (Fin m)) (a : Fin m) :
    (pieriBumpRow x row).fst.count a +
      (match (pieriBumpRow x row).snd.fst with | none => 0 | some b => if b = a then 1 else 0) =
      row.count a + if x = a then 1 else 0 := by
  induction row with
  | nil =>
    simp only [pieriBumpRow, List.count_singleton, List.count_nil, beq_iff_eq, zero_add, add_zero]
  | cons y ys ih =>
    by_cases hxy : x < y
    · simp only [pieriBumpRow, hxy, ↓reduceIte, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
    · simp only [pieriBumpRow, hxy, ↓reduceIte, List.count_cons, beq_iff_eq]
      omega

private theorem pieriBumpRow_le_orig {m : ℕ} (x : Fin m) (row : List (Fin m))
    (j : ℕ) (hj : j < row.length) (hj' : j < (pieriBumpRow x row).fst.length) :
    (pieriBumpRow x row).fst[j]'hj' ≤ row[j]'hj := by
  cases hopt : (pieriBumpRow x row).snd.fst with
  | none =>
    obtain ⟨h1, _, _⟩ := pieriBumpRow_none_spec x row hopt
    simp only [h1, List.getElem_append_left hj, le_refl]
  | some b =>
    obtain ⟨hc, _, hxb, hget, hset, _⟩ := pieriBumpRow_some_spec x row b hopt
    simp only [hset, List.getElem_set]
    split_ifs with hEq
    · subst hEq; rw [hget]; exact le_of_lt hxb
    · exact le_rfl

private theorem pieriBumpRow_col_le_of_lt {m : ℕ} {x : Fin m} {row : List (Fin m)}
    {c : ℕ} (hc : c < row.length) (hxc : x < row[c]'hc) :
    (pieriBumpRow x row).snd.fst.isSome ∧ (pieriBumpRow x row).snd.snd ≤ c := by
  cases hopt : (pieriBumpRow x row).snd.fst with
  | none =>
    obtain ⟨_, _, hle⟩ := pieriBumpRow_none_spec x row hopt
    exact absurd hxc (not_lt.mpr (hle _ (List.getElem_mem hc)))
  | some b =>
    obtain ⟨hcol, _, _, _, _, hle⟩ := pieriBumpRow_some_spec x row b hopt
    refine ⟨rfl, ?_⟩
    by_contra hgt
    exact absurd hxc (not_lt.mpr (hle c (not_le.mp hgt)))

private theorem pieriBumpRow_col_le_length {m : ℕ} (x : Fin m) (row : List (Fin m)) :
    (pieriBumpRow x row).snd.snd ≤ row.length := by
  cases hopt : (pieriBumpRow x row).snd.fst with
  | none => exact le_of_eq (pieriBumpRow_none_spec x row hopt).2.1
  | some b => exact le_of_lt (pieriBumpRow_some_spec x row b hopt).1

private theorem pieriBumpRow_rowBelow_preserved {m : ℕ} (x : Fin m) {r₁ r₂ : List (Fin m)}
    (hbelow : RowBelow r₁ r₂) {b : Fin m}
    (hb : (pieriBumpRow x r₁).snd.fst = some b) :
    RowBelow (pieriBumpRow x r₁).fst (pieriBumpRow b r₂).fst ∧
      (pieriBumpRow b r₂).snd.snd ≤ (pieriBumpRow x r₁).snd.snd := by
  obtain ⟨hc1, hlen1, hxb, hget1, hset1, hle1⟩ := pieriBumpRow_some_spec x r₁ b hb
  have hc2_le : (pieriBumpRow b r₂).snd.snd ≤ (pieriBumpRow x r₁).snd.snd := by
    by_cases hlt : (pieriBumpRow x r₁).snd.snd < r₂.length
    · have hbr2 : b < r₂[(pieriBumpRow x r₁).snd.snd]'hlt := by
        rw [← hget1]; exact hbelow.2 _ hlt hc1
      exact (pieriBumpRow_col_le_of_lt hlt hbr2).2
    · exact le_trans (pieriBumpRow_col_le_length b r₂) (not_lt.mp hlt)
  refine ⟨⟨?_, ?_⟩, hc2_le⟩
  · cases hopt2 : (pieriBumpRow b r₂).snd.fst with
    | none =>
      obtain ⟨h2eq, h2col, _⟩ := pieriBumpRow_none_spec b r₂ hopt2
      rw [h2eq, List.length_append, List.length_singleton, hlen1]
      rw [h2col] at hc2_le
      omega
    | some b₂ =>
      obtain ⟨_, hlen2, _, _, _, _⟩ := pieriBumpRow_some_spec b r₂ b₂ hopt2
      rw [hlen2, hlen1]
      exact hbelow.1
  · intro j hj2 hj1
    cases hopt2 : (pieriBumpRow b r₂).snd.fst with
    | none =>
      obtain ⟨h2eq, h2col, _⟩ := pieriBumpRow_none_spec b r₂ hopt2
      simp only [h2eq] at hj2 ⊢
      by_cases hj : j < r₂.length
      · rw [List.getElem_append_left hj]
        exact lt_of_le_of_lt (pieriBumpRow_le_orig x r₁ j (lt_of_lt_of_le hj hbelow.1) hj1)
          (hbelow.2 j hj (lt_of_lt_of_le hj hbelow.1))
      · have hjEq : j = r₂.length := by rw [List.length_append, List.length_singleton] at hj2; omega
        subst hjEq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        simp only [hset1, List.getElem_set]
        split_ifs with hEq
        · exact hxb
        · rw [h2col] at hc2_le
          have hlt_c1 : r₂.length < (pieriBumpRow x r₁).snd.snd :=
            lt_of_le_of_ne hc2_le (Ne.symm hEq)
          exact lt_of_le_of_lt (hle1 r₂.length hlt_c1) hxb
    | some b₂ =>
      obtain ⟨hc2, hlen2, hbb2, _, hset2, _⟩ := pieriBumpRow_some_spec b r₂ b₂ hopt2
      simp only [hset2, List.getElem_set]
      split_ifs with hEq2
      · subst hEq2
        simp only [hset1, List.getElem_set]
        split_ifs with hEq1
        · exact hxb
        · have hlt_c1 : (pieriBumpRow b r₂).snd.snd < (pieriBumpRow x r₁).snd.snd :=
            lt_of_le_of_ne hc2_le (Ne.symm hEq1)
          exact lt_of_le_of_lt (hle1 _ hlt_c1) hxb
      · have hj_r2 : j < r₂.length := hlen2 ▸ hj2
        exact lt_of_le_of_lt (pieriBumpRow_le_orig x r₁ j (lt_of_lt_of_le hj_r2 hbelow.1) hj1)
          (hbelow.2 j hj_r2 (lt_of_lt_of_le hj_r2 hbelow.1))

/-! ##### Full tableau Schensted row insertion -/

private def pieriInsert {m : ℕ} :
    List (List (Fin m)) → Fin m → List (List (Fin m)) × (ℕ × ℕ)
  | [], x => ([[x]], (0, 0))
  | row :: rest, x =>
    match (pieriBumpRow x row).snd.fst with
    | none => ((pieriBumpRow x row).fst :: rest, (0, (pieriBumpRow x row).snd.snd))
    | some y =>
      ((pieriBumpRow x row).fst :: (pieriInsert rest y).fst,
        ((pieriInsert rest y).snd.fst + 1, (pieriInsert rest y).snd.snd))

private theorem pieriInsert_cons_none {m : ℕ} {row : List (Fin m)} {rest : List (List (Fin m))}
    {x : Fin m} (h : (pieriBumpRow x row).snd.fst = none) :
    pieriInsert (row :: rest) x =
      ((pieriBumpRow x row).fst :: rest, (0, (pieriBumpRow x row).snd.snd)) := by
  simp only [pieriInsert, h]

private theorem pieriInsert_cons_some {m : ℕ} {row : List (Fin m)} {rest : List (List (Fin m))}
    {x y : Fin m} (h : (pieriBumpRow x row).snd.fst = some y) :
    pieriInsert (row :: rest) x =
      ((pieriBumpRow x row).fst :: (pieriInsert rest y).fst,
        ((pieriInsert rest y).snd.fst + 1, (pieriInsert rest y).snd.snd)) := by
  simp only [pieriInsert, h]

private theorem pieriInsert_head_eq {m : ℕ} (row : List (Fin m)) (rest : List (List (Fin m)))
    (x : Fin m) :
    (pieriInsert (row :: rest) x).fst.headD [] = (pieriBumpRow x row).fst := by
  unfold pieriInsert
  cases (pieriBumpRow x row).snd.fst <;> rfl

private theorem pieriInsert_valid_and_col_le {m : ℕ} :
    ∀ (rows : List (List (Fin m))), IsValidRows rows → ∀ (x : Fin m),
      IsValidRows (pieriInsert rows x).fst ∧
        (pieriInsert rows x).fst.length ≥ 1 ∧
        (∀ hne : rows ≠ [], (pieriInsert rows x).snd.snd ≤
          (pieriBumpRow x (rows.head hne)).snd.snd)
  | [], _, x => ⟨⟨le_rfl, List.pairwise_singleton _ _⟩, le_rfl, fun h => absurd rfl h⟩
  | row :: rest, hvalid, x => by
    obtain ⟨hpos, hpw, hrest⟩ := isValidRows_cons_tail hvalid
    unfold pieriInsert
    cases hopt : (pieriBumpRow x row).snd.fst with
    | none =>
      dsimp only
      obtain ⟨h1, _, _⟩ := pieriBumpRow_none_spec x row hopt
      have hpw' := pieriBumpRow_pairwise x hpw
      have hpos' : 1 ≤ (pieriBumpRow x row).fst.length := by rw [h1, List.length_append]; omega
      refine ⟨?_, Nat.succ_pos _, fun _ => le_rfl⟩
      cases rest with
      | nil => exact ⟨hpos', hpw'⟩
      | cons r₂ t =>
        have hbel := isValidRows_cons_head_rowBelow hvalid
        have hbel1 := hbel.1
        refine ⟨hpos', hpw', ⟨by rw [h1, List.length_append]; omega, fun j hj2 hj1 => ?_⟩, hrest⟩
        have hj1' : j < row.length := lt_of_lt_of_le hj2 hbel.1
        simp only [h1, List.getElem_append_left hj1']
        exact hbel.2 j hj2 hj1'
    | some y =>
      dsimp only
      obtain ⟨hrec_v, hrec_len, hrec_col⟩ := pieriInsert_valid_and_col_le rest hrest y
      obtain ⟨hc1, hlen1, _, _, _, _⟩ := pieriBumpRow_some_spec x row y hopt
      have hpw' := pieriBumpRow_pairwise x hpw
      have hpos' : 1 ≤ (pieriBumpRow x row).fst.length := by rw [hlen1]; exact hpos
      cases rest with
      | nil =>
        simp only [pieriInsert]
        refine ⟨⟨hpos', hpw', ⟨hpos', fun j hj2 hj1 => ?_⟩,
          ⟨le_rfl, List.pairwise_singleton _ _⟩⟩, Nat.succ_pos _, fun _ => Nat.zero_le _⟩
        have hj0 : j = 0 := by simp only [List.length_singleton] at hj2; omega
        subst hj0
        simp only [List.getElem_cons_zero]
        obtain ⟨_, _, hxy, _, hset, hle⟩ := pieriBumpRow_some_spec x row y hopt
        simp only [hset, List.getElem_set]
        split_ifs with h0
        · exact hxy
        · exact lt_of_le_of_lt (hle 0 (Nat.pos_of_ne_zero h0)) hxy
      | cons r₂ t =>
        have hbel := isValidRows_cons_head_rowBelow hvalid
        obtain ⟨hbel', hc2_le⟩ := pieriBumpRow_rowBelow_preserved x hbel hopt
        have hne_rec : (pieriInsert (r₂ :: t) y).fst ≠ [] := List.ne_nil_of_length_pos hrec_len
        cases hrec : (pieriInsert (r₂ :: t) y).fst with
        | nil => exact absurd hrec hne_rec
        | cons r₂' t' =>
          have hr2'_eq : r₂' = (pieriBumpRow y r₂).fst := by
            have := pieriInsert_head_eq r₂ t y
            rw [hrec] at this
            exact this
          have hcol_bound : (pieriInsert (r₂ :: t) y).snd.snd ≤ (pieriBumpRow x row).snd.snd :=
            le_trans (hrec_col (List.cons_ne_nil _ _)) hc2_le
          refine ⟨⟨hpos', hpw', hr2'_eq ▸ hbel', hrec ▸ hrec_v⟩, Nat.succ_pos _,
            fun _ => hcol_bound⟩

private theorem pieriInsert_shape_spec {m : ℕ} :
    ∀ (rows : List (List (Fin m))) (x : Fin m),
      let res := pieriInsert rows x
      res.snd.fst ≤ rows.length ∧
      res.snd.snd = (rows.getD res.snd.fst []).length ∧
      (res.fst.getD res.snd.fst []).length = (rows.getD res.snd.fst []).length + 1 ∧
      (∀ i : ℕ, i ≠ res.snd.fst → (res.fst.getD i []).length = (rows.getD i []).length) ∧
      (res.fst.length = if res.snd.fst = rows.length then rows.length + 1 else rows.length)
  | [], x => by
    refine ⟨le_rfl, rfl, rfl, fun i hi => ?_, rfl⟩
    cases i with
    | zero => exact absurd rfl hi
    | succ k => simp only [pieriInsert, List.getD_cons_succ, List.getD_nil]
  | row :: rest, x => by
    unfold pieriInsert
    cases hopt : (pieriBumpRow x row).snd.fst with
    | none =>
      dsimp only
      obtain ⟨h1, h2, _⟩ := pieriBumpRow_none_spec x row hopt
      refine ⟨Nat.zero_le _, h2, by simp only [List.getD_cons_zero, h1, List.length_append,
        List.length_singleton], fun i hi => ?_, ?_⟩
      · cases i with
        | zero => exact absurd rfl hi
        | succ k => simp only [List.getD_cons_succ]
      · have hne : (0 : ℕ) ≠ rest.length + 1 := by omega
        simp only [List.length_cons, hne, ↓reduceIte]
    | some y =>
      dsimp only
      obtain ⟨_, hlen1, _, _, _, _⟩ := pieriBumpRow_some_spec x row y hopt
      obtain ⟨h1, h2, h3, h4, h5⟩ := pieriInsert_shape_spec rest y
      refine ⟨Nat.succ_le_succ h1, h2, h3, fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simp only [List.getD_cons_zero, hlen1]
        | succ k =>
          simp only [List.getD_cons_succ]
          exact h4 k (fun h => hi (congrArg Nat.succ h))
      · simp only [List.length_cons, Nat.succ.injEq]
        rw [h5]
        split_ifs <;> rfl

private theorem pieriInsert_count {m : ℕ} :
    ∀ (rows : List (List (Fin m))) (x a : Fin m),
      (pieriInsert rows x).fst.flatten.count a = rows.flatten.count a + if x = a then 1 else 0
  | [], x, a => by
    simp only [pieriInsert, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.count_singleton, List.count_nil, beq_iff_eq, zero_add]
  | row :: rest, x, a => by
    have hbc := pieriBumpRow_count x row a
    unfold pieriInsert
    cases hopt : (pieriBumpRow x row).snd.fst with
    | none =>
      rw [hopt] at hbc
      dsimp only at hbc ⊢
      simp only [List.flatten_cons, List.count_append]
      omega
    | some y =>
      rw [hopt] at hbc
      dsimp only at hbc ⊢
      simp only [List.flatten_cons, List.count_append, pieriInsert_count rest y a]
      omega

/-! ##### Fulton's Horizontal and Vertical Row-Bumping Lemmas -/

private theorem pieriBumpRow_horiz_step {m : ℕ} {x y : Fin m} (hxy : x ≤ y)
    {row : List (Fin m)} (hpw : row.Pairwise (· ≤ ·)) :
    let b₁ := pieriBumpRow x row
    let b₂ := pieriBumpRow y b₁.fst
    match b₁.snd.fst with
    | none => b₂.snd.fst = none ∧ b₂.snd.snd = b₁.snd.snd + 1
    | some x' =>
      match b₂.snd.fst with
      | none => b₁.snd.snd < b₂.snd.snd
      | some y' => b₁.snd.snd < b₂.snd.snd ∧ x' ≤ y' := by
  dsimp only
  cases hopt1 : (pieriBumpRow x row).snd.fst with
  | none =>
    obtain ⟨h1eq, h1col, h1le⟩ := pieriBumpRow_none_spec x row hopt1
    have hno_gt : ∀ u ∈ (pieriBumpRow x row).fst, u ≤ y := by
      intro u hu
      rw [h1eq, List.mem_append, List.mem_singleton] at hu
      rcases hu with h | rfl
      · exact le_trans (h1le u h) hxy
      · exact hxy
    cases hopt2 : (pieriBumpRow y (pieriBumpRow x row).fst).snd.fst with
    | none =>
      obtain ⟨_, h2col, _⟩ := pieriBumpRow_none_spec y _ hopt2
      exact ⟨rfl, by rw [h2col, h1eq, List.length_append, List.length_singleton, h1col]⟩
    | some y' =>
      obtain ⟨hc2, _, hyy', hget2, _, _⟩ := pieriBumpRow_some_spec y _ y' hopt2
      have := hno_gt y' (hget2 ▸ List.getElem_mem hc2)
      exact absurd hyy' (not_lt.mpr this)
  | some x' =>
    obtain ⟨hc1, hlen1, _, hget1, hset1, hle1⟩ := pieriBumpRow_some_spec x row x' hopt1
    cases hopt2 : (pieriBumpRow y (pieriBumpRow x row).fst).snd.fst with
    | none =>
      obtain ⟨_, h2col, _⟩ := pieriBumpRow_none_spec y _ hopt2
      rw [h2col, hlen1]
      exact hc1
    | some y' =>
      obtain ⟨hc2, _, hyy', hget2, _, _⟩ := pieriBumpRow_some_spec y _ y' hopt2
      have hget_set : ∀ (j : ℕ) (hj : j < (pieriBumpRow x row).fst.length),
          (pieriBumpRow x row).fst[j]'hj =
            if (pieriBumpRow x row).snd.snd = j then x else row[j]'(hlen1 ▸ hj) := fun j hj => by
        simp only [hset1, List.getElem_set]
      have hlt :
          (pieriBumpRow x row).snd.snd < (pieriBumpRow y (pieriBumpRow x row).fst).snd.snd := by
        by_contra hle_col
        have hcol2_le : (pieriBumpRow y (pieriBumpRow x row).fst).snd.snd ≤
            (pieriBumpRow x row).snd.snd := not_lt.mp hle_col
        have hy'_le_x : y' ≤ x := by
          rw [← hget2, hget_set]
          split_ifs with hEq
          · exact le_rfl
          · exact hle1 _ (lt_of_le_of_ne hcol2_le (Ne.symm hEq))
        exact absurd (lt_of_le_of_lt hxy hyy') (not_lt.mpr hy'_le_x)
      refine ⟨hlt, ?_⟩
      rw [← hget2, hget_set]
      simp only [ne_of_lt hlt, ↓reduceIte]
      rw [← hget1]
      exact List.pairwise_iff_getElem.mp hpw _ _ hc1 (hlen1 ▸ hc2) hlt

private theorem pieriInsert_horiz_bumping {m : ℕ} :
    ∀ (rows : List (List (Fin m))), IsValidRows rows → ∀ {x y : Fin m}, x ≤ y →
      let r₁ := pieriInsert rows x
      let r₂ := pieriInsert r₁.fst y
      r₂.snd.fst ≤ r₁.snd.fst ∧ r₁.snd.snd < r₂.snd.snd
  | [], _, x, y, hxy => by
    simp only [pieriInsert, pieriBumpRow, not_lt.mpr hxy, ↓reduceIte]
    exact ⟨le_rfl, Nat.zero_lt_one⟩
  | row :: rest, hvalid, x, y, hxy => by
    obtain ⟨_, hpw, hrest⟩ := isValidRows_cons_tail hvalid
    have hstep := pieriBumpRow_horiz_step hxy hpw
    dsimp only at hstep ⊢
    cases hopt1 : (pieriBumpRow x row).snd.fst with
    | none =>
      rw [hopt1] at hstep
      dsimp only at hstep
      rw [pieriInsert_cons_none hopt1, pieriInsert_cons_none hstep.1]
      dsimp only
      exact ⟨le_rfl, by omega⟩
    | some x' =>
      rw [hopt1] at hstep
      dsimp only at hstep
      rw [pieriInsert_cons_some hopt1]
      cases hopt2 : (pieriBumpRow y (pieriBumpRow x row).fst).snd.fst with
      | none =>
        rw [hopt2] at hstep
        dsimp only at hstep
        rw [pieriInsert_cons_none hopt2]
        refine ⟨Nat.zero_le _, ?_⟩
        have hcol_le : (pieriInsert rest x').snd.snd ≤ (pieriBumpRow x row).snd.snd := by
          cases rest with
          | nil =>
            simp only [pieriInsert]
            exact Nat.zero_le _
          | cons r₂ t =>
            have hbel := isValidRows_cons_head_rowBelow hvalid
            have hc2 := (pieriBumpRow_rowBelow_preserved x hbel hopt1).2
            have hrec := (pieriInsert_valid_and_col_le (r₂ :: t) hrest x').2.2
              (List.cons_ne_nil _ _)
            exact le_trans hrec hc2
        exact lt_of_le_of_lt hcol_le hstep
      | some y' =>
        rw [hopt2] at hstep
        dsimp only at hstep
        rw [pieriInsert_cons_some hopt2]
        obtain ⟨hr, hc⟩ := pieriInsert_horiz_bumping rest hrest hstep.2
        exact ⟨Nat.succ_le_succ hr, hc⟩

private theorem pieriBumpRow_vert_step {m : ℕ} {x y : Fin m} (hyx : y < x)
    {row : List (Fin m)} :
    let b₁ := pieriBumpRow x row
    let b₂ := pieriBumpRow y b₁.fst
    ∃ y', b₂.snd.fst = some y' ∧ b₂.snd.snd ≤ b₁.snd.snd ∧
      match b₁.snd.fst with
      | none => y' ≤ x
      | some x' => y' < x' := by
  dsimp only
  cases hopt1 : (pieriBumpRow x row).snd.fst with
  | none =>
    obtain ⟨h1eq, h1col, h1le⟩ := pieriBumpRow_none_spec x row hopt1
    have hc1 : (pieriBumpRow x row).snd.snd < (pieriBumpRow x row).fst.length := by
      rw [h1eq, List.length_append, List.length_singleton, h1col]; omega
    have hget1 : (pieriBumpRow x row).fst[(pieriBumpRow x row).snd.snd]'hc1 = x := by
      simp only [h1eq, h1col, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero]
    have hlt1 : y < (pieriBumpRow x row).fst[(pieriBumpRow x row).snd.snd]'hc1 := by
      rw [hget1]; exact hyx
    obtain ⟨hsome, hle⟩ := pieriBumpRow_col_le_of_lt hc1 hlt1
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hc2, _, _, hget2, _, _⟩ := pieriBumpRow_some_spec y _ y' hy'
    refine ⟨y', hy', hle, ?_⟩
    rw [← hget2]
    have hmem : (pieriBumpRow x row).fst[(pieriBumpRow y (pieriBumpRow x row).fst).snd.snd]'hc2 ∈
        row ++ [x] := h1eq ▸ List.getElem_mem hc2
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h1le _ h
    · rw [h]
  | some x' =>
    obtain ⟨hc1, hlen1, hxx', _, hset1, hle1⟩ := pieriBumpRow_some_spec x row x' hopt1
    have hc1' : (pieriBumpRow x row).snd.snd < (pieriBumpRow x row).fst.length := hlen1 ▸ hc1
    have hget1' : (pieriBumpRow x row).fst[(pieriBumpRow x row).snd.snd]'hc1' = x := by
      simp only [hset1, List.getElem_set_self]
    obtain ⟨hsome, hle⟩ := pieriBumpRow_col_le_of_lt hc1' (hget1'.symm ▸ hyx)
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hc2, _, _, hget2, _, _⟩ := pieriBumpRow_some_spec y _ y' hy'
    have hget_set : ∀ (j : ℕ) (hj : j < (pieriBumpRow x row).fst.length),
        (pieriBumpRow x row).fst[j]'hj =
          if (pieriBumpRow x row).snd.snd = j then x else row[j]'(hlen1 ▸ hj) := fun j hj => by
      simp only [hset1, List.getElem_set]
    refine ⟨y', hy', hle, ?_⟩
    rw [← hget2, hget_set]
    split_ifs with hEq
    · exact hxx'
    · exact lt_of_le_of_lt (hle1 _ (lt_of_le_of_ne hle (Ne.symm hEq))) hxx'

private theorem pieriInsert_vert_bumping {m : ℕ} :
    ∀ (rows : List (List (Fin m))), IsValidRows rows → ∀ {x y : Fin m}, y < x →
      let r₁ := pieriInsert rows x
      let r₂ := pieriInsert r₁.fst y
      r₁.snd.fst < r₂.snd.fst ∧ r₂.snd.snd ≤ r₁.snd.snd
  | [], _, x, y, hyx => by
    simp only [pieriInsert, pieriBumpRow, hyx, ↓reduceIte]
    exact ⟨Nat.zero_lt_one, le_rfl⟩
  | row :: rest, hvalid, x, y, hyx => by
    obtain ⟨_, _, hrest⟩ := isValidRows_cons_tail hvalid
    obtain ⟨y', hy', hcol_le, hy'_rel⟩ := pieriBumpRow_vert_step hyx (row := row)
    dsimp only at hy'_rel ⊢
    cases hopt1 : (pieriBumpRow x row).snd.fst with
    | none =>
      rw [hopt1] at hy'_rel
      rw [pieriInsert_cons_none hopt1, pieriInsert_cons_some hy']
      refine ⟨Nat.succ_pos _, ?_⟩
      cases rest with
      | nil => exact Nat.zero_le _
      | cons r₂ t =>
        have hbel := isValidRows_cons_head_rowBelow hvalid
        have hrec := (pieriInsert_valid_and_col_le (r₂ :: t) hrest y').2.2 (List.cons_ne_nil _ _)
        obtain ⟨_, h1col, _⟩ := pieriBumpRow_none_spec x row hopt1
        exact le_trans hrec (le_trans (pieriBumpRow_col_le_length y' r₂) (h1col ▸ hbel.1))
    | some x' =>
      rw [hopt1] at hy'_rel
      rw [pieriInsert_cons_some hopt1, pieriInsert_cons_some hy']
      obtain ⟨hr, hc⟩ := pieriInsert_vert_bumping rest hrest hy'_rel
      exact ⟨Nat.succ_lt_succ hr, hc⟩

/-! ##### Reverse-bumping (`pieriUnbumpRow` & `pieriUninsert`) and exact inverse theorems -/

private def pieriUnbumpRow {m : ℕ} (y : Fin m) : List (Fin m) → List (Fin m) × Fin m
  | [] => ([], y)
  | [a] => ([y], a)
  | a :: b :: rest =>
    if b < y then
      (a :: (pieriUnbumpRow y (b :: rest)).fst, (pieriUnbumpRow y (b :: rest)).snd)
    else
      (y :: b :: rest, a)

private theorem pieriUnbumpRow_pieriBumpRow {m : ℕ} (x y : Fin m) :
    ∀ (row : List (Fin m)), row.Pairwise (· ≤ ·) →
      (pieriBumpRow x row).snd.fst = some y →
      pieriUnbumpRow y (pieriBumpRow x row).fst = (row, x)
  | [], _, h => by simp only [pieriBumpRow] at h; cases h
  | a :: rest, hpw, h => by
    unfold pieriBumpRow at h ⊢
    split_ifs at h ⊢ with hxa
    · injection h with hya
      subst hya
      cases rest with
      | nil => rfl
      | cons b t =>
        have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
        simp only [pieriUnbumpRow, not_lt.mpr hab, ↓reduceIte]
    · have ih := pieriUnbumpRow_pieriBumpRow x y rest (List.pairwise_cons.mp hpw).2 h
      cases hrest : (pieriBumpRow x rest).fst with
      | nil =>
        obtain ⟨hc, hlen, _, _, _, _⟩ := pieriBumpRow_some_spec x rest y h
        rw [hrest] at hlen; simp only [List.length_nil] at hlen; omega
      | cons b t =>
        have hby : b < y := by
          obtain ⟨hc, hlen, hxy, _, hset, hle⟩ := pieriBumpRow_some_spec x rest y h
          have hb_eq : b = (pieriBumpRow x rest).fst[0]'(by rw [hrest]; exact Nat.succ_pos _) := by
            simp only [hrest, List.getElem_cons_zero]
          rw [hb_eq]
          simp only [hset, List.getElem_set]
          split_ifs with h0
          · exact hxy
          · exact lt_of_le_of_lt (hle 0 (Nat.pos_of_ne_zero h0)) hxy
        simp only [pieriUnbumpRow, hby, ↓reduceIte]
        rw [← hrest, ih]

private theorem pieriBumpRow_pieriUnbumpRow {m : ℕ} (y : Fin m) :
    ∀ (row : List (Fin m)) (hne : row ≠ []),
      row.Pairwise (· ≤ ·) → row.head hne < y →
      let u := pieriUnbumpRow y row
      u.fst.length = row.length ∧ u.fst.Pairwise (· ≤ ·) ∧ u.snd < y ∧
        (pieriBumpRow u.snd u.fst).fst = row ∧
        (pieriBumpRow u.snd u.fst).snd.fst = some y ∧
        ∀ (k : ℕ) (hk : k < row.length),
          ((pieriBumpRow u.snd u.fst).snd.snd < k → y ≤ row[k]'hk) ∧
          (k ≤ (pieriBumpRow u.snd u.fst).snd.snd → row[k]'hk < y)
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, hlt => by
    simp only [List.head_cons] at hlt
    refine ⟨rfl, List.pairwise_singleton _ _, hlt,
      by simp only [pieriUnbumpRow, pieriBumpRow, hlt, ↓reduceIte],
      by simp only [pieriUnbumpRow, pieriBumpRow, hlt, ↓reduceIte], fun k hk => ?_⟩
    simp only [pieriUnbumpRow, pieriBumpRow, hlt, ↓reduceIte]
    simp only [List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => hlt⟩
  | a :: b :: rest, _, hpw, hlt => by
    simp only [List.head_cons] at hlt
    have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    unfold pieriUnbumpRow
    split_ifs with hby
    · obtain ⟨hlen, hpw', hxy, hbfst, hbsnd, hcol⟩ :=
        pieriBumpRow_pieriUnbumpRow y (b :: rest) (List.cons_ne_nil _ _)
          (List.pairwise_cons.mp hpw).2 hby
      have ha_le_x : a ≤ (pieriUnbumpRow y (b :: rest)).snd := by
        obtain ⟨hc, _, _, _, hset, hle⟩ := pieriBumpRow_some_spec _ _ y hbsnd
        have hb_eq : b = (pieriBumpRow (pieriUnbumpRow y (b :: rest)).snd
            (pieriUnbumpRow y (b :: rest)).fst).fst[0]'(by rw [hbfst]; exact Nat.succ_pos _) := by
          simp only [hbfst, List.getElem_cons_zero]
        simp only [hset, List.getElem_set] at hb_eq
        split_ifs at hb_eq with h0
        · rw [← hb_eq]; exact hab
        · have h0le := hle 0 (Nat.pos_of_ne_zero h0)
          rw [← hb_eq] at h0le
          exact le_trans hab h0le
      have hpw_cons : (a :: (pieriUnbumpRow y (b :: rest)).fst).Pairwise (· ≤ ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, hpw'⟩
        have hmem_orig : z ∈ b :: rest ∨ z = y := by
          obtain ⟨hc, _, _, hget, hset, _⟩ := pieriBumpRow_some_spec _ _ y hbsnd
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
          by_cases hEq : idx = (pieriBumpRow (pieriUnbumpRow y (b :: rest)).snd
              (pieriUnbumpRow y (b :: rest)).fst).snd.snd
          · subst hEq; right; exact hget
          · left
            have hget_b : (b :: rest)[idx]'(hlen ▸ hidx) =
                (pieriBumpRow (pieriUnbumpRow y (b :: rest)).snd
                  (pieriUnbumpRow y (b :: rest)).fst).fst[idx]'(by
                    rw [hbfst, ← hlen]; exact hidx) := by
              simp only [hbfst]
            have h1 : (pieriUnbumpRow y (b :: rest)).fst[idx]'hidx =
                (b :: rest)[idx]'(hlen ▸ hidx) := by
              rw [hget_b]; simp only [hset, List.getElem_set, Ne.symm hEq, ↓reduceIte]
            rw [h1]; exact List.getElem_mem _
        rcases hmem_orig with hm | rfl
        · exact (List.pairwise_cons.mp hpw).1 z hm
        · exact le_of_lt hlt
      have hnot_lt : ¬ (pieriUnbumpRow y (b :: rest)).snd < a := not_lt.mpr ha_le_x
      refine ⟨by simp only [List.length_cons, hlen], hpw_cons, hxy, ?_, ?_, fun k hk => ?_⟩
      · unfold pieriBumpRow; simp only [hnot_lt, ↓reduceIte, hbfst]
      · unfold pieriBumpRow; simp only [hnot_lt, ↓reduceIte, hbsnd]
      · unfold pieriBumpRow; simp only [hnot_lt, ↓reduceIte]
        cases k with
        | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => hlt⟩
        | succ k' =>
          have hk' : k' < (b :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
          have hck := hcol k' hk'
          exact ⟨fun h => hck.1 (Nat.lt_of_succ_lt_succ h),
            fun h => hck.2 (Nat.le_of_succ_le_succ h)⟩
    · have hpw_cons : (y :: b :: rest).Pairwise (· ≤ ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, (List.pairwise_cons.mp hpw).2⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact not_lt.mp hby
        · exact le_trans (not_lt.mp hby)
            ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 z hmem)
      refine ⟨rfl, hpw_cons, hlt, by simp only [pieriBumpRow, hlt, ↓reduceIte],
        by simp only [pieriBumpRow, hlt, ↓reduceIte], fun k hk => ?_⟩
      simp only [pieriBumpRow, hlt, ↓reduceIte]
      cases k with
      | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => hlt⟩
      | succ k' =>
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_succ_le_zero _)⟩
        exact (List.pairwise_cons.mp hpw_cons).1 _
          (List.getElem_mem (by simp only [List.length_cons] at hk ⊢; omega))

private def pieriUninsert {m : ℕ} :
    List (List (Fin m)) → ℕ → Option (List (List (Fin m)) × Fin m)
  | [], _ => none
  | row :: rest, 0 =>
    match row.reverse with
    | [] => none
    | last :: revInit =>
      some (if revInit.reverse.isEmpty then rest else revInit.reverse :: rest, last)
  | row :: rest, r + 1 =>
    match pieriUninsert rest r with
    | none => none
    | some (rest', y) =>
      some ((pieriUnbumpRow y row).fst :: rest', (pieriUnbumpRow y row).snd)

private theorem pieriUninsert_pieriInsert {m : ℕ} :
    ∀ (rows : List (List (Fin m))), IsValidRows rows → ∀ (x : Fin m),
      pieriUninsert (pieriInsert rows x).fst (pieriInsert rows x).snd.fst = some (rows, x)
  | [], _, x => by simp only [pieriInsert, pieriUninsert, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.isEmpty_nil, ↓reduceIte]
  | row :: rest, hvalid, x => by
    obtain ⟨hpos, hpw, hrest⟩ := isValidRows_cons_tail hvalid
    unfold pieriInsert
    cases hopt : (pieriBumpRow x row).snd.fst with
    | none =>
      obtain ⟨h1eq, _, _⟩ := pieriBumpRow_none_spec x row hopt
      dsimp only
      simp only [pieriUninsert, h1eq, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.reverse_reverse]
      have hne : row.isEmpty = false := by
        cases row with
        | nil => simp only [List.length_nil] at hpos; omega
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
    | some y =>
      dsimp only
      simp only [pieriUninsert, pieriUninsert_pieriInsert rest hrest y,
        pieriUnbumpRow_pieriBumpRow x y row hpw hopt]

private theorem pieriInsert_pieriUninsert {m : ℕ} :
    ∀ (rows : List (List (Fin m))) (r : ℕ), IsValidRows rows →
      (hr : r < rows.length) →
      (r + 1 = rows.length ∨ (rows.getD (r + 1) []).length < rows[r].length) →
      ∃ prev x,
        pieriUninsert rows r = some (prev, x) ∧
        IsValidRows prev ∧
        pieriInsert prev x = (rows, (r, rows[r].length - 1))
  | [], r, _, hr, _ => nomatch hr
  | row :: rest, 0, hvalid, _, hcorner => by
    obtain ⟨hpos, hpw, hrest⟩ := isValidRows_cons_tail hvalid
    cases hrev : row.reverse with
    | nil =>
      have := congrArg List.length hrev
      simp only [List.length_reverse, List.length_nil] at this
      omega
    | cons last revInit =>
      have hrow_eq : row = revInit.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa only [List.reverse_reverse, List.reverse_cons] using this
      have hpw_app := hrow_eq ▸ hpw
      rw [List.pairwise_append] at hpw_app
      have hbump_last :
          pieriBumpRow last revInit.reverse = (row, none, revInit.reverse.length) := by
        have haux : ∀ (l : List (Fin m)), (∀ u ∈ l, u ≤ last) →
            pieriBumpRow last l = (l ++ [last], none, l.length) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons u t ih =>
            have hu : u ≤ last := hl u List.mem_cons_self
            unfold pieriBumpRow
            simp only [not_lt.mpr hu, ↓reduceIte,
              ih (fun z hz => hl z (List.mem_cons_of_mem u hz)), List.cons_append, List.length_cons]
        rw [haux revInit.reverse (fun u hu => hpw_app.2.2 u hu last List.mem_cons_self), ← hrow_eq]
      have hlen_sub : revInit.reverse.length = row.length - 1 := by
        rw [hrow_eq, List.length_append, List.length_singleton]; omega
      cases hinit : revInit.reverse with
      | nil =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r₂ t =>
            rcases hcorner with hc | hc
            · simp only [List.length_cons] at hc; omega
            · have hpos2 := (isValidRows_cons_tail hrest).1
              rw [hrow_eq, hinit] at hc
              simp only [List.getD_cons_succ, List.getD_cons_zero, List.getElem_cons_zero,
                List.nil_append, List.length_singleton] at hc
              omega
        subst hrest_nil
        refine ⟨[], last, by simp only [pieriUninsert, hrev, hinit, List.isEmpty_nil, ↓reduceIte],
          trivial, ?_⟩
        simp only [pieriInsert, hrow_eq, hinit, List.nil_append, List.getElem_cons_zero,
          List.length_singleton, Nat.sub_self]
      | cons hd tl =>
        have hprev_valid : IsValidRows (revInit.reverse :: rest) := by
          cases rest with
          | nil => exact ⟨by rw [hinit]; exact Nat.succ_pos _, hpw_app.1⟩
          | cons r₂ t =>
            have hbel := isValidRows_cons_head_rowBelow hvalid
            have hr2_le : r₂.length ≤ revInit.reverse.length := by
              rcases hcorner with hc | hc
              · simp only [List.length_cons] at hc; omega
              · simp only [List.getD_cons_succ, List.getD_cons_zero, List.getElem_cons_zero] at hc
                omega
            refine ⟨by rw [hinit]; exact Nat.succ_pos _, hpw_app.1, ⟨hr2_le, fun j hj2 hj1 => ?_⟩,
              hrest⟩
            have hj_row : j < row.length := lt_of_lt_of_le hj2 hbel.1
            have h1 := hbel.2 j hj2 hj_row
            have hget : row[j]'hj_row = revInit.reverse[j]'hj1 := by
              simp only [hrow_eq, List.getElem_append_left hj1]
            exact hget ▸ h1
        refine ⟨revInit.reverse :: rest, last, by
            simp only [pieriUninsert, hrev, hinit, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte],
          hprev_valid, ?_⟩
        unfold pieriInsert
        rw [hbump_last, hlen_sub]
        rfl
  | row :: rest, r + 1, hvalid, hr, hcorner => by
    obtain ⟨hpos, hpw, hrest⟩ := isValidRows_cons_tail hvalid
    have hr' : r < rest.length := by simp only [List.length_cons] at hr; omega
    have hcorner' : r + 1 = rest.length ∨ (rest.getD (r + 1) []).length < rest[r].length := by
      rcases hcorner with hc | hc
      · left; simp only [List.length_cons] at hc; omega
      · right; simpa only [List.getD_cons_succ, List.getElem_cons_succ] using hc
    obtain ⟨rest', y, hun, hrest'_valid, hins_rest'⟩ :=
      pieriInsert_pieriUninsert rest r hrest hr' hcorner'
    have hrow_ne : row ≠ [] := List.ne_nil_of_length_pos hpos
    have hhead_lt_y : row.head hrow_ne < y := by
      cases rest with
      | nil => nomatch hr'
      | cons r₂ t =>
        have hbel := isValidRows_cons_head_rowBelow hvalid
        have hpos2 := (isValidRows_cons_tail hrest).1
        have h0 : row[0]'hpos < r₂[0]'hpos2 := hbel.2 0 hpos2 hpos
        have hr2_0_le_y : r₂[0]'hpos2 ≤ y := by
          cases rest' with
          | nil =>
            simp only [pieriInsert] at hins_rest'
            have hr2eq : [y] = r₂ := (List.cons.inj (Prod.mk.inj hins_rest').1).1
            simp only [← hr2eq, List.getElem_cons_zero, le_refl]
          | cons r₂' t' =>
            have hr2eq : (pieriBumpRow y r₂').fst = r₂ := by
              have := pieriInsert_head_eq r₂' t' y
              rw [hins_rest'] at this
              exact this.symm
            cases hopt2 : (pieriBumpRow y r₂').snd.fst with
            | none =>
              obtain ⟨heq, _, hle⟩ := pieriBumpRow_none_spec y r₂' hopt2
              have hmem : r₂[0]'hpos2 ∈ r₂' ++ [y] := by
                rw [← heq, hr2eq]; exact List.getElem_mem hpos2
              rw [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with h | h
              · exact hle _ h
              · rw [h]
            | some b₂ =>
              obtain ⟨hc2, hlen2, _, _, hset2, hle2⟩ := pieriBumpRow_some_spec y r₂' b₂ hopt2
              have hget2 : r₂[0]'hpos2 = (r₂'.set (pieriBumpRow y r₂').snd.snd y)[0]'(by
                rw [← hset2, hr2eq]; exact hpos2) := by
                simp only [← hset2, hr2eq]
              rw [hget2, List.getElem_set]
              split_ifs with h0'
              · exact le_rfl
              · exact hle2 0 (Nat.pos_of_ne_zero h0')
        have hhead_eq : row.head hrow_ne = row[0]'hpos := by
          cases row with
          | nil => exact absurd rfl hrow_ne
          | cons _ _ => rfl
        rw [hhead_eq]
        exact lt_of_lt_of_le h0 hr2_0_le_y
    obtain ⟨hlen_u, hpw_u, hxy, hbfst, hbsnd, hcol_u⟩ :=
      pieriBumpRow_pieriUnbumpRow y row hrow_ne hpw hhead_lt_y
    let u := pieriUnbumpRow y row
    have hprev_valid : IsValidRows (u.fst :: rest') := by
      cases rest' with
      | nil => exact ⟨by rw [hlen_u]; exact hpos, hpw_u⟩
      | cons r₂' t' =>
        have hr2_rest : ∃ r₂ t, rest = r₂ :: t ∧ (pieriBumpRow y r₂').fst = r₂ := by
          cases rest with
          | nil => nomatch hr'
          | cons r₂ t =>
            refine ⟨r₂, t, rfl, ?_⟩
            have := pieriInsert_head_eq r₂' t' y
            rw [hins_rest'] at this
            exact this.symm
        obtain ⟨r₂, t, hrest_eq, hr2_eq⟩ := hr2_rest
        subst hrest_eq
        have hbel := isValidRows_cons_head_rowBelow hvalid
        have hr2'_le_r2 : r₂'.length ≤ r₂.length := by
          rw [← hr2_eq]
          cases hopt : (pieriBumpRow y r₂').snd.fst with
          | none =>
            rw [(pieriBumpRow_none_spec y r₂' hopt).1, List.length_append, List.length_singleton]
            omega
          | some b₂ =>
            rw [(pieriBumpRow_some_spec y r₂' b₂ hopt).2.1]
        have hbel_u : RowBelow u.fst r₂' := by
          refine ⟨by rw [hlen_u]; exact le_trans hr2'_le_r2 hbel.1, fun j hj2 hj1 => ?_⟩
          have hj_row : j < row.length := hlen_u ▸ hj1
          have hj_r2 : j < r₂.length := lt_of_lt_of_le hj2 hr2'_le_r2
          obtain ⟨hc1, _, _, hget1, hset1, _⟩ := pieriBumpRow_some_spec u.snd u.fst y hbsnd
          by_cases hEq : j = (pieriBumpRow u.snd u.fst).snd.snd
          · subst hEq
            have hu_y : u.fst[(pieriBumpRow u.snd u.fst).snd.snd]'hj1 = y := hget1
            rw [hu_y]
            by_contra hnot_lt
            have hr2'_le_y : r₂'[(pieriBumpRow u.snd u.fst).snd.snd]'hj2 ≤ y := not_lt.mp hnot_lt
            have hcol1_lt_col2 :
                (pieriBumpRow u.snd u.fst).snd.snd < (pieriBumpRow y r₂').snd.snd := by
              cases hopt2 : (pieriBumpRow y r₂').snd.fst with
              | none =>
                rw [(pieriBumpRow_none_spec y r₂' hopt2).2.1]; exact hj2
              | some b₂ =>
                obtain ⟨hc2, _, hyb2, hget2, _, _⟩ := pieriBumpRow_some_spec y r₂' b₂ hopt2
                have hpw2' := (isValidRows_cons_tail hrest'_valid).2.1
                by_contra hge2
                have hle_b2 : b₂ ≤ r₂'[(pieriBumpRow u.snd u.fst).snd.snd]'hj2 := by
                  rw [← hget2]
                  rcases eq_or_lt_of_le (not_lt.mp hge2) with heq | hlt
                  · simp only [heq, le_refl]
                  · exact List.pairwise_iff_getElem.mp hpw2' _ _ hc2 hj2 hlt
                exact absurd (lt_of_lt_of_le hyb2 hle_b2) (not_lt.mpr hr2'_le_y)
            have hsucc_lt_r2 : (pieriBumpRow u.snd u.fst).snd.snd + 1 < r₂.length := by
              cases hopt2 : (pieriBumpRow y r₂').snd.fst with
              | none =>
                rw [← hr2_eq, (pieriBumpRow_none_spec y r₂' hopt2).1, List.length_append,
                  List.length_singleton]
                omega
              | some b₂ =>
                obtain ⟨hc2, hlen2, _, _, _, _⟩ := pieriBumpRow_some_spec y r₂' b₂ hopt2
                rw [← hr2_eq, hlen2]
                omega
            have hsucc_lt_row : (pieriBumpRow u.snd u.fst).snd.snd + 1 < row.length :=
              lt_of_lt_of_le hsucc_lt_r2 hbel.1
            have hy_le_row : y ≤ row[(pieriBumpRow u.snd u.fst).snd.snd + 1]'hsucc_lt_row :=
              (hcol_u _ hsucc_lt_row).1 (Nat.lt_succ_self _)
            have hrow_lt_r2 : row[(pieriBumpRow u.snd u.fst).snd.snd + 1]'hsucc_lt_row <
                r₂[(pieriBumpRow u.snd u.fst).snd.snd + 1]'hsucc_lt_r2 :=
              hbel.2 _ hsucc_lt_r2 hsucc_lt_row
            have hr2_le_y : r₂[(pieriBumpRow u.snd u.fst).snd.snd + 1]'hsucc_lt_r2 ≤ y := by
              cases hopt2 : (pieriBumpRow y r₂').snd.fst with
              | none =>
                obtain ⟨heq2, hcol2, hle2⟩ := pieriBumpRow_none_spec y r₂' hopt2
                have hmem :
                    r₂[(pieriBumpRow u.snd u.fst).snd.snd + 1]'hsucc_lt_r2 ∈ r₂' ++ [y] := by
                  rw [← heq2, hr2_eq]; exact List.getElem_mem hsucc_lt_r2
                rw [List.mem_append, List.mem_singleton] at hmem
                rcases hmem with hm | hm
                · exact hle2 _ hm
                · rw [hm]
              | some b₂ =>
                obtain ⟨hc2, _, _, _, hset2, hle2⟩ := pieriBumpRow_some_spec y r₂' b₂ hopt2
                have hget : r₂[(pieriBumpRow u.snd u.fst).snd.snd + 1]'hsucc_lt_r2 =
                    (r₂'.set (pieriBumpRow y r₂').snd.snd y)[
                      (pieriBumpRow u.snd u.fst).snd.snd + 1]'(
                      by rw [← hset2, hr2_eq]; exact hsucc_lt_r2) := by
                  simp only [← hset2, hr2_eq]
                rw [hget, List.getElem_set]
                split_ifs with hEq'
                · exact le_rfl
                · exact hle2 _ (lt_of_le_of_ne (Nat.succ_le_of_lt hcol1_lt_col2) (Ne.symm hEq'))
            exact absurd (lt_of_le_of_lt hy_le_row hrow_lt_r2) (not_lt.mpr hr2_le_y)
          · have hget_row : row[j]'hj_row =
                (pieriBumpRow u.snd u.fst).fst[j]'(hbfst.symm ▸ hj_row) := by
              simp only [u, hbfst]
            have hu_eq_row : u.fst[j]'hj1 = row[j]'hj_row := by
              rw [hget_row]; simp only [hset1, List.getElem_set, Ne.symm hEq, ↓reduceIte]
            have hget_r2 : r₂[j]'hj_r2 = (pieriBumpRow y r₂').fst[j]'(hr2_eq.symm ▸ hj_r2) := by
              simp only [hr2_eq]
            have hr2_le_r2' : r₂[j]'hj_r2 ≤ r₂'[j]'hj2 := by
              rw [hget_r2]; exact pieriBumpRow_le_orig y r₂' j hj2 (hr2_eq.symm ▸ hj_r2)
            rw [hu_eq_row]
            exact lt_of_lt_of_le (hbel.2 j hj_r2 hj_row) hr2_le_r2'
        exact ⟨by rw [hlen_u]; exact hpos, hpw_u, hbel_u, hrest'_valid⟩
    refine ⟨u.fst :: rest', u.snd, by simp only [pieriUninsert, hun]; rfl, hprev_valid, ?_⟩
    dsimp only [u]
    rw [pieriInsert_cons_some hbsnd, hbfst, hins_rest']
    rfl

/-! ##### Multi-step Horizontal and Vertical Pieri Bijections -/

private def pieriInsertList {m : ℕ} (rows : List (List (Fin m))) :
    List (Fin m) → List (List (Fin m))
  | [] => rows
  | x :: xs => pieriInsertList (pieriInsert rows x).fst xs

private theorem pieriInsertList_append {m : ℕ} (rows : List (List (Fin m))) (l₁ l₂ : List (Fin m)) :
    pieriInsertList rows (l₁ ++ l₂) = pieriInsertList (pieriInsertList rows l₁) l₂ := by
  induction l₁ generalizing rows with
  | nil => rfl
  | cons a t ih => exact ih (pieriInsert rows a).fst

private theorem pieriInsertList_eq_dropLast_getLast {m : ℕ} (rows : List (List (Fin m)))
    (l : List (Fin m)) (hne : l ≠ []) :
    pieriInsertList rows l =
      (pieriInsert (pieriInsertList rows l.dropLast) (l.getLast hne)).fst := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [pieriInsertList_append]
  rfl

private theorem pieriInsertList_valid {m : ℕ} :
    ∀ (l : List (Fin m)) {rows : List (List (Fin m))}, IsValidRows rows →
      IsValidRows (pieriInsertList rows l)
  | [], _, h => h
  | x :: xs, rows, h => pieriInsertList_valid xs (pieriInsert_valid_and_col_le rows h x).1

private theorem pieriInsertList_count {m : ℕ} :
    ∀ (l : List (Fin m)) (rows : List (List (Fin m))) (a : Fin m),
      (pieriInsertList rows l).flatten.count a = rows.flatten.count a + l.count a
  | [], rows, a => by simp only [pieriInsertList, List.count_nil, add_zero]
  | x :: xs, rows, a => by
    simp only [pieriInsertList, pieriInsertList_count xs, pieriInsert_count rows x a,
      List.count_cons, beq_iff_eq]
    split_ifs <;> omega

private theorem rowsToShape_shapePart {m : ℕ} (rows : List (List (Fin m)))
    (h : IsValidRows rows) (i : ℕ) :
    shapePart (rowsToShape rows h) i = (rows.getD i []).length := by
  simp only [shapePart, rowsToShape, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < rows.length
  · simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  · simp only [List.getElem?_eq_none (not_lt.mp hi), Option.map_none, Option.getD_none,
      List.length_nil]

private theorem rowsToShape_shapeSize {m : ℕ} (rows : List (List (Fin m)))
    (h : IsValidRows rows) :
    shapeSize (rowsToShape rows h) = rows.flatten.length := by
  simp only [shapeSize, rowsToShape, List.length_flatten]

private theorem pieriInsert_shape_inc {m : ℕ} (rows : List (List (Fin m)))
    (h : IsValidRows rows) (x : Fin m) :
    let res := pieriInsert rows x
    let hv := (pieriInsert_valid_and_col_le rows h x).1
    let r := res.snd.fst
    shapePart (rowsToShape res.fst hv) r = shapePart (rowsToShape rows h) r + 1 ∧
    (∀ i, i ≠ r → shapePart (rowsToShape res.fst hv) i = shapePart (rowsToShape rows h) i) ∧
    shapeSize (rowsToShape res.fst hv) = shapeSize (rowsToShape rows h) + 1 := by
  have hsp := pieriInsert_shape_spec rows x
  refine ⟨by rw [rowsToShape_shapePart, rowsToShape_shapePart]; exact hsp.2.2.1,
    fun i hi => by rw [rowsToShape_shapePart, rowsToShape_shapePart]; exact hsp.2.2.2.1 i hi, ?_⟩
  rw [rowsToShape_shapeSize, rowsToShape_shapeSize]
  have hsum_one : ∀ y : Fin m, (∑ a : Fin m, if y = a then 1 else 0) = 1 := fun y => by
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
    · intro a _ hne; simp only [Ne.symm hne, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ y) hnot
  have hsum : ∀ (l : List (Fin m)), l.length = ∑ a : Fin m, l.count a := fun l => by
    induction l with
    | nil => simp only [List.length_nil, List.count_nil, Finset.sum_const_zero]
    | cons b t ih =>
      simp only [List.length_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
        hsum_one b]
  rw [hsum, hsum]
  have hcnt : (∑ a : Fin m, (pieriInsert rows x).fst.flatten.count a) =
      ∑ a : Fin m, (rows.flatten.count a + if x = a then 1 else 0) :=
    Finset.sum_congr rfl fun a _ => pieriInsert_count rows x a
  rw [hcnt, Finset.sum_add_distrib, hsum_one x]

private theorem exists_skew_row_of_size_gt {lam mu : YoungShape}
    (hle : ∀ i, shapePart lam i ≤ shapePart mu i) (hsz : shapeSize lam < shapeSize mu) :
    ∃ i < mu.parts.length, shapePart lam i < shapePart mu i := by
  by_contra hno
  have hall : ∀ i < mu.parts.length, shapePart mu i = shapePart lam i := fun i hi => by
    have hnot : ¬ shapePart lam i < shapePart mu i := fun hlt => hno ⟨i, hi, hlt⟩
    exact le_antisymm (not_lt.mp hnot) (hle i)
  have hsz_le : shapeSize mu ≤ shapeSize lam := by
    rw [shapeSize_eq_sum_range mu le_rfl,
      shapeSize_eq_sum_range lam (le_max_left lam.parts.length mu.parts.length)]
    calc
      ∑ i ∈ Finset.range mu.parts.length, shapePart mu i
          = ∑ i ∈ Finset.range mu.parts.length, shapePart lam i :=
        Finset.sum_congr rfl fun i hi => hall i (Finset.mem_range.mp hi)
      _ ≤ ∑ i ∈ Finset.range (max lam.parts.length mu.parts.length), shapePart lam i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right _ _))
  omega

private theorem youngShape_eq_of_part_le_and_size_eq {lam mu : YoungShape}
    (hle : ∀ i, shapePart lam i ≤ shapePart mu i) (hsz : shapeSize mu = shapeSize lam) :
    mu = lam := by
  apply youngShape_ext
  intro i
  by_contra hne
  have hgt : shapePart lam i < shapePart mu i := lt_of_le_of_ne (hle i) (Ne.symm hne)
  let N := max lam.parts.length mu.parts.length
  have hltN : i < N := by
    by_contra hge
    have h0 := shapePart_eq_zero_of_ge mu (le_trans (le_max_right _ _) (not_lt.mp hge))
    omega
  have hsum_lt : (∑ k ∈ Finset.range N, shapePart lam k) <
      ∑ k ∈ Finset.range N, shapePart mu k :=
    Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_range.mpr hltN, hgt⟩
  rw [← shapeSize_eq_sum_range lam (le_max_left _ _),
    ← shapeSize_eq_sum_range mu (le_max_right _ _)] at hsum_lt
  omega

private theorem pieriInsertList_inj_of_lastRow {m : ℕ} (lam : YoungShape)
    (rel : Fin m → Fin m → Prop) (findRow : YoungShape → YoungShape → ℕ)
    (hlast : ∀ (d : ℕ) (rows : List (List (Fin m))) (h : IsValidRows rows)
      (l : List (Fin m)) (hlen : l.length = d) (_hpw : l.Pairwise rel) (hd : 0 < d),
      (pieriInsert (pieriInsertList rows l.dropLast)
        (l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd)))).snd.fst =
        findRow (rowsToShape rows h)
          (rowsToShape (pieriInsertList rows l) (pieriInsertList_valid l h))) :
    ∀ (k : ℕ) (r₁ r₂ : List (List (Fin m))) (h₁ : IsValidRows r₁)
      (h₂ : IsValidRows r₂) (l₁ l₂ : List (Fin m)),
      rowsToShape r₁ h₁ = lam → rowsToShape r₂ h₂ = lam →
      l₁.length = k → l₂.length = k →
      l₁.Pairwise rel → l₂.Pairwise rel →
      pieriInsertList r₁ l₁ = pieriInsertList r₂ l₂ → r₁ = r₂ ∧ l₁ = l₂ := by
  intro k
  induction k with
  | zero =>
    intro r₁ r₂ _ _ l₁ l₂ _ _ hl1 hl2 _ _ heq
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2] at heq ⊢
    exact ⟨heq, rfl⟩
  | succ k' ih =>
    intro r₁ r₂ h₁ h₂ l₁ l₂ hs₁ hs₂ hl1 hl2 hpw1 hpw2 heq
    have hne1 : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne2 : l₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsp1 := (List.dropLast_append_getLast hne1).symm
    have hsp2 := (List.dropLast_append_getLast hne2).symm
    have hf1 := hlast (k' + 1) r₁ h₁ l₁ hl1 hpw1 (Nat.succ_pos k')
    have hf2 := hlast (k' + 1) r₂ h₂ l₂ hl2 hpw2 (Nat.succ_pos k')
    have hshape_eq : rowsToShape (pieriInsertList r₁ l₁) (pieriInsertList_valid l₁ h₁) =
        rowsToShape (pieriInsertList r₂ l₂) (pieriInsertList_valid l₂ h₂) := by
      apply youngShape_ext; intro i; simp only [rowsToShape_shapePart, heq]
    rw [hs₁, hshape_eq] at hf1
    rw [hs₂] at hf2
    have hr_eq : (pieriInsert (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1)).snd.fst =
        (pieriInsert (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2)).snd.fst :=
      hf1.trans hf2.symm
    have hins_eq : (pieriInsert (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1)).fst =
        (pieriInsert (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2)).fst := by
      rw [← pieriInsertList_eq_dropLast_getLast r₁ l₁ hne1,
        ← pieriInsertList_eq_dropLast_getLast r₂ l₂ hne2, heq]
    have hun1 := pieriUninsert_pieriInsert (pieriInsertList r₁ l₁.dropLast)
      (pieriInsertList_valid _ h₁) (l₁.getLast hne1)
    have hun2 := pieriUninsert_pieriInsert (pieriInsertList r₂ l₂.dropLast)
      (pieriInsertList_valid _ h₂) (l₂.getLast hne2)
    rw [hins_eq, hr_eq] at hun1
    have hpair := Option.some.inj (hun1.symm.trans hun2)
    obtain ⟨hr_prev, hinit_eq⟩ := ih r₁ r₂ h₁ h₂ l₁.dropLast l₂.dropLast hs₁ hs₂
      (by simp only [List.length_dropLast, hl1]; omega)
      (by simp only [List.length_dropLast, hl2]; omega)
      (List.pairwise_append.mp (hsp1 ▸ hpw1)).1
      (List.pairwise_append.mp (hsp2 ▸ hpw2)).1
      (Prod.mk.inj hpair).1
    refine ⟨hr_prev, ?_⟩
    rw [hsp1, hsp2, hinit_eq, (Prod.mk.inj hpair).2]

/-- Smallest row index `r` where `shapePart lam r < shapePart mu r` (rightmost skew box of a
horizontal strip). -/
private def findMinSkewRow (lam mu : YoungShape) : ℕ :=
  ((List.range mu.parts.length).find? fun i => decide (shapePart lam i < shapePart mu i)).getD 0

private theorem findMinSkewRow_spec {lam mu : YoungShape} {d : ℕ}
    (hstrip : IsHorizStrip lam mu (d + 1)) :
    let r := findMinSkewRow lam mu
    r < mu.parts.length ∧
    shapePart lam r < shapePart mu r ∧
    (∀ i < r, shapePart lam i = shapePart mu i) ∧
    (r + 1 = mu.parts.length ∨ shapePart mu (r + 1) < shapePart mu r) := by
  have hex := exists_skew_row_of_size_gt hstrip.1 (by have := hstrip.2.2; omega)
  cases hfind : (List.range mu.parts.length).find? fun i =>
      decide (shapePart lam i < shapePart mu i) with
  | none =>
    obtain ⟨i, hi, hlt⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
    exact absurd (decide_eq_true hlt) hfalse
  | some r =>
    have hr_mem := List.mem_of_find?_eq_some hfind
    have hr_lt : r < mu.parts.length := List.mem_range.mp hr_mem
    have hr_pred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hr_pred
    have hr_min : ∀ i < r, shapePart lam i = shapePart mu i := by
      intro i hi
      obtain ⟨_, k, hk, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
      simp only [List.length_range, List.getElem_range] at hk hget hbefore
      have hnot := hbefore i (by omega)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hnot
      exact le_antisymm (hstrip.1 i) hnot
    have hr_corner : r + 1 = mu.parts.length ∨ shapePart mu (r + 1) < shapePart mu r := by
      right
      exact lt_of_le_of_lt (hstrip.2.1 r) hr_pred
    simp only [findMinSkewRow, hfind, Option.getD_some]
    exact ⟨hr_lt, hr_pred, hr_min, hr_corner⟩

/-- Largest row index `r` where `shapePart lam r < shapePart mu r` (bottommost skew box of a
vertical strip). -/
private def findMaxSkewRow (lam mu : YoungShape) : ℕ :=
  (((List.range mu.parts.length).reverse).find? fun i =>
    decide (shapePart lam i < shapePart mu i)).getD 0

private theorem findMaxSkewRow_spec {lam mu : YoungShape} {d : ℕ}
    (hstrip : IsVertStrip lam mu (d + 1)) :
    let r := findMaxSkewRow lam mu
    r < mu.parts.length ∧
    shapePart lam r < shapePart mu r ∧
    (∀ i, r < i → shapePart lam i = shapePart mu i) ∧
    (r + 1 = mu.parts.length ∨ shapePart mu (r + 1) < shapePart mu r) := by
  have hex := exists_skew_row_of_size_gt (fun i => (hstrip.1 i).1) (by have := hstrip.2; omega)
  cases hfind : ((List.range mu.parts.length).reverse).find? fun i =>
      decide (shapePart lam i < shapePart mu i) with
  | none =>
    obtain ⟨i, hi, hlt⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind i (List.mem_reverse.mpr (List.mem_range.mpr hi))
    exact absurd (decide_eq_true hlt) hfalse
  | some r =>
    have hr_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    have hr_lt : r < mu.parts.length := List.mem_range.mp hr_mem
    have hr_pred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hr_pred
    have hr_max : ∀ i, r < i → shapePart lam i = shapePart mu i := by
      intro i hi
      by_cases hilt : i < mu.parts.length
      · obtain ⟨_, k, hk, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_reverse, List.length_range] at hk
        have hget' : mu.parts.length - 1 - k = r := by
          rw [List.getElem_reverse] at hget
          simp only [List.length_range, List.getElem_range] at hget
          exact hget
        let j := mu.parts.length - 1 - i
        have hjk : j < k := by dsimp only [j]; omega
        have hnot := hbefore j hjk
        rw [List.getElem_reverse] at hnot
        simp only [List.length_range, List.getElem_range] at hnot
        have hj_eq : mu.parts.length - 1 - j = i := by dsimp only [j]; omega
        rw [hj_eq] at hnot
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hnot
        exact le_antisymm (hstrip.1 i).1 hnot
      · have hmu0 := shapePart_eq_zero_of_ge mu (not_lt.mp hilt)
        have hle := (hstrip.1 i).1
        omega
    have hr_corner : r + 1 = mu.parts.length ∨ shapePart mu (r + 1) < shapePart mu r := by
      right
      have hnext := hr_max (r + 1) (Nat.lt_succ_self r)
      rw [← hnext]
      exact lt_of_le_of_lt (shapePart_antitone lam (Nat.le_succ r)) hr_pred
    simp only [findMaxSkewRow, hfind, Option.getD_some]
    exact ⟨hr_lt, hr_pred, hr_max, hr_corner⟩

/-! ##### Horizontal Pieri bijection and theorem -/

private theorem rowsToShape_ssytToRows {m : ℕ} {lam : YoungShape} (T : SemiStdYoungTab lam m) :
    rowsToShape (ssytToRows T) (ssytToRows_valid T) = lam :=
  youngShape_ext fun _ => by simp only [rowsToShape, shapePart, ssytToRows_length]

private theorem pairwise_append_singleton_of_getLast {α : Type*} {R : α → α → Prop}
    {d' : ℕ} {l' : List α} (hl'_len : l'.length = d') (hl'_pw : l'.Pairwise R) (y : α)
    (hstep : ∀ (d'' : ℕ), d' = d'' + 1 →
      ∀ (hl'_ne : l' ≠ []), R (l'.getLast hl'_ne) y ∧
        (∀ a ∈ l'.dropLast, R a (l'.getLast hl'_ne) → R a y)) :
    (l' ++ [y]).Pairwise R := by
  rw [List.pairwise_append]
  refine ⟨hl'_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton.mp hb]
  cases d' with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hl'_len] at ha
    exact nomatch ha
  | succ d'' =>
    have hl'_ne : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hlast, hdrop⟩ := hstep d'' rfl hl'_ne
    have hsp := (List.dropLast_append_getLast hl'_ne).symm
    have ha' : a ∈ l'.dropLast ++ [l'.getLast hl'_ne] := hsp ▸ ha
    rw [List.mem_append, List.mem_singleton] at ha'
    rcases ha' with hd | rfl
    · exact hdrop a hd ((List.pairwise_append.mp (hsp ▸ hl'_pw)).2.2 a hd (l'.getLast hl'_ne)
        List.mem_cons_self)
    · exact hlast

private theorem pieriInsertList_succ_decomp {m : ℕ} {R : Fin m → Fin m → Prop}
    {d' : ℕ} (rows : List (List (Fin m))) (h : IsValidRows rows)
    (l : List (Fin m)) (hlen : l.length = d' + 1) (hpw : l.Pairwise R) :
    ∃ (hl_ne : l ≠ []),
      let init := l.dropLast
      let last := l.getLast hl_ne
      let mid := pieriInsertList rows init
      let hmid_v := pieriInsertList_valid init h
      let fin := pieriInsert mid last
      let hfin_v := (pieriInsert_valid_and_col_le mid hmid_v last).1
      l = init ++ [last] ∧
      init.length = d' ∧
      init.Pairwise R ∧
      pieriInsertList rows l = fin.fst ∧
      shapePart (rowsToShape fin.fst hfin_v) fin.snd.fst =
        shapePart (rowsToShape mid hmid_v) fin.snd.fst + 1 ∧
      (∀ i, i ≠ fin.snd.fst →
        shapePart (rowsToShape fin.fst hfin_v) i = shapePart (rowsToShape mid hmid_v) i) ∧
      shapeSize (rowsToShape fin.fst hfin_v) = shapeSize (rowsToShape mid hmid_v) + 1 := by
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl_split : l = l.dropLast ++ [l.getLast hl_ne] := (List.dropLast_append_getLast hl_ne).symm
  have hinit_len : l.dropLast.length = d' := by simp only [List.length_dropLast, hlen]; omega
  have hinit_pw : l.dropLast.Pairwise R := (List.pairwise_append.mp (hl_split ▸ hpw)).1
  have hres_eq : pieriInsertList rows l =
      (pieriInsert (pieriInsertList rows l.dropLast) (l.getLast hl_ne)).fst :=
    pieriInsertList_eq_dropLast_getLast rows l hl_ne
  obtain ⟨hinc_r, hinc_other, hinc_sz⟩ :=
    pieriInsert_shape_inc (pieriInsertList rows l.dropLast) (pieriInsertList_valid l.dropLast h)
      (l.getLast hl_ne)
  exact ⟨hl_ne, hl_split, hinit_len, hinit_pw, hres_eq, hinc_r, hinc_other, hinc_sz⟩

private theorem pieriInsertList_horiz_forward {m : ℕ} :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : IsValidRows rows)
      (l : List (Fin m)) (hlen : l.length = d), l.Pairwise (· ≤ ·) →
      let res := pieriInsertList rows l
      let hv := pieriInsertList_valid l h
      IsHorizStrip (rowsToShape rows h) (rowsToShape res hv) d ∧
        (∀ (hd : 0 < d),
          let init := l.dropLast
          let last := l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd))
          let r_last := (pieriInsert (pieriInsertList rows init) last).snd.fst
          r_last = findMinSkewRow (rowsToShape rows h) (rowsToShape res hv)) := by
  intro d
  induction d with
  | zero =>
    intro rows h l hlen _
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl
    exact ⟨⟨fun _ => le_rfl, fun i => shapePart_antitone _ (Nat.le_succ i), rfl⟩,
      fun hd => absurd hd (Nat.not_lt_zero _)⟩
  | succ d' ih =>
    intro rows h l hlen hpw
    obtain ⟨hl_ne, hl_split, hinit_len, hinit_pw, hres_eq, hinc_r, hinc_other, hinc_sz⟩ :=
      pieriInsertList_succ_decomp rows h l hlen hpw
    let init := l.dropLast
    let last := l.getLast hl_ne
    change l = init ++ [last] at hl_split
    change init.length = d' at hinit_len
    change init.Pairwise (· ≤ ·) at hinit_pw
    obtain ⟨hstrip_prev, hmin_prev⟩ := ih rows h init hinit_len hinit_pw
    let mid := pieriInsertList rows init
    have hmid_v : IsValidRows mid := pieriInsertList_valid init h
    change IsHorizStrip (rowsToShape rows h) (rowsToShape mid hmid_v) d' at hstrip_prev
    let fin := pieriInsert mid last
    have hfin_v : IsValidRows fin.fst := (pieriInsert_valid_and_col_le mid hmid_v last).1
    change pieriInsertList rows l = fin.fst at hres_eq
    change shapePart (rowsToShape fin.fst hfin_v) fin.snd.fst =
      shapePart (rowsToShape mid hmid_v) fin.snd.fst + 1 at hinc_r
    change ∀ i, i ≠ fin.snd.fst →
      shapePart (rowsToShape fin.fst hfin_v) i =
        shapePart (rowsToShape mid hmid_v) i at hinc_other
    change shapeSize (rowsToShape fin.fst hfin_v) =
      shapeSize (rowsToShape mid hmid_v) + 1 at hinc_sz
    have hr_le_of_pos : 0 < d' →
        fin.snd.fst ≤ findMinSkewRow (rowsToShape rows h) (rowsToShape mid hmid_v) := by
      intro hd'
      have hinit_ne : init ≠ [] := List.ne_nil_of_length_pos (by omega)
      let prev_last := init.getLast hinit_ne
      have hmid_eq : mid = (pieriInsert (pieriInsertList rows init.dropLast) prev_last).fst :=
        pieriInsertList_eq_dropLast_getLast rows init hinit_ne
      have hple : prev_last ≤ last :=
        (List.pairwise_append.mp (hl_split ▸ hpw)).2.2 prev_last
          (List.getLast_mem hinit_ne) last List.mem_cons_self
      have hbump := pieriInsert_horiz_bumping (pieriInsertList rows init.dropLast)
        (pieriInsertList_valid init.dropLast h) hple
      have hr_prev_eq : (pieriInsert (pieriInsertList rows init.dropLast) prev_last).snd.fst =
          findMinSkewRow (rowsToShape rows h) (rowsToShape mid hmid_v) :=
        hmin_prev hd'
      rw [← hr_prev_eq]
      simpa only [fin, hmid_eq] using hbump.1
    have hstrip_fin : IsHorizStrip (rowsToShape rows h) (rowsToShape fin.fst hfin_v) (d' + 1) := by
      refine ⟨fun i => ?_, fun i => ?_, by rw [hinc_sz, hstrip_prev.2.2]; omega⟩
      · by_cases hi : i = fin.snd.fst
        · rw [hi, hinc_r]; exact le_trans (hstrip_prev.1 _) (Nat.le_succ _)
        · rw [hinc_other i hi]; exact hstrip_prev.1 i
      · by_cases hi : i + 1 = fin.snd.fst
        · rw [hi, hinc_r]
          cases d' with
          | zero =>
            have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero hinit_len
            have hmid_eq : mid = rows := by simp only [mid, hinit_nil, pieriInsertList]
            have hshape_mid : rowsToShape mid hmid_v = rowsToShape rows h := by
              apply youngShape_ext; intro k; simp only [rowsToShape_shapePart, hmid_eq]
            rw [hshape_mid]
            have hfin_le := shapePart_antitone (rowsToShape fin.fst hfin_v)
              (show i ≤ i + 1 from Nat.le_succ i)
            rw [hi, hinc_r, hinc_other i (by omega), hshape_mid] at hfin_le
            rw [← hi] at hfin_le ⊢
            omega
          | succ d'' =>
            have hr_le := hr_le_of_pos (Nat.succ_pos d'')
            have hmin_spec := findMinSkewRow_spec hstrip_prev
            have hrow_i_eq : shapePart (rowsToShape rows h) i =
                shapePart (rowsToShape mid hmid_v) i := hmin_spec.2.2.1 i (by omega)
            have hfin_le := shapePart_antitone (rowsToShape fin.fst hfin_v)
              (show i ≤ i + 1 from Nat.le_succ i)
            rw [hi, hinc_r, hinc_other i (by omega), ← hrow_i_eq] at hfin_le
            exact hfin_le
        · rw [hinc_other (i + 1) hi]; exact hstrip_prev.2.1 i
    have hshape_eq : rowsToShape (pieriInsertList rows l) (pieriInsertList_valid l h) =
        rowsToShape fin.fst hfin_v := by
      apply youngShape_ext; intro k; simp only [rowsToShape_shapePart, hres_eq, fin, mid]
    refine ⟨hshape_eq ▸ hstrip_fin, fun _ => ?_⟩
    rw [hshape_eq]
    have hmin_fin := findMinSkewRow_spec hstrip_fin
    have hr_le_min :
        fin.snd.fst ≤ findMinSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) := by
      by_contra hgt
      have hlt_r : findMinSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) < fin.snd.fst :=
        not_le.mp hgt
      cases d' with
      | zero =>
        have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero hinit_len
        have hmid_eq : mid = rows := by simp only [mid, hinit_nil, pieriInsertList]
        have hpart_eq := hinc_other _ (ne_of_lt hlt_r)
        have hlt_spec := hmin_fin.2.1
        rw [hpart_eq, rowsToShape_shapePart, rowsToShape_shapePart, hmid_eq] at hlt_spec
        exact lt_irrefl _ hlt_spec
      | succ d'' =>
        have hr_le := hr_le_of_pos (Nat.succ_pos d'')
        have hmin_prev_spec := findMinSkewRow_spec hstrip_prev
        have heq_mid := hmin_prev_spec.2.2.1 _ (lt_of_lt_of_le hlt_r hr_le)
        have hpart_eq := hinc_other _ (ne_of_lt hlt_r)
        have hlt_spec := hmin_fin.2.1
        rw [hpart_eq, ← heq_mid] at hlt_spec
        exact lt_irrefl _ hlt_spec
    have hmin_le_r :
        findMinSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) ≤ fin.snd.fst := by
      by_contra hgt
      have hlt_min :
          fin.snd.fst < findMinSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) :=
        not_le.mp hgt
      have heq_r := hmin_fin.2.2.1 fin.snd.fst hlt_min
      have hge_r := hstrip_prev.1 fin.snd.fst
      rw [hinc_r] at heq_r
      omega
    exact le_antisymm hr_le_min hmin_le_r

private theorem pieriUninsert_corner_step {m : ℕ} (rows : List (List (Fin m)))
    (h : IsValidRows rows) (r : ℕ) (hr_lt : r < (rowsToShape rows h).parts.length)
    (hr_corner : r + 1 = (rowsToShape rows h).parts.length ∨
      shapePart (rowsToShape rows h) (r + 1) < shapePart (rowsToShape rows h) r) :
    let mu := rowsToShape rows h
    ∃ (hr_rows : r < rows.length) (prev : List (List (Fin m))) (y : Fin m)
      (hprev_v : IsValidRows prev),
      pieriInsert prev y = (rows, (r, (rows[r]'hr_rows).length - 1)) ∧
      shapePart mu r = shapePart (rowsToShape prev hprev_v) r + 1 ∧
      (∀ i, i ≠ r → shapePart mu i = shapePart (rowsToShape prev hprev_v) i) ∧
      shapeSize mu = shapeSize (rowsToShape prev hprev_v) + 1 := by
  let mu := rowsToShape rows h
  have hr_rows : r < rows.length := by simpa only [mu, rowsToShape, List.length_map] using hr_lt
  have hr_corner_rows : r + 1 = rows.length ∨ (rows.getD (r + 1) []).length < rows[r].length := by
    rcases hr_corner with hc | hc
    · left; simpa only [mu, rowsToShape, List.length_map] using hc
    · right
      rw [rowsToShape_shapePart, rowsToShape_shapePart] at hc
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_rows,
        Option.getD_some] using hc
  obtain ⟨prev, y, _, hprev_v, hins_prev⟩ :=
    pieriInsert_pieriUninsert rows r h hr_rows hr_corner_rows
  obtain ⟨hinc_r, hinc_other, hinc_sz⟩ := pieriInsert_shape_inc prev hprev_v y
  have hfin_eq : (pieriInsert prev y).fst = rows := (Prod.mk.inj hins_prev).1
  have hr_eq : (pieriInsert prev y).snd.fst = r := (Prod.mk.inj (Prod.mk.inj hins_prev).2).1
  have hshape_fin : rowsToShape (pieriInsert prev y).fst
      (pieriInsert_valid_and_col_le prev hprev_v y).1 = mu := by
    apply youngShape_ext; intro k; simp only [mu, rowsToShape_shapePart, hfin_eq]
  rw [hshape_fin] at hinc_r hinc_other hinc_sz
  rw [hr_eq] at hinc_r hinc_other
  exact ⟨hr_rows, prev, y, hprev_v, hins_prev, hinc_r, hinc_other, hinc_sz⟩

private theorem sigma_rowsToSSYT_surj_eq {m : ℕ} {q : Σ mu : YoungShape, SemiStdYoungTab mu m}
    {rows' : List (List (Fin m))} (hv' : IsValidRows rows')
    (hrows_ins : rows' = ssytToRows q.snd) :
    (⟨rowsToShape rows' hv',
      rowsToSSYT (lam := rowsToShape rows' hv') rows' hv' (rowsToShape_parts rows' hv')⟩ :
      Σ mu : YoungShape, SemiStdYoungTab mu m) = q := by
  have hshape_q : rowsToShape (ssytToRows q.snd) (ssytToRows_valid q.snd) = q.fst :=
    youngShape_ext fun _ => by simp only [rowsToShape, shapePart, ssytToRows_length]
  have hmu_eq : rowsToShape rows' hv' = q.fst := by
    apply youngShape_ext; intro i
    rw [rowsToShape_shapePart, hrows_ins, ← rowsToShape_shapePart _ (ssytToRows_valid q.snd),
      hshape_q]
  cases q with
  | mk mu U =>
    dsimp only at hmu_eq hrows_ins ⊢
    subst hmu_eq
    congr 1
    rw [← rowsToSSYT_ssytToRows U]
    congr 1

private theorem list_ofFn_pairwise_le {m d : ℕ} {f : Fin d → Fin m}
    (hf : ∀ a b : Fin d, a ≤ b → f a ≤ f b) : (List.ofFn f).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact hf ⟨i, by simpa only [List.length_ofFn] using hi⟩
    ⟨j, by simpa only [List.length_ofFn] using hj⟩ (le_of_lt hij)

private theorem pieriUninsert_horiz_backward {m : ℕ} (lam : YoungShape) :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : IsValidRows rows),
      IsHorizStrip lam (rowsToShape rows h) d →
      ∃ (base : List (List (Fin m))) (hb : IsValidRows base) (l : List (Fin m)),
        rowsToShape base hb = lam ∧
        l.length = d ∧
        l.Pairwise (· ≤ ·) ∧
        pieriInsertList base l = rows := by
  intro d
  induction d with
  | zero =>
    intro rows h hstrip
    exact ⟨rows, h, [], youngShape_eq_of_part_le_and_size_eq hstrip.1 hstrip.2.2,
      rfl, List.Pairwise.nil, rfl⟩
  | succ d' ih =>
    intro rows h hstrip
    let mu := rowsToShape rows h
    change IsHorizStrip lam mu (d' + 1) at hstrip
    let r := findMinSkewRow lam mu
    obtain ⟨hr_lt, hr_skew, hr_min, hr_corner⟩ := findMinSkewRow_spec hstrip
    change r < mu.parts.length at hr_lt
    change shapePart lam r < shapePart mu r at hr_skew
    change ∀ i < r, shapePart lam i = shapePart mu i at hr_min
    change r + 1 = mu.parts.length ∨ shapePart mu (r + 1) < shapePart mu r at hr_corner
    obtain ⟨hr_rows, prev, y, hprev_v, hins_prev, hinc_r, hinc_other, hinc_sz⟩ :=
      pieriUninsert_corner_step rows h r hr_lt hr_corner
    change shapePart mu r = shapePart (rowsToShape prev hprev_v) r + 1 at hinc_r
    change ∀ i, i ≠ r → shapePart mu i = shapePart (rowsToShape prev hprev_v) i at hinc_other
    change shapeSize mu = shapeSize (rowsToShape prev hprev_v) + 1 at hinc_sz
    have hfin_eq : (pieriInsert prev y).fst = rows := (Prod.mk.inj hins_prev).1
    have hr_eq : (pieriInsert prev y).snd.fst = r := (Prod.mk.inj (Prod.mk.inj hins_prev).2).1
    have hstrip_prev : IsHorizStrip lam (rowsToShape prev hprev_v) d' := by
      refine ⟨fun i => ?_, fun i => ?_, by have := hstrip.2.2; omega⟩
      · by_cases hi : i = r
        · subst hi; omega
        · rw [← hinc_other i hi]; exact hstrip.1 i
      · by_cases hi : i + 1 = r
        · rw [← hi] at hinc_r
          have := hstrip.2.1 i; omega
        · rw [← hinc_other (i + 1) hi]; exact hstrip.2.1 i
    obtain ⟨base, hbase_v, l', hbase_eq, hl'_len, hl'_pw, hl'_ins⟩ :=
      ih prev hprev_v hstrip_prev
    have hl_pw : (l' ++ [y]).Pairwise (· ≤ ·) := by
      refine pairwise_append_singleton_of_getLast hl'_len hl'_pw y ?_
      intro d'' hd' hl'_ne
      subst hd'
      let prev_last := l'.getLast hl'_ne
      have hlast_le : prev_last ≤ y := by
        by_contra hlt_y
        have hy_lt : y < prev_last := not_le.mp hlt_y
        let base_mid := pieriInsertList base l'.dropLast
        have hbm_v : IsValidRows base_mid := pieriInsertList_valid l'.dropLast hbase_v
        have hprev_eq : prev = (pieriInsert base_mid prev_last).fst := by
          rw [← hl'_ins]; exact pieriInsertList_eq_dropLast_getLast base l' hl'_ne
        have hvb := pieriInsert_vert_bumping base_mid hbm_v hy_lt
        have hc_prev_lt_c_r :
            (pieriInsert base_mid prev_last).snd.snd < (pieriInsert prev y).snd.snd := by
          have hr_prev_eq : (pieriInsert base_mid prev_last).snd.fst =
              findMinSkewRow (rowsToShape base hbase_v) (rowsToShape prev hprev_v) := by
            have hf := (pieriInsertList_horiz_forward (d'' + 1) base hbase_v l' hl'_len hl'_pw).2
              (Nat.succ_pos d'')
            have hshape_p :
                rowsToShape (pieriInsertList base l') (pieriInsertList_valid l' hbase_v) =
                  rowsToShape prev hprev_v := by
              apply youngShape_ext; intro k; simp only [rowsToShape_shapePart, hl'_ins]
            rw [hshape_p] at hf
            exact hf
          have hcol_prev : (pieriInsert base_mid prev_last).snd.snd =
              shapePart (rowsToShape prev hprev_v)
                (pieriInsert base_mid prev_last).snd.fst - 1 := by
            have hsp1 := pieriInsert_shape_spec base_mid prev_last
            have hsp2 := rowsToShape_shapePart prev hprev_v (pieriInsert base_mid prev_last).snd.fst
            rw [hsp2, hprev_eq, hsp1.2.2.1, ← hsp1.2.1]
            omega
          have hcol_y : (pieriInsert prev y).snd.snd = shapePart mu r - 1 := by
            rw [hins_prev]
            dsimp only
            rw [rowsToShape_shapePart, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hr_rows, Option.getD_some]
          rw [hcol_prev, hcol_y]
          have hr_prev_ge : r ≤ (pieriInsert base_mid prev_last).snd.fst := by
            rw [hr_prev_eq, hbase_eq]
            by_contra hlt_p
            have hmin_p := findMinSkewRow_spec hstrip_prev
            have heq_r := hr_min _ (not_le.mp hlt_p)
            have heq_o := hinc_other _ (ne_of_lt (not_le.mp hlt_p))
            have hlt_s := hmin_p.2.1
            rw [← heq_o, ← heq_r] at hlt_s
            exact lt_irrefl _ hlt_s
          have hpos_prev : 1 ≤ shapePart (rowsToShape prev hprev_v)
              (pieriInsert base_mid prev_last).snd.fst := by
            have hsp1 := pieriInsert_shape_spec base_mid prev_last
            rw [rowsToShape_shapePart, hprev_eq, hsp1.2.2.1]
            omega
          rcases eq_or_lt_of_le hr_prev_ge with heq_r | hgt_r
          · rw [← heq_r] at hpos_prev ⊢
            omega
          · have hprev_le_mu : shapePart (rowsToShape prev hprev_v)
                (pieriInsert base_mid prev_last).snd.fst ≤ shapePart mu (r + 1) := by
              rw [← hinc_other _ (ne_of_gt hgt_r)]
              exact shapePart_antitone mu (Nat.succ_le_of_lt hgt_r)
            have hle_lam := hstrip.2.1 r
            omega
        have hc_le : (pieriInsert prev y).snd.snd ≤ (pieriInsert base_mid prev_last).snd.snd := by
          simpa only [← hprev_eq] using hvb.2
        omega
      exact ⟨hlast_le, fun _ _ ha => le_trans ha hlast_le⟩
    refine ⟨base, hbase_v, l' ++ [y], hbase_eq,
      by rw [List.length_append, List.length_singleton, hl'_len], hl_pw, ?_⟩
    rw [pieriInsertList_append, hl'_ins]
    exact hfin_eq

/-- M. Pieri's (1893) horizontal rule over every commutative ring `R`. -/
theorem pieri_horizontal_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungShape) (d : ℕ) :
    schurMvPoly R m lam * completeHomogMvPoly R m d =
      ∑ mu ∈ (youngShapesOfSize (shapeSize lam + d)).filter (fun mu => IsHorizStrip lam mu d),
        schurMvPoly R m mu := by
  unfold schurMvPoly completeHomogMvPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : SemiStdYoungTab lam m, (Fin d → Fin m)) _ =>
      let rows' := pieriInsertList (ssytToRows p.fst) (List.ofFn p.snd)
      have hv' := pieriInsertList_valid (List.ofFn p.snd) (ssytToRows_valid p.fst)
      ⟨rowsToShape rows' hv',
        rowsToSSYT (lam := rowsToShape rows' hv') rows' hv' (rowsToShape_parts rows' hv')⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_filter,
      mem_youngShapesOfSize_iff]
    have hf_pw : (List.ofFn p.snd).Pairwise (· ≤ ·) :=
      list_ofFn_pairwise_le (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hstrip := (pieriInsertList_horiz_forward d (ssytToRows p.fst) (ssytToRows_valid p.fst)
      (List.ofFn p.snd) (List.length_ofFn) hf_pw).1
    have hshape_base : rowsToShape (ssytToRows p.fst) (ssytToRows_valid p.fst) = lam :=
      youngShape_ext fun i => by
        simp only [rowsToShape, shapePart, ssytToRows_length]
    rw [hshape_base] at hstrip
    exact ⟨hstrip.2.2, hstrip⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hrows_eq : pieriInsertList (ssytToRows p₁.fst) (List.ofFn p₁.snd) =
        pieriInsertList (ssytToRows p₂.fst) (List.ofFn p₂.snd) := by
      have hT_eq :=
        congrArg (fun q : Σ mu : YoungShape, SemiStdYoungTab mu m => ssytToRows q.snd) hEq
      simpa only [ssytToRows_rowsToSSYT] using hT_eq
    have hpw1 := list_ofFn_pairwise_le (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have hpw2 := list_ofFn_pairwise_le (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    obtain ⟨hr_eq, hl_eq⟩ := pieriInsertList_inj_of_lastRow lam (· ≤ ·) findMinSkewRow
      (fun d rows h l hlen hpw hd => (pieriInsertList_horiz_forward d rows h l hlen hpw).2 hd)
      d (ssytToRows p₁.fst) (ssytToRows p₂.fst)
      (ssytToRows_valid p₁.fst) (ssytToRows_valid p₂.fst) (List.ofFn p₁.snd) (List.ofFn p₂.snd)
      (youngShape_ext fun _ => by simp only [rowsToShape, shapePart, ssytToRows_length])
      (youngShape_ext fun _ => by simp only [rowsToShape, shapePart, ssytToRows_length])
      List.length_ofFn List.length_ofFn hpw1 hpw2 hrows_eq
    have hT_eq : p₁.fst = p₂.fst := by
      rw [← rowsToSSYT_ssytToRows p₁.fst, ← rowsToSSYT_ssytToRows p₂.fst]
      congr 1
    have hf_eq : p₁.snd = p₂.snd := List.ofFn_injective hl_eq
    cases p₁; cases p₂; simp only at hT_eq hf_eq; subst hT_eq; subst hf_eq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_youngShapesOfSize_iff,
      Finset.mem_univ, and_true] at hq
    obtain ⟨base, hbase_v, l, hbase_eq, hl_len, hl_pw, hl_ins⟩ :=
      pieriUninsert_horiz_backward lam d (ssytToRows q.snd) (ssytToRows_valid q.snd)
        ((rowsToShape_ssytToRows q.snd).symm ▸ hq.2)
    let T := rowsToSSYT base hbase_v
      ((rowsToShape_parts base hbase_v).trans (congrArg YoungShape.parts hbase_eq))
    let f : Fin d → Fin m := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
    have hofFn : List.ofFn f = l := List.ext_getElem (by rw [List.length_ofFn, hl_len])
      fun i h1 h2 => by simp only [f, List.getElem_ofFn]
    refine ⟨⟨T, f⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hl_pw a.val b.val _ _ hlt
    · exact sigma_rowsToSSYT_surj_eq _
        (by dsimp only [T]; rw [ssytToRows_rowsToSSYT, hofFn, hl_ins])
  · intro p _
    dsimp only
    rw [prod_X_eq_monomial p.fst.val, prod_X_eq_monomial,
      prod_X_finset_eq_monomial Finset.univ p.snd, MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
    ext a
    rw [Finsupp.add_apply, equivFunOnFinite_symm_apply, equivFunOnFinite_symm_apply,
      equivFunOnFinite_symm_apply, ssyt_count_eq_flatten_count p.fst a,
      ssyt_count_eq_flatten_count _ a, ssytToRows_rowsToSSYT,
      pieriInsertList_count (List.ofFn p.snd) (ssytToRows p.fst) a]
    congr 1
    rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, Function.comp_apply, beq_iff_eq]

/-! ##### Vertical Pieri bijection and theorem -/

private theorem pieriInsertList_vert_forward {m : ℕ} :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : IsValidRows rows)
      (l : List (Fin m)) (hlen : l.length = d), l.Pairwise (· > ·) →
      let res := pieriInsertList rows l
      let hv := pieriInsertList_valid l h
      IsVertStrip (rowsToShape rows h) (rowsToShape res hv) d ∧
        (∀ (hd : 0 < d),
          let init := l.dropLast
          let last := l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd))
          let r_last := (pieriInsert (pieriInsertList rows init) last).snd.fst
          r_last = findMaxSkewRow (rowsToShape rows h) (rowsToShape res hv)) := by
  intro d
  induction d with
  | zero =>
    intro rows h l hlen _
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl
    exact ⟨⟨fun _ => ⟨le_rfl, Nat.le_succ _⟩, rfl⟩, fun hd => absurd hd (Nat.not_lt_zero _)⟩
  | succ d' ih =>
    intro rows h l hlen hpw
    obtain ⟨hl_ne, hl_split, hinit_len, hinit_pw, hres_eq, hinc_r, hinc_other, hinc_sz⟩ :=
      pieriInsertList_succ_decomp rows h l hlen hpw
    let init := l.dropLast
    let last := l.getLast hl_ne
    change l = init ++ [last] at hl_split
    change init.length = d' at hinit_len
    change init.Pairwise (· > ·) at hinit_pw
    obtain ⟨hstrip_prev, hmax_prev⟩ := ih rows h init hinit_len hinit_pw
    let mid := pieriInsertList rows init
    have hmid_v : IsValidRows mid := pieriInsertList_valid init h
    change IsVertStrip (rowsToShape rows h) (rowsToShape mid hmid_v) d' at hstrip_prev
    let fin := pieriInsert mid last
    have hfin_v : IsValidRows fin.fst := (pieriInsert_valid_and_col_le mid hmid_v last).1
    change pieriInsertList rows l = fin.fst at hres_eq
    change shapePart (rowsToShape fin.fst hfin_v) fin.snd.fst =
      shapePart (rowsToShape mid hmid_v) fin.snd.fst + 1 at hinc_r
    change ∀ i, i ≠ fin.snd.fst →
      shapePart (rowsToShape fin.fst hfin_v) i =
        shapePart (rowsToShape mid hmid_v) i at hinc_other
    change shapeSize (rowsToShape fin.fst hfin_v) =
      shapeSize (rowsToShape mid hmid_v) + 1 at hinc_sz
    have hr_gt_prev : ∀ (i : ℕ), fin.snd.fst ≤ i →
        shapePart (rowsToShape rows h) i = shapePart (rowsToShape mid hmid_v) i := by
      intro i hi
      cases d' with
      | zero =>
        have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero hinit_len
        have hmid_eq : mid = rows := by simp only [mid, hinit_nil, pieriInsertList]
        simp only [rowsToShape_shapePart, hmid_eq]
      | succ d'' =>
        have hinit_ne : init ≠ [] := List.ne_nil_of_length_pos (by omega)
        let prev_last := init.getLast hinit_ne
        have hmid_eq : mid = (pieriInsert (pieriInsertList rows init.dropLast) prev_last).fst :=
          pieriInsertList_eq_dropLast_getLast rows init hinit_ne
        have hpgt : last < prev_last :=
          (List.pairwise_append.mp (hl_split ▸ hpw)).2.2 prev_last
            (List.getLast_mem hinit_ne) last List.mem_cons_self
        have hbump := pieriInsert_vert_bumping (pieriInsertList rows init.dropLast)
          (pieriInsertList_valid init.dropLast h) hpgt
        have hr_prev_eq : (pieriInsert (pieriInsertList rows init.dropLast) prev_last).snd.fst =
            findMaxSkewRow (rowsToShape rows h) (rowsToShape mid hmid_v) :=
          hmax_prev (Nat.succ_pos d'')
        have hr_gt :
            findMaxSkewRow (rowsToShape rows h) (rowsToShape mid hmid_v) < fin.snd.fst := by
          rw [← hr_prev_eq]; simpa only [fin, hmid_eq] using hbump.1
        exact (findMaxSkewRow_spec hstrip_prev).2.2.1 i (lt_of_lt_of_le hr_gt hi)
    have hstrip_fin : IsVertStrip (rowsToShape rows h) (rowsToShape fin.fst hfin_v) (d' + 1) := by
      refine ⟨fun i => ?_, by rw [hinc_sz, hstrip_prev.2]; omega⟩
      by_cases hi : i = fin.snd.fst
      · rw [hi, hinc_r, ← hr_gt_prev fin.snd.fst le_rfl]
        exact ⟨Nat.le_succ _, le_rfl⟩
      · rw [hinc_other i hi]; exact hstrip_prev.1 i
    have hshape_eq : rowsToShape (pieriInsertList rows l) (pieriInsertList_valid l h) =
        rowsToShape fin.fst hfin_v := by
      apply youngShape_ext; intro k; simp only [rowsToShape_shapePart, hres_eq, fin, mid]
    refine ⟨hshape_eq ▸ hstrip_fin, fun _ => ?_⟩
    rw [hshape_eq]
    have hmax_fin := findMaxSkewRow_spec hstrip_fin
    have hr_le_max :
        fin.snd.fst ≤ findMaxSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) := by
      by_contra hgt
      have heq_r := hmax_fin.2.2.1 fin.snd.fst (not_le.mp hgt)
      rw [hinc_r, ← hr_gt_prev fin.snd.fst le_rfl] at heq_r
      omega
    have hmax_le_r :
        findMaxSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) ≤ fin.snd.fst := by
      by_contra hgt
      have hgt_r : fin.snd.fst < findMaxSkewRow (rowsToShape rows h) (rowsToShape fin.fst hfin_v) :=
        not_le.mp hgt
      have hlt_s := hmax_fin.2.1
      rw [hinc_other _ (ne_of_gt hgt_r), ← hr_gt_prev _ (le_of_lt hgt_r)] at hlt_s
      exact lt_irrefl _ hlt_s
    exact le_antisymm hr_le_max hmax_le_r

private theorem pieriUninsert_vert_backward {m : ℕ} (lam : YoungShape) :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : IsValidRows rows),
      IsVertStrip lam (rowsToShape rows h) d →
      ∃ (base : List (List (Fin m))) (hb : IsValidRows base) (l : List (Fin m)),
        rowsToShape base hb = lam ∧
        l.length = d ∧
        l.Pairwise (· > ·) ∧
        pieriInsertList base l = rows := by
  intro d
  induction d with
  | zero =>
    intro rows h hstrip
    exact ⟨rows, h, [], youngShape_eq_of_part_le_and_size_eq (fun i => (hstrip.1 i).1) hstrip.2,
      rfl, List.Pairwise.nil, rfl⟩
  | succ d' ih =>
    intro rows h hstrip
    let mu := rowsToShape rows h
    change IsVertStrip lam mu (d' + 1) at hstrip
    let r := findMaxSkewRow lam mu
    obtain ⟨hr_lt, hr_skew, hr_max, hr_corner⟩ := findMaxSkewRow_spec hstrip
    change r < mu.parts.length at hr_lt
    change shapePart lam r < shapePart mu r at hr_skew
    change ∀ i, r < i → shapePart lam i = shapePart mu i at hr_max
    change r + 1 = mu.parts.length ∨ shapePart mu (r + 1) < shapePart mu r at hr_corner
    obtain ⟨_, prev, y, hprev_v, hins_prev, hinc_r, hinc_other, hinc_sz⟩ :=
      pieriUninsert_corner_step rows h r hr_lt hr_corner
    change shapePart mu r = shapePart (rowsToShape prev hprev_v) r + 1 at hinc_r
    change ∀ i, i ≠ r → shapePart mu i = shapePart (rowsToShape prev hprev_v) i at hinc_other
    change shapeSize mu = shapeSize (rowsToShape prev hprev_v) + 1 at hinc_sz
    have hfin_eq : (pieriInsert prev y).fst = rows := (Prod.mk.inj hins_prev).1
    have hr_eq : (pieriInsert prev y).snd.fst = r := (Prod.mk.inj (Prod.mk.inj hins_prev).2).1
    have hstrip_prev : IsVertStrip lam (rowsToShape prev hprev_v) d' := by
      refine ⟨fun i => ?_, by have := hstrip.2; omega⟩
      by_cases hi : i = r
      · subst hi
        have h1 := hstrip.1 r
        omega
      · rw [← hinc_other i hi]; exact hstrip.1 i
    obtain ⟨base, hbase_v, l', hbase_eq, hl'_len, hl'_pw, hl'_ins⟩ :=
      ih prev hprev_v hstrip_prev
    have hl_pw : (l' ++ [y]).Pairwise (· > ·) := by
      refine pairwise_append_singleton_of_getLast hl'_len hl'_pw y ?_
      intro d'' hd' hl'_ne
      subst hd'
      let prev_last := l'.getLast hl'_ne
      have hlast_gt : y < prev_last := by
        by_contra hle_y
        have hple : prev_last ≤ y := not_lt.mp hle_y
        let base_mid := pieriInsertList base l'.dropLast
        have hbm_v : IsValidRows base_mid := pieriInsertList_valid l'.dropLast hbase_v
        have hprev_eq : prev = (pieriInsert base_mid prev_last).fst := by
          rw [← hl'_ins]; exact pieriInsertList_eq_dropLast_getLast base l' hl'_ne
        have hhb := pieriInsert_horiz_bumping base_mid hbm_v hple
        have hr_prev_eq : (pieriInsert base_mid prev_last).snd.fst =
            findMaxSkewRow (rowsToShape base hbase_v) (rowsToShape prev hprev_v) := by
          have hf := (pieriInsertList_vert_forward (d'' + 1) base hbase_v l' hl'_len hl'_pw).2
            (Nat.succ_pos d'')
          have hshape_p :
              rowsToShape (pieriInsertList base l') (pieriInsertList_valid l' hbase_v) =
                rowsToShape prev hprev_v := by
            apply youngShape_ext; intro k; simp only [rowsToShape_shapePart, hl'_ins]
          rw [hshape_p] at hf
          exact hf
        have hr_prev_lt_r : (pieriInsert base_mid prev_last).snd.fst < r := by
          rw [hr_prev_eq, hbase_eq]
          have hmax_p := findMaxSkewRow_spec hstrip_prev
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · have hlt_p := hmax_p.2.1
            rw [← heq] at hlt_p
            have h1 := hstrip.1 r
            omega
          · have hlt_p := hmax_p.2.1
            rw [← hinc_other _ (ne_of_gt hgt), ← hr_max _ hgt] at hlt_p
            exact lt_irrefl _ hlt_p
        have hr_le : r ≤ (pieriInsert base_mid prev_last).snd.fst := by
          rw [← hr_eq]
          simpa only [← hprev_eq] using hhb.1
        omega
      exact ⟨hlast_gt, fun _ _ ha => lt_trans hlast_gt ha⟩
    refine ⟨base, hbase_v, l' ++ [y], hbase_eq,
      by rw [List.length_append, List.length_singleton, hl'_len], hl_pw, ?_⟩
    rw [pieriInsertList_append, hl'_ins]
    exact hfin_eq

private theorem finset_sort_ge_spec {m d : ℕ} (s : Finset (Fin m)) (hs : s.card = d) :
    let l := s.sort (· ≥ ·)
    l.length = d ∧ l.Pairwise (· > ·) ∧ ∀ a : Fin m, l.count a = if a ∈ s then 1 else 0 := by
  let l := s.sort (· ≥ ·)
  have hlen : l.length = d := by rw [Finset.length_sort, hs]
  have hnodup : l.Nodup := Finset.sort_nodup s (· ≥ ·)
  have hpw_ge : l.Pairwise (· ≥ ·) := Finset.pairwise_sort s (· ≥ ·)
  have hpw_gt : l.Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hge := List.pairwise_iff_getElem.mp hpw_ge i j hi hj hij
    have hne : l[i]'hi ≠ l[j]'hj :=
      (List.nodup_iff_injective_getElem.mp hnodup).ne
        (show (⟨i, hi⟩ : Fin l.length) ≠ ⟨j, hj⟩ from Fin.ne_of_lt hij)
    exact lt_of_le_of_ne hge (Ne.symm hne)
  refine ⟨hlen, hpw_gt, fun a => ?_⟩
  by_cases ha : a ∈ s
  · dsimp only [l] at hnodup ⊢
    rw [List.Nodup.count hnodup]
    simp only [ha, (Finset.mem_sort (· ≥ ·)).mpr ha, ↓reduceIte]
  · simp only [ha, ↓reduceIte]
    exact List.count_eq_zero.mpr fun h => ha ((Finset.mem_sort (· ≥ ·)).mp h)

private theorem list_sort_ge_toFinset {m : ℕ} (l : List (Fin m)) (hpw : l.Pairwise (· > ·)) :
    l.toFinset.sort (· ≥ ·) = l ∧ l.toFinset.card = l.length := by
  have hnodup : l.Nodup := hpw.imp fun h => ne_of_gt h
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  have hperm : (l.toFinset.sort (· ≥ ·)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup]
    intro a
    rw [Finset.mem_sort, List.mem_toFinset]
  have hpw1 : (l.toFinset.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have hpw2 : l.Pairwise (· ≥ ·) := hpw.imp le_of_lt
  exact ⟨hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpw1 hpw2, hcard⟩

/-- M. Pieri's (1893) vertical rule over every commutative ring `R`. -/
theorem pieri_vertical_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungShape) (d : ℕ) :
    schurMvPoly R m lam * elemSymmMvPoly R m d =
      ∑ mu ∈ (youngShapesOfSize (shapeSize lam + d)).filter (fun mu => IsVertStrip lam mu d),
        schurMvPoly R m mu := by
  unfold schurMvPoly elemSymmMvPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : SemiStdYoungTab lam m, Finset (Fin m)) _ =>
      let rows' := pieriInsertList (ssytToRows p.fst) (p.snd.sort (· ≥ ·))
      have hv' := pieriInsertList_valid (p.snd.sort (· ≥ ·)) (ssytToRows_valid p.fst)
      ⟨rowsToShape rows' hv',
        rowsToSSYT (lam := rowsToShape rows' hv') rows' hv' (rowsToShape_parts rows' hv')⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_filter,
      mem_youngShapesOfSize_iff]
    have hcard : p.snd.card = d := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).2
    obtain ⟨hlen, hpw, _⟩ := finset_sort_ge_spec p.snd hcard
    have hstrip := (pieriInsertList_vert_forward d (ssytToRows p.fst) (ssytToRows_valid p.fst)
      (p.snd.sort (· ≥ ·)) hlen hpw).1
    rw [rowsToShape_ssytToRows] at hstrip
    exact ⟨hstrip.2, hstrip⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hrows_eq : pieriInsertList (ssytToRows p₁.fst) (p₁.snd.sort (· ≥ ·)) =
        pieriInsertList (ssytToRows p₂.fst) (p₂.snd.sort (· ≥ ·)) := by
      have hT_eq :=
        congrArg (fun q : Σ mu : YoungShape, SemiStdYoungTab mu m => ssytToRows q.snd) hEq
      simpa only [ssytToRows_rowsToSSYT] using hT_eq
    obtain ⟨hl1, hpw1, _⟩ :=
      finset_sort_ge_spec p₁.snd (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2).2
    obtain ⟨hl2, hpw2, _⟩ :=
      finset_sort_ge_spec p₂.snd (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2).2
    obtain ⟨hr_eq, hl_eq⟩ := pieriInsertList_inj_of_lastRow lam (· > ·) findMaxSkewRow
      (fun d rows h l hlen hpw hd => (pieriInsertList_vert_forward d rows h l hlen hpw).2 hd)
      d (ssytToRows p₁.fst) (ssytToRows p₂.fst)
      (ssytToRows_valid p₁.fst) (ssytToRows_valid p₂.fst)
      (p₁.snd.sort (· ≥ ·)) (p₂.snd.sort (· ≥ ·))
      (rowsToShape_ssytToRows p₁.fst) (rowsToShape_ssytToRows p₂.fst)
      hl1 hl2 hpw1 hpw2 hrows_eq
    have hT_eq : p₁.fst = p₂.fst := by
      rw [← rowsToSSYT_ssytToRows p₁.fst, ← rowsToSSYT_ssytToRows p₂.fst]
      congr 1
    have hs_eq : p₁.snd = p₂.snd := by
      ext a
      rw [← Finset.mem_sort (· ≥ ·), ← Finset.mem_sort (· ≥ ·), hl_eq]
    cases p₁; cases p₂; simp only at hT_eq hs_eq; subst hT_eq; subst hs_eq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_youngShapesOfSize_iff,
      Finset.mem_univ, and_true] at hq
    obtain ⟨base, hbase_v, l, hbase_eq, hl_len, hl_pw, hl_ins⟩ :=
      pieriUninsert_vert_backward lam d (ssytToRows q.snd) (ssytToRows_valid q.snd)
        ((rowsToShape_ssytToRows q.snd).symm ▸ hq.2)
    let T := rowsToSSYT base hbase_v
      ((rowsToShape_parts base hbase_v).trans (congrArg YoungShape.parts hbase_eq))
    obtain ⟨hsort_eq, hcard_eq⟩ := list_sort_ge_toFinset l hl_pw
    refine ⟨⟨T, l.toFinset⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hcard_eq.trans hl_len⟩
    · exact sigma_rowsToSSYT_surj_eq _
        (by dsimp only [T]; rw [ssytToRows_rowsToSSYT, hsort_eq, hl_ins])
  · intro p hp
    dsimp only
    have hcard : p.snd.card = d := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).2
    obtain ⟨_, _, hcnt⟩ := finset_sort_ge_spec p.snd hcard
    rw [prod_X_eq_monomial p.fst.val, prod_X_eq_monomial,
      prod_X_finset_eq_monomial p.snd (fun x => x), MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
    ext a
    rw [Finsupp.add_apply, equivFunOnFinite_symm_apply, equivFunOnFinite_symm_apply,
      equivFunOnFinite_symm_apply, ssyt_count_eq_flatten_count p.fst a,
      ssyt_count_eq_flatten_count _ a, ssytToRows_rowsToSSYT,
      pieriInsertList_count (p.snd.sort (· ≥ ·)) (ssytToRows p.fst) a, hcnt a]
    congr 1
    by_cases ha : a ∈ p.snd
    · have hfilt : (p.snd.filter fun c => c = a) = {a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨ha, rfl⟩⟩
      rw [hfilt, Finset.card_singleton, ite_eq_left_iff.mpr fun h => absurd ha h]
    · have hfilt : (p.snd.filter fun c => c = a) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => ha (h.2 ▸ h.1)
      rw [hfilt, Finset.card_empty, ite_eq_right_iff.mpr fun h => absurd h ha]

/-- Dominance partial order `mu ⊴ lam` (`mu` is dominated by `lam`) on Young shapes of equal
size. -/
def DominatedByShape (mu lam : YoungShape) : Prop :=
  shapeSize mu = shapeSize lam ∧
    ∀ k : ℕ, (∑ i ∈ Finset.range k, shapePart mu i) ≤ ∑ i ∈ Finset.range k, shapePart lam i

/-- C. Kostka's (1882) number `K_{λ, μ}` counting semistandard Young tableaux of shape `λ` and
content `μ`. -/
def kostkaNum (lam mu : YoungShape) : ℕ :=
  ((semiStdYoungTabFinset lam mu.parts.length).filter fun T =>
    ∀ a : Fin mu.parts.length,
      (Finset.univ.filter fun c : YoungBox lam => T c = a).card = shapePart mu a.val).card

/-- Kostka unitriangularity: `K_{λ, λ} = 1` and `K_{λ, μ} ≠ 0 → μ ⊴ λ`. -/
theorem kostkaNum_diag_and_dominatedBy (lam mu : YoungShape) :
    kostkaNum lam lam = 1 ∧ (kostkaNum lam mu ≠ 0 → DominatedByShape mu lam) := by
  constructor
  · unfold kostkaNum
    obtain ⟨T₀, hT₀_val, hT₀_wt⟩ :=
      canonical_ssyt_exists (lam := lam) (m := lam.parts.length) le_rfl
    have hT₀_mem : T₀.val ∈ (semiStdYoungTabFinset lam lam.parts.length).filter fun T =>
        ∀ a : Fin lam.parts.length,
          (Finset.univ.filter fun c : YoungBox lam => T c = a).card = shapePart lam a.val :=
      Finset.mem_filter.mpr ⟨T₀.prop, hT₀_wt⟩
    rw [Finset.card_eq_one]
    refine ⟨T₀.val, ?_⟩
    ext T
    rw [Finset.mem_singleton]
    constructor
    · intro hT
      rw [Finset.mem_filter, mem_semiStdYoungTabFinset_iff] at hT
      funext c
      exact Fin.ext ((ssyt_eq_canonical_of_weight le_rfl hT.1 hT.2 c).trans (hT₀_val c).symm)
    · rintro rfl
      exact hT₀_mem
  · intro hne
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter, mem_semiStdYoungTabFinset_iff] at hT
    obtain ⟨hssyt, hwt⟩ := hT
    have hprefix : ∀ k : ℕ,
        (∑ i ∈ Finset.range k, shapePart mu i) ≤ ∑ i ∈ Finset.range k, shapePart lam i := by
      intro k
      let S_lt := Finset.univ.filter fun c : YoungBox lam => (T c).val < k
      let S_row := Finset.univ.filter fun c : YoungBox lam => c.val.fst < k
      have hsub : S_lt ⊆ S_row := by
        intro c hc
        simp only [S_lt, S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact lt_of_le_of_lt (ssyt_row_le_val hssyt c) hc
      have hcard_lt : S_lt.card = ∑ i ∈ Finset.range k, shapePart mu i := by
        have hpart : S_lt = (Finset.univ.filter fun a : Fin mu.parts.length => a.val < k).biUnion
            fun a => Finset.univ.filter fun c : YoungBox lam => T c = a := by
          ext c
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun h => ⟨T c, h, rfl⟩, fun ⟨a, ha, hEq⟩ => hEq ▸ ha⟩
        rw [hpart, Finset.card_biUnion]
        · have hsum_fin : (∑ a ∈ Finset.univ.filter fun a : Fin mu.parts.length => a.val < k,
              (Finset.univ.filter fun c : YoungBox lam => T c = a).card) =
              ∑ a ∈ Finset.univ.filter fun a : Fin mu.parts.length => a.val < k,
                shapePart mu a.val :=
            Finset.sum_congr rfl fun a _ => hwt a
          rw [hsum_fin]
          have hrange : (∑ a ∈ Finset.univ.filter fun a : Fin mu.parts.length => a.val < k,
              shapePart mu a.val) =
              ∑ i ∈ Finset.range (min k mu.parts.length), shapePart mu i := by
            refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              rw [Finset.mem_range]; exact lt_min ha a.isLt
            · intro _ _ _ _ h; exact Fin.ext h
            · intro i hi
              rw [Finset.mem_range, lt_min_iff] at hi
              exact ⟨⟨i, hi.2⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi.1, rfl⟩
          rw [hrange]
          refine Finset.sum_subset (Finset.range_mono (min_le_left k mu.parts.length))
            fun i hi1 hi2 => ?_
          rw [Finset.mem_range] at hi1 hi2
          exact shapePart_eq_zero_of_ge mu (by omega)
        · intro a₁ _ a₂ _ hne'
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
          exact hne' (hc1.symm.trans hc2)
      have hcard_row : S_row.card = ∑ i ∈ Finset.range k, shapePart lam i := by
        have hpart : S_row = (Finset.range k).biUnion fun i =>
            Finset.univ.filter fun c : YoungBox lam => c.val.fst = i := by
          ext c
          simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range]
          exact ⟨fun h => ⟨c.val.fst, h, rfl⟩, fun ⟨i, hi, hEq⟩ => hEq ▸ hi⟩
        rw [hpart, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun i _ => card_youngBox_row_eq i
        · intro i₁ _ i₂ _ hne'
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
          exact hne' (hc1.symm.trans hc2)
      rw [← hcard_lt, ← hcard_row]
      exact Finset.card_le_card hsub
    refine ⟨?_, hprefix⟩
    have hcard_tot : shapeSize lam = ∑ a : Fin mu.parts.length,
        (Finset.univ.filter fun c : YoungBox lam => T c = a).card := by
      rw [← card_youngCells lam, ← Fintype.card_coe]
      have huniv : (Finset.univ : Finset (YoungBox lam)) =
          Finset.univ.biUnion fun a : Fin mu.parts.length =>
            Finset.univ.filter fun c : YoungBox lam => T c = a := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨T c, rfl⟩
      rw [← Finset.card_univ]
      conv_lhs => rw [huniv]
      exact Finset.card_biUnion fun a₁ _ a₂ _ hne' => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        exact hne' (hc1.symm.trans hc2)
    have hmu_tot : shapeSize mu = ∑ a : Fin mu.parts.length, shapePart mu a.val := by
      rw [shapeSize_eq_sum_range mu le_rfl]
      exact (Fin.sum_univ_eq_sum_range (shapePart mu) mu.parts.length).symm
    rw [hmu_tot, hcard_tot]
    exact Finset.sum_congr rfl fun a _ => (hwt a).symm

/-- Young shapes with at most `m` rows (`lam.parts.length ≤ m`). -/
abbrev BoundedYoungShape (m : ℕ) : Type :=
  { lam : YoungShape // lam.parts.length ≤ m }

/-- `R`-submodule of `S_m`-symmetric polynomials in `MvPolynomial (Fin m) R`. -/
noncomputable def symmMvSubmodule (R : Type u) [CommRing R] (m : ℕ) :
    Submodule R (MvPolynomial (Fin m) R) where
  carrier := { f | ∀ σ : Equiv.Perm (Fin m), MvPolynomial.rename σ f = f }
  zero_mem' σ := map_zero (MvPolynomial.rename σ)
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  smul_mem' r _ hf σ := by rw [AlgHom.map_smul_of_tower, hf σ]

/-- Exact membership specification for `symmMvSubmodule`. -/
theorem mem_symmMvSubmodule_iff {R : Type u} [CommRing R] {m : ℕ} (f : MvPolynomial (Fin m) R) :
    f ∈ symmMvSubmodule R m ↔ ∀ σ : Equiv.Perm (Fin m), MvPolynomial.rename σ f = f :=
  Iff.rfl

/-! #### Private monomial basis and lex-unitriangular Schur basis inversion -/

private def finsuppToBoundedShape {m : ℕ} (d : Fin m →₀ ℕ) : BoundedYoungShape m :=
  let raw : List ℕ := List.ofFn fun i : Fin m => d (Tuple.sortDesc (fun j : Fin m => d j) i)
  let parts : List ℕ := raw.filter fun x => decide (1 ≤ x)
  have hraw_sorted : raw.Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [raw, List.getElem_ofFn]
    exact Tuple.antitone_sortDesc (fun k : Fin m => d k) (le_of_lt hij)
  ⟨{ parts := parts
     sorted := hraw_sorted.filter _
     pos := fun r hr => by
       have := (List.mem_filter.mp hr).2
       simpa only [decide_eq_true_eq] using this },
   by
     have hlen : parts.length ≤ raw.length := List.length_filter_le _ _
     simpa only [raw, List.length_ofFn] using hlen⟩

private noncomputable def boundedShapeToFinsupp {m : ℕ} (lam : BoundedYoungShape m) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m => shapePart lam.val i.val

private theorem finsuppToBoundedShape_parts_getElem {m : ℕ} (d : Fin m →₀ ℕ) (i : Fin m) :
    shapePart (finsuppToBoundedShape d).val i.val =
      d (Tuple.sortDesc (fun j : Fin m => d j) i) := by
  let g : Fin m → ℕ := fun j => d (Tuple.sortDesc (fun k : Fin m => d k) j)
  have hanti : Antitone g := Tuple.antitone_sortDesc (fun k : Fin m => d k)
  let raw : List ℕ := List.ofFn g
  have hprefix : ∀ (l : List ℕ), l.Pairwise (fun a b => b ≤ a) →
      l = (l.filter fun x => decide (1 ≤ x)) ++ List.replicate (l.count 0) 0 := by
    intro l hpw
    induction l with
    | nil => rfl
    | cons a t ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
      by_cases ha : 1 ≤ a
      · have ha0 : (a == 0) = false := beq_false_of_ne (by omega)
        have hdec : decide (1 ≤ a) = true := decide_eq_true ha
        rw [List.filter_cons_of_pos (p := fun x => decide (1 ≤ x)) hdec, List.count_cons, ha0]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.cons_append]
        exact congrArg (a :: ·) (ih htail)
      · have ha0 : a = 0 := by omega
        subst ha0
        have hall0 : ∀ x ∈ t, x = 0 := fun x hx => Nat.le_zero.mp (hhead x hx)
        have hfilt : (t.filter fun x => decide (1 ≤ x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [hall0 x hx]
          decide
        have hcnt : t.count 0 = t.length := by
          rw [List.count_eq_length]
          intro x hx
          exact (hall0 x hx).symm
        have ht_rep : t = List.replicate t.length 0 :=
          List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
        rw [List.filter_cons_of_neg (p := fun x => decide (1 ≤ x)) (by decide), hfilt,
          List.count_cons, beq_self_eq_true, hcnt]
        simp only [↓reduceIte, List.nil_append, List.replicate_succ]
        exact congrArg (0 :: ·) ht_rep
  have hraw_sorted : raw.Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [raw, List.getElem_ofFn]
    exact hanti (le_of_lt hab)
  have hsplit := hprefix raw hraw_sorted
  have hi_raw : raw[i.val]'(by simp only [raw, List.length_ofFn]; exact i.isLt) = g i := by
    simp only [raw, List.getElem_ofFn]
  have hgetD : raw.getD i.val 0 = (raw.filter fun x => decide (1 ≤ x)).getD i.val 0 := by
    conv_lhs => rw [hsplit]
    by_cases hlt : i.val < (raw.filter fun x => decide (1 ≤ x)).length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hge : (raw.filter fun x => decide (1 ≤ x)).length ≤ i.val := not_lt.mp hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
        List.getElem?_append_right hge]
      let k := (raw.filter fun x => decide (1 ≤ x)).length
      cases hrep : (List.replicate (raw.count 0) 0)[i.val - k]? with
      | none => rfl
      | some v =>
        have hmem := List.mem_of_getElem? hrep
        exact List.eq_of_mem_replicate hmem
  change (raw.filter fun x => decide (1 ≤ x)).getD i.val 0 = g i
  rw [← hgetD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [raw, List.length_ofFn]; exact i.isLt), Option.getD_some]
  exact hi_raw

private theorem finsuppToBoundedShape_boundedShapeToFinsupp {m : ℕ} (lam : BoundedYoungShape m) :
    finsuppToBoundedShape (boundedShapeToFinsupp lam) = lam := by
  apply Subtype.ext
  apply youngShape_ext
  intro i
  by_cases hi : i < m
  · have h := finsuppToBoundedShape_parts_getElem (boundedShapeToFinsupp lam) ⟨i, hi⟩
    rw [h]
    have hanti : Antitone (fun j : Fin m => (boundedShapeToFinsupp lam) j) := by
      intro a b hab
      simp only [boundedShapeToFinsupp, equivFunOnFinite_symm_apply]
      exact shapePart_antitone lam.val hab
    have heq := congrFun (Tuple.unique_antitone
      (f := fun j : Fin m => (boundedShapeToFinsupp lam) j)
      (σ := Tuple.sortDesc (fun j : Fin m => (boundedShapeToFinsupp lam) j)) (τ := 1)
      (Tuple.antitone_sortDesc _) hanti) ⟨i, hi⟩
    simpa only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, boundedShapeToFinsupp,
      equivFunOnFinite_symm_apply] using heq
  · rw [shapePart_eq_zero_of_ge _ (le_trans (finsuppToBoundedShape _).prop (not_lt.mp hi)),
      shapePart_eq_zero_of_ge _ (le_trans lam.prop (not_lt.mp hi))]

private theorem finsuppToBoundedShape_equivMapDomain {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m →₀ ℕ) :
    finsuppToBoundedShape (d.equivMapDomain σ) = finsuppToBoundedShape d := by
  apply Subtype.ext
  apply youngShape_ext
  intro i
  by_cases hi : i < m
  · rw [finsuppToBoundedShape_parts_getElem _ ⟨i, hi⟩,
      finsuppToBoundedShape_parts_getElem _ ⟨i, hi⟩]
    have hfun : (fun j : Fin m => (d.equivMapDomain σ) j) = (fun j => d j) ∘ σ.symm := by
      funext j
      exact Finsupp.equivMapDomain_apply σ d j
    have heq := Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc (f := fun j => d j) (σ := σ.symm)
    have h1 := congrFun heq ⟨i, hi⟩
    dsimp only [Function.comp_apply] at h1
    rw [← h1]
    have hsort : Tuple.sortDesc (fun j : Fin m => (d.equivMapDomain σ) j) =
        Tuple.sortDesc ((fun j => d j) ∘ σ.symm) := congrArg Tuple.sortDesc hfun
    rw [hsort]
    exact Finsupp.equivMapDomain_apply σ d _
  · rw [shapePart_eq_zero_of_ge _ (le_trans (finsuppToBoundedShape _).prop (not_lt.mp hi)),
      shapePart_eq_zero_of_ge _ (le_trans (finsuppToBoundedShape _).prop (not_lt.mp hi))]

private theorem exists_perm_equivMapDomain_of_shape_eq {m : ℕ} (d : Fin m →₀ ℕ) :
    ∃ σ : Equiv.Perm (Fin m),
      (boundedShapeToFinsupp (finsuppToBoundedShape d)).equivMapDomain σ = d := by
  let τ := Tuple.sortDesc (fun j : Fin m => d j)
  refine ⟨τ, ?_⟩
  ext j
  rw [Finsupp.equivMapDomain_apply]
  change shapePart (finsuppToBoundedShape d).val (τ.symm j).val = d j
  rw [finsuppToBoundedShape_parts_getElem]
  simp only [τ, Equiv.apply_symm_apply]

private theorem finsuppToBoundedShape_sum {m : ℕ} (d : Fin m →₀ ℕ) :
    shapeSize (finsuppToBoundedShape d).val = ∑ i : Fin m, d i := by
  rw [shapeSize_eq_sum_range _ (finsuppToBoundedShape d).prop,
    ← Fin.sum_univ_eq_sum_range]
  have h1 : (∑ i : Fin m, shapePart (finsuppToBoundedShape d).val i.val) =
      ∑ i : Fin m, d (Tuple.sortDesc (fun j : Fin m => d j) i) :=
    Finset.sum_congr rfl fun i _ => finsuppToBoundedShape_parts_getElem d i
  rw [h1]
  exact Equiv.sum_comp (Tuple.sortDesc (fun j : Fin m => d j)) fun j => d j

private noncomputable def monomOrbit {m : ℕ} (lam : BoundedYoungShape m) :
    Finset (Fin m →₀ ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin m) => (boundedShapeToFinsupp lam).equivMapDomain σ

private theorem mem_monomOrbit_iff {m : ℕ} (lam : BoundedYoungShape m) (d : Fin m →₀ ℕ) :
    d ∈ monomOrbit lam ↔ finsuppToBoundedShape d = lam := by
  simp only [monomOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [finsuppToBoundedShape_equivMapDomain, finsuppToBoundedShape_boundedShapeToFinsupp]
  · rintro rfl
    exact exists_perm_equivMapDomain_of_shape_eq d

private noncomputable def monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungShape m) : MvPolynomial (Fin m) R :=
  ∑ d ∈ monomOrbit lam, MvPolynomial.monomial d (1 : R)

private theorem coeff_monomSymmPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungShape m) (d : Fin m →₀ ℕ) :
    (monomSymmPoly R m lam).coeff d =
      if finsuppToBoundedShape d = lam then 1 else 0 := by
  unfold monomSymmPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hd : finsuppToBoundedShape d = lam
  · have hdmem : d ∈ monomOrbit lam := (mem_monomOrbit_iff lam d).mpr hd
    simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single d]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
    · intro e _ hne
      simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    · intro hnot; exact absurd hdmem hnot
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e ≠ d := fun hEq => hd (hEq ▸ (mem_monomOrbit_iff lam e).mp he)
    simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]

private theorem monomSymmPoly_mem_symm (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungShape m) :
    monomSymmPoly R m lam ∈ symmMvSubmodule R m := by
  intro σ
  unfold monomSymmPoly
  rw [map_sum]
  refine Finset.sum_equiv
    { toFun := fun d => d.equivMapDomain σ
      invFun := fun d => d.equivMapDomain σ.symm
      left_inv := fun d => by
        ext j; simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      right_inv := fun d => by
        ext j; simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply] }
    (fun d => by
      simp only [Equiv.coe_fn_mk, mem_monomOrbit_iff, finsuppToBoundedShape_equivMapDomain])
    fun d _ => by
      rw [MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]
      rfl

private theorem rename_coeff_eq {R : Type u} [CommRing R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (f : MvPolynomial (Fin m) R) (d : Fin m →₀ ℕ) :
    (MvPolynomial.rename σ f).coeff (d.equivMapDomain σ) = f.coeff d := by
  have hmap : d.equivMapDomain σ = Finsupp.mapDomain σ d := by
    ext j; rw [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply]
  rw [hmap]
  exact MvPolynomial.coeff_rename_mapDomain σ σ.injective f d

private theorem symm_eq_sum_monomSymmPoly {R : Type u} [CommRing R] {m : ℕ}
    {f : MvPolynomial (Fin m) R} (hf : f ∈ symmMvSubmodule R m) :
    f = ∑ lam ∈ f.support.image finsuppToBoundedShape,
      f.coeff (boundedShapeToFinsupp lam) • monomSymmPoly R m lam := by
  ext d
  rw [MvPolynomial.coeff_sum]
  let lam₀ := finsuppToBoundedShape d
  have hcoeff_eq : f.coeff (boundedShapeToFinsupp lam₀) = f.coeff d := by
    obtain ⟨σ, hσ⟩ := exists_perm_equivMapDomain_of_shape_eq d
    have h1 := rename_coeff_eq σ f (boundedShapeToFinsupp lam₀)
    rw [hσ, hf σ] at h1
    exact h1.symm
  by_cases hmem : lam₀ ∈ f.support.image finsuppToBoundedShape
  · rw [Finset.sum_eq_single lam₀]
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_monomSymmPoly]
      simp only [lam₀, ↓reduceIte, smul_eq_mul, mul_one]
      exact hcoeff_eq.symm
    · intro lam _ hne
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_monomSymmPoly]
      simp only [lam₀, Ne.symm hne, ↓reduceIte, smul_zero]
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff d = 0 := by
      by_contra hnz
      have hd_supp : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hnz
      exact hmem (Finset.mem_image_of_mem finsuppToBoundedShape hd_supp)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun lam hlam => ?_
    have hne : lam₀ ≠ lam := fun hEq => hmem (hEq ▸ hlam)
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_monomSymmPoly]
    simp only [lam₀, hne, ↓reduceIte, smul_zero]

private theorem coeff_schurMvPoly_eq_kostka (R : Type u) [CommRing R] (m : ℕ)
    (lam mu : BoundedYoungShape m) :
    (schurMvPoly R m lam.val).coeff (boundedShapeToFinsupp mu) =
      (kostkaNum lam.val mu.val : R) := by
  unfold schurMvPoly
  rw [MvPolynomial.coeff_sum]
  have h1 : (∑ T : SemiStdYoungTab lam.val m,
      (∏ c : YoungBox lam.val, (MvPolynomial.X (T.val c) : MvPolynomial (Fin m) R)).coeff
        (boundedShapeToFinsupp mu)) =
      ((Finset.univ.filter fun T : SemiStdYoungTab lam.val m =>
        ∀ a : Fin m, (Finset.univ.filter fun c : YoungBox lam.val => T.val c = a).card =
          shapePart mu.val a.val).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.equivFunOnFinite.symm fun a : Fin m =>
        (Finset.univ.filter fun c : YoungBox lam.val => T.val c = a).card) =
        boundedShapeToFinsupp mu ↔
        ∀ a : Fin m, (Finset.univ.filter fun c : YoungBox lam.val => T.val c = a).card =
          shapePart mu.val a.val := by
      constructor
      · intro h a
        have ha := congrArg (fun d : Fin m →₀ ℕ => d a) h
        simpa only [boundedShapeToFinsupp, equivFunOnFinite_symm_apply] using ha
      · intro h
        ext a
        simpa only [boundedShapeToFinsupp, equivFunOnFinite_symm_apply] using h a
    by_cases hcond : ∀ a : Fin m,
        (Finset.univ.filter fun c : YoungBox lam.val => T.val c = a).card = shapePart mu.val a.val
    · have h1' : (Finsupp.equivFunOnFinite.symm fun a : Fin m =>
          (Finset.univ.filter fun c : YoungBox lam.val => T.val c = a).card) =
          boundedShapeToFinsupp mu := hiff.mpr hcond
      rw [ite_eq_left_iff.mpr (fun h => absurd h1' h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      simp only [Nat.cast_one]
    · have h1' : (Finsupp.equivFunOnFinite.symm fun a : Fin m =>
          (Finset.univ.filter fun c : YoungBox lam.val => T.val c = a).card) ≠
          boundedShapeToFinsupp mu := mt hiff.mp hcond
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1'),
        ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      simp only [Nat.cast_zero]
  rw [h1]
  congr 1
  unfold kostkaNum
  refine Finset.card_bij
    (fun T hT => fun c =>
      ⟨(T.val c).val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        by_contra hge
        have hzero :
            (Finset.univ.filter fun x : YoungBox lam.val => T.val x = T.val c).card = 0 := by
          rw [hT (T.val c)]
          exact shapePart_eq_zero_of_ge mu.val (not_lt.mp hge)
        have hpos :
            0 < (Finset.univ.filter fun x : YoungBox lam.val => T.val x = T.val c).card :=
          Finset.card_pos.mpr ⟨c, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
        omega⟩)
    ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    rw [mem_semiStdYoungTabFinset_iff]
    have hssyt := (mem_semiStdYoungTabFinset_iff _).mp T.prop
    refine ⟨⟨fun a b hr hc => hssyt.1 a b hr hc, fun a b hr hc => hssyt.2 a b hr hc⟩, fun a => ?_⟩
    let a' : Fin m := ⟨a.val, lt_of_lt_of_le a.isLt mu.prop⟩
    have hEq_filt : (Finset.univ.filter fun c : YoungBox lam.val =>
        (⟨(T.val c).val, by
          by_contra hge
          have hzero :
              (Finset.univ.filter fun x : YoungBox lam.val => T.val x = T.val c).card = 0 := by
            rw [hT (T.val c)]
            exact shapePart_eq_zero_of_ge mu.val (not_lt.mp hge)
          have hpos :
              0 < (Finset.univ.filter fun x : YoungBox lam.val => T.val x = T.val c).card :=
            Finset.card_pos.mpr ⟨c, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
          omega⟩ : Fin mu.val.parts.length) = a) =
        Finset.univ.filter fun c : YoungBox lam.val => T.val c = a' := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, a']
    rw [hEq_filt]
    exact hT a'
  · intro T₁ _ T₂ _ hEq
    apply Subtype.ext
    funext c
    have hc := congrFun hEq c
    exact Fin.ext (congrArg (fun x : Fin mu.val.parts.length => x.val) hc)
  · intro U hU
    rw [Finset.mem_filter, mem_semiStdYoungTabFinset_iff] at hU
    let T_fn : YoungBox lam.val → Fin m := fun c => ⟨(U c).val, lt_of_lt_of_le (U c).isLt mu.prop⟩
    have hT_ssyt : IsSemiStdYoungTab T_fn :=
      ⟨fun a b hr hc => hU.1.1 a b hr hc, fun a b hr hc => hU.1.2 a b hr hc⟩
    refine ⟨⟨T_fn, (mem_semiStdYoungTabFinset_iff _).mpr hT_ssyt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a
      by_cases ha : a.val < mu.val.parts.length
      · have hEq_filt : (Finset.univ.filter fun c : YoungBox lam.val => T_fn c = a) =
            Finset.univ.filter fun c : YoungBox lam.val => U c = ⟨a.val, ha⟩ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, T_fn]
        rw [hEq_filt]
        exact hU.2 ⟨a.val, ha⟩
      · rw [shapePart_eq_zero_of_ge mu.val (not_lt.mp ha), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro c _ hEq
        have hlt := (U c).isLt
        have hval := congrArg Fin.val hEq
        dsimp only [T_fn] at hval
        omega
    · funext c
      exact Fin.ext rfl

private def decListLex : ∀ (l₁ l₂ : List ℕ), Decidable (List.Lex (· < ·) l₁ l₂)
  | [], [] => isFalse (fun h => nomatch h)
  | [], _ :: _ => isTrue .nil
  | _ :: _, [] => isFalse (fun h => nomatch h)
  | a :: t₁, b :: t₂ =>
    if hlt : a < b then isTrue (.rel hlt)
    else if heq : a = b then
      match decListLex t₁ t₂ with
      | isTrue h => isTrue (heq ▸ .cons h)
      | isFalse h => isFalse fun hlex => by
        cases hlex with
        | rel h' => exact hlt h'
        | cons h' => exact h h'
    else isFalse fun hlex => by
      cases hlex with
      | rel h' => exact hlt h'
      | cons _ => exact heq rfl

private def shapeLexLt (a b : YoungShape) : Prop :=
  List.Lex (· < ·) a.parts b.parts

private instance instDecidableShapeLexLt (a b : YoungShape) : Decidable (shapeLexLt a b) :=
  decListLex a.parts b.parts

private theorem shapeLexLt_irrefl (a : YoungShape) : ¬ shapeLexLt a a := by
  have aux : ∀ l : List ℕ, ¬ List.Lex (· < ·) l l := by
    intro l
    induction l with
    | nil => intro h; exact nomatch h
    | cons _ t ih =>
      intro h
      cases h with
      | rel hlt => exact lt_irrefl _ hlt
      | cons ht => exact ih ht
  exact aux a.parts

private theorem shapeLexLt_trans {a b c : YoungShape}
    (h1 : shapeLexLt a b) (h2 : shapeLexLt b c) : shapeLexLt a c := by
  have aux : ∀ l₁ l₂ l₃ : List ℕ,
      List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ l₃ h12 h23
      cases h12
      cases h23 <;> exact .nil
    | cons x t₁ ih =>
      intro l₂ l₃ h12 h23
      cases h12 with
      | rel hxy =>
        cases h23 with
        | rel hyz => exact .rel (lt_trans hxy hyz)
        | cons _ => exact .rel hxy
      | cons ht12 =>
        cases h23 with
        | rel hyz => exact .rel hyz
        | cons ht23 => exact .cons (ih _ _ ht12 ht23)
  exact aux a.parts b.parts c.parts h1 h2

private theorem shapeLexLt_trichotomy (a b : YoungShape) :
    shapeLexLt a b ∨ a = b ∨ shapeLexLt b a := by
  have aux : ∀ l₁ l₂ : List ℕ, List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂
      cases l₂ with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl .nil
    | cons x t₁ ih =>
      intro l₂
      cases l₂ with
      | nil => exact Or.inr (Or.inr .nil)
      | cons y t₂ =>
        rcases lt_trichotomy x y with h | rfl | h
        · exact Or.inl (.rel h)
        · rcases ih t₂ with h' | rfl | h'
          · exact Or.inl (.cons h')
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (.cons h'))
        · exact Or.inr (Or.inr (.rel h))
  rcases aux a.parts b.parts with h | heq | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (youngShape_ext fun _ => by simp only [shapePart, heq]))
  · exact Or.inr (Or.inr h)

private theorem shapeLexLt_of_dominatedBy_ne {mu lam : YoungShape}
    (hdom : DominatedByShape mu lam) (hne : mu ≠ lam) :
    shapeLexLt mu lam := by
  have hex : ∃ i, shapePart mu i ≠ shapePart lam i := by
    by_contra hno
    push Not at hno
    exact hne (youngShape_ext hno)
  let k := Nat.find hex
  have hk_ne : shapePart mu k ≠ shapePart lam k := Nat.find_spec hex
  have hk_eq : ∀ i < k, shapePart mu i = shapePart lam i := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hsum_eq : (∑ i ∈ Finset.range k, shapePart mu i) =
      ∑ i ∈ Finset.range k, shapePart lam i :=
    Finset.sum_congr rfl fun i hi => hk_eq i (Finset.mem_range.mp hi)
  have hsum_le := hdom.2 (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq] at hsum_le
  have hk_lt : shapePart mu k < shapePart lam k := by omega
  have haux : ∀ (l₁ l₂ : List ℕ) (n : ℕ),
      (∀ i < n, l₁.getD i 0 = l₂.getD i 0) →
      l₁.getD n 0 < l₂.getD n 0 →
      (∀ x ∈ l₁, 1 ≤ x) → (∀ x ∈ l₂, 1 ≤ x) →
      List.Lex (· < ·) l₁ l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ n _ hlt _ _
      cases l₂ with
      | nil => simp only [List.getD_nil] at hlt; omega
      | cons _ _ => exact List.Lex.nil
    | cons a t₁ ih =>
      intro l₂ n heq hlt hpos1 hpos2
      cases l₂ with
      | nil =>
        cases n with
        | zero => simp only [List.getD_cons_zero, List.getD_nil] at hlt; omega
        | succ n' =>
          have h0 := heq 0 (Nat.succ_pos n')
          simp only [List.getD_cons_zero, List.getD_nil] at h0
          have ha := hpos1 a List.mem_cons_self
          omega
      | cons b t₂ =>
        cases n with
        | zero =>
          simp only [List.getD_cons_zero] at hlt
          exact List.Lex.rel hlt
        | succ n' =>
          have h0 := heq 0 (Nat.succ_pos n')
          simp only [List.getD_cons_zero] at h0
          subst h0
          refine List.Lex.cons (ih t₂ n' (fun i hi => ?_) ?_
            (fun x hx => hpos1 x (List.mem_cons_of_mem a hx))
            (fun x hx => hpos2 x (List.mem_cons_of_mem a hx)))
          · have := heq (i + 1) (Nat.succ_lt_succ hi)
            simpa only [List.getD_cons_succ] using this
          · simpa only [List.getD_cons_succ] using hlt
  exact haux mu.parts lam.parts k hk_eq hk_lt mu.pos lam.pos

private def boundedShapesOfSize (m d : ℕ) : Finset (BoundedYoungShape m) :=
  let F := (youngShapesOfSize d).filter fun x : YoungShape => x.parts.length ≤ m
  F.attach.map
    ⟨fun x : {y // y ∈ F} => (⟨x.val, (Finset.mem_filter.mp x.prop).2⟩ : BoundedYoungShape m),
      fun _ _ h => Subtype.ext (congrArg (fun z : BoundedYoungShape m => z.val) h)⟩

private theorem mem_boundedShapesOfSize_iff {m d : ℕ} (mu : BoundedYoungShape m) :
    mu ∈ boundedShapesOfSize m d ↔ shapeSize mu.val = d := by
  unfold boundedShapesOfSize
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, _⟩, hEq⟩
    have hxval : x = mu.val := congrArg (fun z : BoundedYoungShape m => z.val) hEq
    rw [← hxval]
    exact (mem_youngShapesOfSize_iff d x).mp hx
  · intro hsz
    exact ⟨mu.val, ⟨(mem_youngShapesOfSize_iff d mu.val).mpr hsz, mu.prop⟩, Subtype.ext rfl⟩

private theorem schurMvPoly_support_image_subset (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungShape m) :
    (schurMvPoly R m lam.val).support.image finsuppToBoundedShape ⊆
      boundedShapesOfSize m (shapeSize lam.val) := by
  intro mu hmu
  simp only [Finset.mem_image, MvPolynomial.mem_support_iff] at hmu
  obtain ⟨d, hd, rfl⟩ := hmu
  rw [mem_boundedShapesOfSize_iff, finsuppToBoundedShape_sum]
  obtain ⟨T, hTnz⟩ : ∃ T : SemiStdYoungTab lam.val m,
      (∏ c : YoungBox lam.val,
        (MvPolynomial.X (T.val c) : MvPolynomial (Fin m) R)).coeff d ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hd
    unfold schurMvPoly
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun T _ => hno T
  rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial] at hTnz
  split_ifs at hTnz with hEq
  · rw [← hEq]
    have hsum_wt : (∑ i : Fin m,
        (Finset.univ.filter fun c : YoungBox lam.val => T.val c = i).card) =
        shapeSize lam.val := by
      rw [← card_youngCells lam.val, ← Fintype.card_coe]
      have huniv : (Finset.univ : Finset (YoungBox lam.val)) =
          Finset.univ.biUnion fun a : Fin m =>
            Finset.univ.filter fun c : YoungBox lam.val => T.val c = a := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨T.val c, rfl⟩
      rw [← Finset.card_univ]
      conv_rhs => rw [huniv]
      exact (Finset.card_biUnion fun a₁ _ a₂ _ hne' => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        exact hne' (hc1.symm.trans hc2)).symm
    simpa only [equivFunOnFinite_symm_apply] using hsum_wt
  · exact absurd rfl hTnz

private theorem schurMvPoly_eq_monom_plus_lower (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungShape m) :
    schurMvPoly R m lam.val =
      monomSymmPoly R m lam +
        ∑ mu ∈ (boundedShapesOfSize m (shapeSize lam.val)).filter
            (fun mu => decide (shapeLexLt mu.val lam.val)),
          (kostkaNum lam.val mu.val : R) • monomSymmPoly R m mu := by
  let S := boundedShapesOfSize m (shapeSize lam.val)
  have hsymm : schurMvPoly R m lam.val ∈ symmMvSubmodule R m :=
    (schurMvPoly_rename_perm_and_eq_zero_iff R m lam.val).1
  have hexp := symm_eq_sum_monomSymmPoly hsymm
  have hsupp_sub : (schurMvPoly R m lam.val).support.image finsuppToBoundedShape ⊆ S :=
    schurMvPoly_support_image_subset R m lam
  have hexpS : schurMvPoly R m lam.val =
      ∑ mu ∈ S, (kostkaNum lam.val mu.val : R) • monomSymmPoly R m mu := by
    rw [hexp]
    have hsum_eq : (∑ mu ∈ (schurMvPoly R m lam.val).support.image finsuppToBoundedShape,
        (schurMvPoly R m lam.val).coeff (boundedShapeToFinsupp mu) •
          monomSymmPoly R m mu) =
        ∑ mu ∈ S, (schurMvPoly R m lam.val).coeff (boundedShapeToFinsupp mu) •
          monomSymmPoly R m mu := by
      refine Finset.sum_subset hsupp_sub fun mu _ hnot => ?_
      have hzero : (schurMvPoly R m lam.val).coeff (boundedShapeToFinsupp mu) = 0 := by
        by_contra hnz
        have hsupp : boundedShapeToFinsupp mu ∈ (schurMvPoly R m lam.val).support :=
          MvPolynomial.mem_support_iff.mpr hnz
        have himg := Finset.mem_image_of_mem finsuppToBoundedShape hsupp
        rw [finsuppToBoundedShape_boundedShapeToFinsupp] at himg
        exact hnot himg
      rw [hzero, zero_smul]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [coeff_schurMvPoly_eq_kostka]
  rw [hexpS]
  have hlam_mem : lam ∈ S := (mem_boundedShapesOfSize_iff lam).mpr rfl
  rw [← Finset.add_sum_erase S _ hlam_mem]
  have hdiag : (kostkaNum lam.val lam.val : R) • monomSymmPoly R m lam = monomSymmPoly R m lam := by
    rw [(kostkaNum_diag_and_dominatedBy lam.val lam.val).1, Nat.cast_one, one_smul]
  rw [hdiag]
  congr 1
  have hsub_filt : S.filter (fun mu => decide (shapeLexLt mu.val lam.val)) ⊆ S.erase lam := by
    intro mu hmu
    simp only [Finset.mem_filter, Finset.mem_erase, decide_eq_true_eq] at hmu ⊢
    exact ⟨fun hEq => shapeLexLt_irrefl lam.val (hEq ▸ hmu.2), hmu.1⟩
  refine (Finset.sum_subset hsub_filt fun mu hmu hnot => ?_).symm
  rw [Finset.mem_erase] at hmu
  simp only [Finset.mem_filter, decide_eq_true_eq] at hnot
  have hkn0 : kostkaNum lam.val mu.val = 0 := by
    by_contra hnz
    have hdom := (kostkaNum_diag_and_dominatedBy lam.val mu.val).2 hnz
    have hne : mu.val ≠ lam.val := fun h => hmu.1 (Subtype.ext h)
    exact hnot ⟨hmu.2, shapeLexLt_of_dominatedBy_ne hdom hne⟩
  rw [hkn0, Nat.cast_zero, zero_smul]

private theorem schur_linearIndependent (R : Type u) [CommRing R] (m : ℕ) :
    LinearIndependent R
      (fun lam : BoundedYoungShape m =>
        (⟨schurMvPoly R m lam.val,
          (schurMvPoly_rename_perm_and_eq_zero_iff R m lam.val).1⟩ : symmMvSubmodule R m)) := by
  rw [linearIndependent_iff']
  intro s c hsum lam hlam
  by_contra hnz
  have hmax : ∀ (F : Finset (BoundedYoungShape m)), (∃ x ∈ F, c x ≠ 0) →
      ∃ u ∈ F, c u ≠ 0 ∧ ∀ v ∈ F, c v ≠ 0 →
        shapeSize v.val < shapeSize u.val ∨
          (shapeSize v.val = shapeSize u.val ∧ (v = u ∨ shapeLexLt v.val u.val)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => rintro ⟨_, h, _⟩; exact absurd h (Finset.notMem_empty _)
    | @insert a t hat ih =>
      rintro ⟨x, hx, hcx⟩
      by_cases hct : ∃ y ∈ t, c y ≠ 0
      · obtain ⟨u, hu, hcu, hmax_u⟩ := ih hct
        by_cases hca : c a = 0
        · refine ⟨u, Finset.mem_insert_of_mem hu, hcu, fun v hv hcv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvt
          · exact absurd hca hcv
          · exact hmax_u v hvt hcv
        · rcases lt_trichotomy (shapeSize a.val) (shapeSize u.val) with hsz | hsz | hsz
          · refine ⟨u, Finset.mem_insert_of_mem hu, hcu, fun v hv hcv => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvt
            · exact Or.inl hsz
            · exact hmax_u v hvt hcv
          · rcases shapeLexLt_trichotomy a.val u.val with hlex | heq | hlex
            · refine ⟨u, Finset.mem_insert_of_mem hu, hcu, fun v hv hcv => ?_⟩
              rcases Finset.mem_insert.mp hv with rfl | hvt
              · exact Or.inr ⟨hsz, Or.inr hlex⟩
              · exact hmax_u v hvt hcv
            · have haEq : a = u := Subtype.ext heq
              exact absurd (haEq ▸ hu) hat
            · refine ⟨a, Finset.mem_insert_self a t, hca, fun v hv hcv => ?_⟩
              rcases Finset.mem_insert.mp hv with rfl | hvt
              · exact Or.inr ⟨rfl, Or.inl rfl⟩
              · rcases hmax_u v hvt hcv with hlt | ⟨hszv, rfl | hlv⟩
                · exact Or.inl (by omega)
                · exact Or.inr ⟨hsz.symm, Or.inr hlex⟩
                · exact Or.inr ⟨hszv.trans hsz.symm, Or.inr (shapeLexLt_trans hlv hlex)⟩
          · refine ⟨a, Finset.mem_insert_self a t, hca, fun v hv hcv => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvt
            · exact Or.inr ⟨rfl, Or.inl rfl⟩
            · rcases hmax_u v hvt hcv with hlt | ⟨hszv, _⟩
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
      · push Not at hct
        have hax : x = a := (Finset.mem_insert.mp hx).resolve_right (fun hxt => hcx (hct x hxt))
        subst hax
        refine ⟨x, Finset.mem_insert_self x t, hcx, fun v hv hcv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvt
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact absurd (hct v hvt) hcv
  obtain ⟨u, hu_mem, hu_nz, hmax_u⟩ := hmax s ⟨lam, hlam, hnz⟩
  have hval_zero : (∑ x ∈ s, c x • schurMvPoly R m x.val) = 0 := by
    have h1 := congrArg Subtype.val hsum
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using h1
  have hcoeff :=
    congrArg (fun p : MvPolynomial (Fin m) R => p.coeff (boundedShapeToFinsupp u)) hval_zero
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
  have hsingle :
      (∑ x ∈ s, (c x • schurMvPoly R m x.val).coeff (boundedShapeToFinsupp u)) = c u := by
    rw [Finset.sum_eq_single u]
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_schurMvPoly_eq_kostka,
        (kostkaNum_diag_and_dominatedBy u.val u.val).1, Nat.cast_one, smul_eq_mul, mul_one]
    · intro v hv hvu
      by_cases hcv : c v = 0
      · rw [hcv, zero_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_schurMvPoly_eq_kostka]
        have hkn0 : kostkaNum v.val u.val = 0 := by
          by_contra hkn
          have hdom := (kostkaNum_diag_and_dominatedBy v.val u.val).2 hkn
          rcases hmax_u v hv hcv with hsz_lt | ⟨_, rfl | hlex⟩
          · exact absurd hdom.1 (by omega)
          · exact hvu rfl
          · have hlex' := shapeLexLt_of_dominatedBy_ne hdom (fun h => hvu (Subtype.ext h.symm))
            exact shapeLexLt_irrefl u.val (shapeLexLt_trans hlex' hlex)
        rw [hkn0, Nat.cast_zero, smul_zero]
    · intro hnot; exact absurd hu_mem hnot
  rw [hsingle] at hcoeff
  exact hu_nz hcoeff

private theorem schur_span_top (R : Type u) [CommRing R] (m : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun lam : BoundedYoungShape m =>
      (⟨schurMvPoly R m lam.val,
        (schurMvPoly_rename_perm_and_eq_zero_iff R m lam.val).1⟩ : symmMvSubmodule R m)) := by
  let spanSchur := Submodule.span R (Set.range fun lam : BoundedYoungShape m =>
    (⟨schurMvPoly R m lam.val,
      (schurMvPoly_rename_perm_and_eq_zero_iff R m lam.val).1⟩ : symmMvSubmodule R m))
  have hmonom_mem : ∀ (d : ℕ) (lam : BoundedYoungShape m), shapeSize lam.val = d →
      (⟨monomSymmPoly R m lam, monomSymmPoly_mem_symm R m lam⟩ : symmMvSubmodule R m) ∈
        spanSchur := by
    intro d
    let S : Finset (BoundedYoungShape m) := boundedShapesOfSize m d
    suffices hrank : ∀ r (lam : BoundedYoungShape m), shapeSize lam.val = d →
        (S.filter fun mu : BoundedYoungShape m => decide (shapeLexLt mu.val lam.val)).card = r →
        (⟨monomSymmPoly R m lam, monomSymmPoly_mem_symm R m lam⟩ : symmMvSubmodule R m) ∈
          spanSchur by
      intro lam hsz
      exact hrank _ lam hsz rfl
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro lam hsz hcard
      have hexp := schurMvPoly_eq_monom_plus_lower R m lam
      rw [hsz] at hexp
      let schurEl : symmMvSubmodule R m :=
        ⟨schurMvPoly R m lam.val, (schurMvPoly_rename_perm_and_eq_zero_iff R m lam.val).1⟩
      let lowerSum : symmMvSubmodule R m :=
        ∑ mu ∈ S.filter (fun mu => decide (shapeLexLt mu.val lam.val)),
          (kostkaNum lam.val mu.val : R) •
            (⟨monomSymmPoly R m mu, monomSymmPoly_mem_symm R m mu⟩ : symmMvSubmodule R m)
      have hEq_sub : (⟨monomSymmPoly R m lam, monomSymmPoly_mem_symm R m lam⟩ :
          symmMvSubmodule R m) = schurEl - lowerSum := by
        apply Subtype.ext
        simp only [Submodule.coe_sub, schurEl, lowerSum, Submodule.coe_sum,
          Submodule.coe_smul_of_tower]
        rw [hexp, add_sub_cancel_right]
      rw [hEq_sub]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨lam, rfl⟩) ?_
      refine Submodule.sum_mem _ fun mu hmu => Submodule.smul_mem _ _ ?_
      simp only [Finset.mem_filter, decide_eq_true_eq] at hmu
      have hsub_lt : S.filter (fun nu => decide (shapeLexLt nu.val mu.val)) ⊂
          S.filter (fun nu => decide (shapeLexLt nu.val lam.val)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨mu, by simp only [Finset.mem_filter, decide_eq_true_eq]; exact hmu, by
            simp only [Finset.mem_filter, decide_eq_true_eq]
            intro h; exact shapeLexLt_irrefl mu.val h.2⟩
        · intro nu hnu
          simp only [Finset.mem_filter, decide_eq_true_eq] at hnu ⊢
          exact ⟨hnu.1, shapeLexLt_trans hnu.2 hmu.2⟩
      have hlt_card : (S.filter fun nu => decide (shapeLexLt nu.val mu.val)).card < r := by
        rw [← hcard]
        exact Finset.card_lt_card hsub_lt
      exact ih _ hlt_card mu ((mem_boundedShapesOfSize_iff mu).mp hmu.1) rfl
  intro f _
  have hexp : f = ∑ lam ∈ f.val.support.image finsuppToBoundedShape,
      f.val.coeff (boundedShapeToFinsupp lam) •
        (⟨monomSymmPoly R m lam, monomSymmPoly_mem_symm R m lam⟩ : symmMvSubmodule R m) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      symm_eq_sum_monomSymmPoly f.prop
  rw [hexp]
  exact Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (hmonom_mem _ lam rfl)

/-- Free `R`-module Schur basis `{s_λ : ℓ(λ) ≤ m}` of `symmMvSubmodule R m` over every
commutative ring `R` (including `ℤ`, `ZMod 1`, `ZMod 2`, `ZMod 4`, and `m = 0`). -/
noncomputable def schurBasisSymmMvSubmodule (R : Type u) [CommRing R] (m : ℕ) :
    Module.Basis (BoundedYoungShape m) R (symmMvSubmodule R m) :=
  Module.Basis.mk (schur_linearIndependent R m) (schur_span_top R m)

/-- Evaluation formula for `schurBasisSymmMvSubmodule`. -/
theorem schurBasisSymmMvSubmodule_apply (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungShape m) :
    (schurBasisSymmMvSubmodule R m lam).val = schurMvPoly R m lam.val := by
  unfold schurBasisSymmMvSubmodule
  rw [Module.Basis.mk_apply]

end Internal

/-! ### Private bridge to Mathlib `YoungDiagram`, `SemistandardYoungTableau`, and `MvPolynomial` -/

private def ydToShape (lam : YoungDiagram) : Internal.YoungShape where
  parts := lam.rowLens
  sorted := lam.rowLens_sorted.pairwise
  pos r hr := lam.pos_of_mem_rowLens r hr

private def shapeToYd (s : Internal.YoungShape) : YoungDiagram :=
  YoungDiagram.ofRowLens s.parts s.sorted.sortedGE

private theorem shapeToYd_ydToShape (lam : YoungDiagram) :
    shapeToYd (ydToShape lam) = lam :=
  YoungDiagram.ofRowLens_to_rowLens_eq_self

private theorem ydToShape_shapeToYd (s : Internal.YoungShape) :
    ydToShape (shapeToYd s) = s := by
  cases s with
  | mk parts sorted pos =>
    have hpos : ∀ x ∈ parts, 0 < x := fun x hx => Nat.succ_le_iff.mp (pos x hx)
    have hparts : (shapeToYd ⟨parts, sorted, pos⟩).rowLens = parts :=
      YoungDiagram.rowLens_ofRowLens_eq_self hpos
    simp only [ydToShape, hparts]

private theorem length_ydToShape (lam : YoungDiagram) :
    (ydToShape lam).parts.length = lam.colLen 0 :=
  YoungDiagram.length_rowLens

private theorem shapeSize_ydToShape (lam : YoungDiagram) :
    Internal.shapeSize (ydToShape lam) = lam.card :=
  YoungDiagram.sum_rowLens_eq_card lam

private theorem shapePart_ydToShape (lam : YoungDiagram) (i : ℕ) :
    Internal.shapePart (ydToShape lam) i = lam.rowLen i := by
  unfold Internal.shapePart ydToShape
  by_cases hi : i < lam.rowLens.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      YoungDiagram.get_rowLens]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    symm
    by_contra hne
    have hpos : 0 < lam.rowLen i := Nat.pos_of_ne_zero hne
    have hmem : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    have hlt : i < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
    rw [YoungDiagram.length_rowLens] at hi
    exact hi hlt

private theorem youngCells_ydToShape (lam : YoungDiagram) :
    Internal.youngCells (ydToShape lam) = lam.cells := by
  ext ⟨i, j⟩
  rw [Internal.mem_youngCells_iff, shapePart_ydToShape, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen]

private def boxTabToSSYT {lam : YoungDiagram} {m : ℕ}
    (T : Internal.SemiStdYoungTab (ydToShape lam) m) :
    SemistandardYoungTableau lam where
  entry i j :=
    if h : (i, j) ∈ Internal.youngCells (ydToShape lam) then (T.val ⟨(i, j), h⟩).val else 0
  row_weak' := by
    intro i j₁ j₂ hj hcell2
    have hcell1 : (i, j₁) ∈ lam := lam.up_left_mem le_rfl (le_of_lt hj) hcell2
    have hc1 : (i, j₁) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hcell1
    have hc2 : (i, j₂) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hcell2
    simp only [hc1, hc2, ↓reduceDIte]
    exact ((Internal.mem_semiStdYoungTabFinset_iff _).mp T.prop).1
      ⟨(i, j₁), hc1⟩ ⟨(i, j₂), hc2⟩ rfl (le_of_lt hj)
  col_strict' := by
    intro i₁ i₂ j hi hcell2
    have hcell1 : (i₁, j) ∈ lam := lam.up_left_mem (le_of_lt hi) le_rfl hcell2
    have hc1 : (i₁, j) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hcell1
    have hc2 : (i₂, j) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hcell2
    simp only [hc1, hc2, ↓reduceDIte]
    exact ((Internal.mem_semiStdYoungTabFinset_iff _).mp T.prop).2
      ⟨(i₁, j), hc1⟩ ⟨(i₂, j), hc2⟩ hi rfl
  zeros' := by
    intro i j hnot
    have hnot' : (i, j) ∉ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hnot
    simp only [hnot', ↓reduceDIte]

private theorem boxTabToSSYT_apply_mem {lam : YoungDiagram} {m : ℕ}
    (T : Internal.SemiStdYoungTab (ydToShape lam) m) {i j : ℕ}
    (h : (i, j) ∈ Internal.youngCells (ydToShape lam)) :
    boxTabToSSYT T i j = (T.val ⟨(i, j), h⟩).val := by
  simp only [boxTabToSSYT]
  change (if h' : (i, j) ∈ Internal.youngCells (ydToShape lam) then (T.val ⟨(i, j), h'⟩).val
    else 0) = _
  simp only [h, ↓reduceDIte]

private theorem boxTabToSSYT_injective {lam : YoungDiagram} {m : ℕ} :
    Function.Injective (@boxTabToSSYT lam m) := by
  intro T₁ T₂ hEq
  apply Subtype.ext
  funext c
  have hval := congrArg (fun S : SemistandardYoungTableau lam => S c.val.fst c.val.snd) hEq
  rw [boxTabToSSYT_apply_mem T₁ c.prop, boxTabToSSYT_apply_mem T₂ c.prop] at hval
  exact Fin.ext hval

private def ssytToBoxTab {lam : YoungDiagram} {m : ℕ}
    (T : SemistandardYoungTableau lam) (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    Internal.SemiStdYoungTab (ydToShape lam) m :=
  ⟨fun c => ⟨T c.val.fst c.val.snd,
      hT c.val
        ((YoungDiagram.mem_cells c.val).mp (by rw [← youngCells_ydToShape lam]; exact c.prop))⟩,
    (Internal.mem_semiStdYoungTabFinset_iff _).mpr
      ⟨fun a b hrow hcol => by
        have hb : (b.val.fst, b.val.snd) ∈ lam := by
          rw [← YoungDiagram.mem_cells, ← youngCells_ydToShape lam]; exact b.prop
        change T a.val.fst a.val.snd ≤ T b.val.fst b.val.snd
        rw [hrow]
        exact T.row_weak_of_le hcol hb,
       fun a b hrow hcol => by
        have hb : (b.val.fst, b.val.snd) ∈ lam := by
          rw [← YoungDiagram.mem_cells, ← youngCells_ydToShape lam]; exact b.prop
        change T a.val.fst a.val.snd < T b.val.fst b.val.snd
        rw [hcol]
        exact T.col_strict hrow hb⟩⟩

private theorem boxTabToSSYT_ssytToBoxTab {lam : YoungDiagram} {m : ℕ}
    (T : SemistandardYoungTableau lam) (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    boxTabToSSYT (ssytToBoxTab T hT) = T := by
  ext i j
  by_cases h : (i, j) ∈ lam
  · have hc : (i, j) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact h
    rw [boxTabToSSYT_apply_mem _ hc]
    rfl
  · rw [(boxTabToSSYT (ssytToBoxTab T hT)).zeros h, T.zeros h]

private def bkBound {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) : ℕ :=
  (lam.cells.sup fun c => T c.fst c.snd) + r + 2

private theorem bkBound_lt {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) :
    ∀ c ∈ lam, T c.fst c.snd < bkBound r T := by
  intro c hc
  have hle : T c.fst c.snd ≤ lam.cells.sup (fun x => T x.fst x.snd) :=
    Finset.le_sup (f := fun x : ℕ × ℕ => T x.fst x.snd) hc
  dsimp only [bkBound]
  omega

private theorem bkSwapFn_val_indep {s : Internal.YoungShape} {m₁ m₂ : ℕ} (r : ℕ)
    (hr₁ : r + 1 < m₁) (hr₂ : r + 1 < m₂)
    {T₁ : Internal.YoungBox s → Fin m₁} {T₂ : Internal.YoungBox s → Fin m₂}
    (hval : ∀ c, (T₁ c).val = (T₂ c).val) :
    (∀ c, Internal.bkIsPaired r hr₁ T₁ c = Internal.bkIsPaired r hr₂ T₂ c) ∧
    (∀ i, Internal.bkRowFreeACols r hr₁ T₁ i = Internal.bkRowFreeACols r hr₂ T₂ i) ∧
    (∀ i, Internal.bkRowFreeBCols r hr₁ T₁ i = Internal.bkRowFreeBCols r hr₂ T₂ i) ∧
    (∀ c, (Internal.bkSwapFn r hr₁ T₁ c).val = (Internal.bkSwapFn r hr₂ T₂ c).val) := by
  have hpair : ∀ c, Internal.bkIsPaired r hr₁ T₁ c = Internal.bkIsPaired r hr₂ T₂ c := by
    intro c
    unfold Internal.bkIsPaired
    have hEqA : (T₁ c = ⟨r, Nat.lt_of_succ_lt hr₁⟩) ↔ (T₂ c = ⟨r, Nat.lt_of_succ_lt hr₂⟩) := by
      simp only [Fin.ext_iff, hval c]
    have hEqB : (T₁ c = ⟨r + 1, hr₁⟩) ↔ (T₂ c = ⟨r + 1, hr₂⟩) := by
      simp only [Fin.ext_iff, hval c]
    by_cases ha : T₁ c = ⟨r, Nat.lt_of_succ_lt hr₁⟩
    · have ha₂ := hEqA.mp ha
      simp only [ha, ha₂, ↓reduceIte]
      split_ifs with hd
      · simp only [Fin.ext_iff, hval ⟨(c.val.fst + 1, c.val.snd), hd⟩]
      · rfl
    · have ha₂ : T₂ c ≠ ⟨r, Nat.lt_of_succ_lt hr₂⟩ := fun h => ha (hEqA.mpr h)
      simp only [ha, ha₂, ↓reduceIte]
      by_cases hb : T₁ c = ⟨r + 1, hr₁⟩
      · have hb₂ := hEqB.mp hb
        simp only [hb, hb₂, ↓reduceIte]
        split_ifs with hpos hu
        · simp only [Fin.ext_iff, hval ⟨(c.val.fst - 1, c.val.snd), hu⟩]
        · rfl
        · rfl
      · have hb₂ : T₂ c ≠ ⟨r + 1, hr₂⟩ := fun h => hb (hEqB.mpr h)
        simp only [hb, hb₂, ↓reduceIte]
  have hfreeA : ∀ i, Internal.bkRowFreeACols r hr₁ T₁ i = Internal.bkRowFreeACols r hr₂ T₂ i := by
    intro i; ext j
    rw [Internal.bk_mem_freeACols_iff, Internal.bk_mem_freeACols_iff]
    constructor <;> rintro ⟨hc, hT, hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).symm.trans (congrArg Fin.val hT)), (hpair _).symm.trans hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).trans (congrArg Fin.val hT)), (hpair _).trans hnp⟩
  have hfreeB : ∀ i, Internal.bkRowFreeBCols r hr₁ T₁ i = Internal.bkRowFreeBCols r hr₂ T₂ i := by
    intro i; ext j
    rw [Internal.bk_mem_freeBCols_iff, Internal.bk_mem_freeBCols_iff]
    constructor <;> rintro ⟨hc, hT, hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).symm.trans (congrArg Fin.val hT)), (hpair _).symm.trans hnp⟩
    · exact ⟨hc, Fin.ext ((hval _).trans (congrArg Fin.val hT)), (hpair _).trans hnp⟩
  refine ⟨hpair, hfreeA, hfreeB, fun c => ?_⟩
  unfold Internal.bkSwapFn
  have hA := hfreeA c.val.fst
  have hB := hfreeB c.val.fst
  by_cases hj : c.val.snd ∈ Internal.bkRowFreeACols r hr₁ T₁ c.val.fst ∪
      Internal.bkRowFreeBCols r hr₁ T₁ c.val.fst
  · have hj₂ : c.val.snd ∈ Internal.bkRowFreeACols r hr₂ T₂ c.val.fst ∪
        Internal.bkRowFreeBCols r hr₂ T₂ c.val.fst := by
      rw [← hA, ← hB]; exact hj
    simp only [hj, hj₂, ↓reduceDIte]
    have hmin : (Internal.bkRowFreeACols r hr₁ T₁ c.val.fst ∪
        Internal.bkRowFreeBCols r hr₁ T₁ c.val.fst).min' ⟨c.val.snd, hj⟩ =
      (Internal.bkRowFreeACols r hr₂ T₂ c.val.fst ∪
        Internal.bkRowFreeBCols r hr₂ T₂ c.val.fst).min' ⟨c.val.snd, hj₂⟩ := by
      congr 1; rw [hA, hB]
    rw [hmin, hB]
    split_ifs <;> rfl
  · have hj₂ : c.val.snd ∉ Internal.bkRowFreeACols r hr₂ T₂ c.val.fst ∪
        Internal.bkRowFreeBCols r hr₂ T₂ c.val.fst := by
      rw [← hA, ← hB]; exact hj
    simp only [hj, hj₂, ↓reduceDIte]
    exact hval c

private theorem hsymm_eq_completeHomogMvPoly (R : Type u) [CommRing R] (m d : ℕ) :
    MvPolynomial.hsymm (Fin m) R d = Internal.completeHomogMvPoly R m d := by
  unfold MvPolynomial.hsymm Internal.completeHomogMvPoly
  symm
  refine Finset.sum_bij
    (fun (f : Fin d → Fin m) _ => (⟨Multiset.ofList (List.ofFn f), by simp⟩ : Sym (Fin m) d))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hperm : (List.ofFn f₁).Perm (List.ofFn f₂) :=
      Multiset.coe_eq_coe.mp (congrArg Subtype.val hEq)
    have hpw1 : (List.ofFn f₁).Pairwise (· ≤ ·) :=
      Internal.list_ofFn_pairwise_le (Finset.mem_filter.mp hf₁).2
    have hpw2 : (List.ofFn f₂).Pairwise (· ≤ ·) :=
      Internal.list_ofFn_pairwise_le (Finset.mem_filter.mp hf₂).2
    exact List.ofFn_injective
      (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2)
  · intro s _
    let l : List (Fin m) := s.val.sort (· ≤ ·)
    have hlen : l.length = d := by rw [Multiset.length_sort]; exact s.prop
    have hpw : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort s.val (· ≤ ·)
    let f : Fin d → Fin m := fun i => l[i.val]'(hlen.symm ▸ i.isLt)
    have hofFn : List.ofFn f = l := List.ext_getElem (by rw [List.length_ofFn, hlen])
      fun i _ _ => by simp only [f, List.getElem_ofFn]
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw a.val b.val _ _ hlt
    · apply Subtype.ext
      change Multiset.ofList (List.ofFn f) = s.val
      rw [hofFn]
      exact Multiset.sort_eq s.val (· ≤ ·)
  · intro f _
    change (∏ r : Fin d, (MvPolynomial.X (f r) : MvPolynomial (Fin m) R)) =
      ((Multiset.ofList (List.ofFn f)).map MvPolynomial.X).prod
    have hmap : (List.ofFn f).map (MvPolynomial.X (R := R)) =
        List.ofFn (fun r : Fin d => (MvPolynomial.X (f r) : MvPolynomial (Fin m) R)) := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
    rw [Multiset.map_coe, Multiset.prod_coe, hmap, List.prod_ofFn]

private theorem esymm_eq_elemSymmMvPoly (R : Type u) [CommRing R] (m d : ℕ) :
    MvPolynomial.esymm (Fin m) R d = Internal.elemSymmMvPoly R m d :=
  rfl

private def symmSubmoduleEquiv (R : Type u) [CommRing R] (m : ℕ) :
    Internal.symmMvSubmodule R m ≃ₗ[R] MvPolynomial.symmetricSubalgebra (Fin m) R where
  toFun f := ⟨f.val, f.prop⟩
  invFun f := ⟨f.val, f.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public section

/-! ### 1. Bounded semistandard Young tableaux, Schur polynomials, and Bender–Knuth involution -/

/-- Computable finset of semistandard Young tableaux of shape `lam` with entries strictly below
`m`. -/
def boundedSSYTFinset (lam : YoungDiagram) (m : ℕ) : Finset (SemistandardYoungTableau lam) :=
  (Internal.semiStdYoungTabFinset (ydToShape lam) m).attach.map
    ⟨fun T => boxTabToSSYT T, fun _ _ h => boxTabToSSYT_injective h⟩

/-- Exact membership specification for `boundedSSYTFinset`. -/
theorem mem_boundedSSYTFinset_iff (lam : YoungDiagram) (m : ℕ)
    (T : SemistandardYoungTableau lam) :
    T ∈ boundedSSYTFinset lam m ↔ ∀ c ∈ lam, T c.fst c.snd < m := by
  simp only [boundedSSYTFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨U, hU, rfl⟩ c hc
    have hc' : (c.fst, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hc
    change boxTabToSSYT ⟨U, hU⟩ c.fst c.snd < m
    rw [boxTabToSSYT_apply_mem ⟨U, hU⟩ hc']
    exact (U ⟨(c.fst, c.snd), hc'⟩).isLt
  · intro hlt
    exact ⟨(ssytToBoxTab T hlt).val, (ssytToBoxTab T hlt).prop, boxTabToSSYT_ssytToBoxTab T hlt⟩

/-- Combinatorial Schur polynomial `s_λ(X_0, …, X_{m-1})` over any commutative ring `R`. -/
@[expose] noncomputable def schurMvPoly (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) :
    MvPolynomial (Fin m) R :=
  ∑ T ∈ (boundedSSYTFinset lam m).attach,
    ∏ c ∈ lam.cells.attach,
      MvPolynomial.X ⟨T.val c.val.fst c.val.snd,
        (mem_boundedSSYTFinset_iff lam m T.val).mp T.prop c.val c.prop⟩

private theorem schurMvPoly_eq_internal (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) :
    schurMvPoly R m lam = Internal.schurMvPoly R m (ydToShape lam) := by
  unfold schurMvPoly Internal.schurMvPoly
  symm
  let e : Internal.SemiStdYoungTab (ydToShape lam) m ≃
      { T : SemistandardYoungTableau lam // T ∈ boundedSSYTFinset lam m } :=
    { toFun := fun T =>
        ⟨boxTabToSSYT T, (mem_boundedSSYTFinset_iff lam m (boxTabToSSYT T)).mpr fun c hc => by
          have hc' : (c.fst, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
            rw [youngCells_ydToShape]; exact hc
          rw [boxTabToSSYT_apply_mem T hc']
          exact (T.val ⟨(c.fst, c.snd), hc'⟩).isLt⟩
      invFun := fun U =>
        ssytToBoxTab U.val ((mem_boundedSSYTFinset_iff lam m U.val).mp U.prop)
      left_inv := fun T => by
        apply boxTabToSSYT_injective
        exact boxTabToSSYT_ssytToBoxTab (boxTabToSSYT T) _
      right_inv := fun U =>
        Subtype.ext (boxTabToSSYT_ssytToBoxTab U.val _) }
  refine Finset.sum_equiv e
    (fun _ => by simp only [Finset.mem_univ, Finset.mem_attach]) fun T _ => ?_
  let ec : Internal.YoungBox (ydToShape lam) ≃ { c : ℕ × ℕ // c ∈ lam.cells } :=
    { toFun := fun c => ⟨c.val, by rw [← youngCells_ydToShape lam]; exact c.prop⟩
      invFun := fun c => ⟨c.val, by rw [youngCells_ydToShape lam]; exact c.prop⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  refine Finset.prod_equiv ec
    (fun _ => by simp only [Finset.mem_univ, Finset.mem_attach]) fun c _ => ?_
  congr 1
  apply Fin.ext
  exact (boxTabToSSYT_apply_mem T c.prop).symm

/-- E. A. Bender and D. E. Knuth's (1972) computable adjacent-letter involution swapping the
multiplicities of `r` and `r + 1` in a semistandard Young tableau. -/
def benderKnuthSwap {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) :
    SemistandardYoungTableau lam :=
  boxTabToSSYT (Internal.benderKnuthSwap r (by dsimp only [bkBound]; omega)
    (ssytToBoxTab T (bkBound_lt r T)))

private theorem benderKnuthSwap_eq_at_bound {lam : YoungDiagram} (r m : ℕ) (hr : r + 1 < m)
    (T : SemistandardYoungTableau lam) (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    benderKnuthSwap r T = boxTabToSSYT (Internal.benderKnuthSwap r hr (ssytToBoxTab T hT)) := by
  ext i j
  by_cases h : (i, j) ∈ lam
  · have hc : (i, j) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact h
    unfold benderKnuthSwap
    rw [boxTabToSSYT_apply_mem _ hc, boxTabToSSYT_apply_mem _ hc]
    exact (bkSwapFn_val_indep r (by dsimp only [bkBound]; omega) hr
      (T₁ := (ssytToBoxTab T (bkBound_lt r T)).val)
      (T₂ := (ssytToBoxTab T hT).val) (fun _ => rfl)).2.2.2 ⟨(i, j), hc⟩
  · rw [(benderKnuthSwap r T).zeros h, (boxTabToSSYT _).zeros h]

/-- `benderKnuthSwap r` is an involution on `SemistandardYoungTableau lam`. -/
theorem benderKnuthSwap_involutive (lam : YoungDiagram) (r : ℕ) :
    Function.Involutive (benderKnuthSwap (lam := lam) r) := by
  intro T
  let M := max (bkBound r T) (bkBound r (benderKnuthSwap r T))
  have hrM : r + 1 < M := lt_of_lt_of_le (by dsimp only [bkBound]; omega) (le_max_left _ _)
  have hT : ∀ c ∈ lam, T c.fst c.snd < M := fun c hc =>
    lt_of_lt_of_le (bkBound_lt r T c hc) (le_max_left _ _)
  have hS : ∀ c ∈ lam, benderKnuthSwap r T c.fst c.snd < M := fun c hc =>
    lt_of_lt_of_le (bkBound_lt r (benderKnuthSwap r T) c hc) (le_max_right _ _)
  rw [benderKnuthSwap_eq_at_bound r M hrM (benderKnuthSwap r T) hS]
  have hstep : ssytToBoxTab (benderKnuthSwap r T) hS =
      Internal.benderKnuthSwap r hrM (ssytToBoxTab T hT) := by
    apply boxTabToSSYT_injective
    rw [boxTabToSSYT_ssytToBoxTab, benderKnuthSwap_eq_at_bound r M hrM T hT]
  rw [hstep, (Internal.benderKnuthSwap_involutive_and_weight r hrM (ssytToBoxTab T hT)).1,
    boxTabToSSYT_ssytToBoxTab]

private theorem card_cells_boxTabToSSYT_eq {lam : YoungDiagram} {M : ℕ}
    (U : Internal.SemiStdYoungTab (ydToShape lam) M) (x : ℕ) (hx : x < M) :
    (lam.cells.filter fun c => boxTabToSSYT U c.fst c.snd = x).card =
      (Finset.univ.filter fun c : Internal.YoungBox (ydToShape lam) =>
        U.val c = ⟨x, hx⟩).card := by
  refine Finset.card_bij
    (fun c hc => ⟨c, by rw [youngCells_ydToShape]; exact (Finset.mem_filter.mp hc).1⟩)
    ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · intro c hc
    obtain ⟨hcm, hval⟩ := Finset.mem_filter.mp hc
    have hc' : (c.fst, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact hcm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [boxTabToSSYT_apply_mem U hc'] at hval
    exact Fin.ext hval
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hcm : c.val ∈ lam.cells := by rw [← youngCells_ydToShape lam]; exact c.prop
    refine ⟨c.val, Finset.mem_filter.mpr ⟨hcm, ?_⟩, Subtype.ext rfl⟩
    rw [boxTabToSSYT_apply_mem U c.prop]
    exact congrArg Fin.val hc

/-- Exact letter-multiplicity swap for `benderKnuthSwap`: counts of `r` and `r + 1` are exchanged
while all other letter counts are preserved. -/
theorem benderKnuthSwap_count (lam : YoungDiagram) (r : ℕ) (T : SemistandardYoungTableau lam)
    (a : ℕ) :
    (lam.cells.filter fun c => benderKnuthSwap r T c.fst c.snd = a).card =
      (lam.cells.filter fun c => T c.fst c.snd = Equiv.swap r (r + 1) a).card := by
  let M := max (bkBound r T) (a + 1)
  have hrM : r + 1 < M := lt_of_lt_of_le (by dsimp only [bkBound]; omega) (le_max_left _ _)
  have hT : ∀ c ∈ lam, T c.fst c.snd < M := fun c hc =>
    lt_of_lt_of_le (bkBound_lt r T c hc) (le_max_left _ _)
  have hBK := benderKnuthSwap_eq_at_bound r M hrM T hT
  obtain ⟨_, hwA, hwB, hwOther⟩ :=
    Internal.benderKnuthSwap_involutive_and_weight r hrM (ssytToBoxTab T hT)
  have haM : a < M := lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_right _ _)
  rw [hBK, card_cells_boxTabToSSYT_eq _ a haM]
  by_cases har : a = r
  · have hfin : (⟨a, haM⟩ : Fin M) = ⟨r, Nat.lt_of_succ_lt hrM⟩ := Fin.ext har
    rw [hfin]
    conv_rhs => rw [har, Equiv.swap_apply_left, ← boxTabToSSYT_ssytToBoxTab T hT]
    rw [card_cells_boxTabToSSYT_eq _ (r + 1) hrM]
    exact hwA
  · by_cases harp : a = r + 1
    · have hfin : (⟨a, haM⟩ : Fin M) = ⟨r + 1, hrM⟩ := Fin.ext harp
      rw [hfin]
      conv_rhs => rw [harp, Equiv.swap_apply_right, ← boxTabToSSYT_ssytToBoxTab T hT]
      rw [card_cells_boxTabToSSYT_eq _ r (Nat.lt_of_succ_lt hrM)]
      exact hwB
    · conv_rhs => rw [Equiv.swap_apply_of_ne_of_ne har harp, ← boxTabToSSYT_ssytToBoxTab T hT]
      rw [card_cells_boxTabToSSYT_eq _ a haM]
      exact hwOther ⟨a, haM⟩ har harp

/-- `benderKnuthSwap r` preserves the entry bound `< m` whenever `r + 1 < m`. -/
theorem benderKnuthSwap_lt {lam : YoungDiagram} {r m : ℕ} (hr : r + 1 < m)
    {T : SemistandardYoungTableau lam} (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    ∀ c ∈ lam, benderKnuthSwap r T c.fst c.snd < m := by
  intro c hc
  rw [benderKnuthSwap_eq_at_bound r m hr T hT]
  have hc' : (c.fst, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
    rw [youngCells_ydToShape]; exact hc
  rw [boxTabToSSYT_apply_mem _ hc']
  exact ((Internal.benderKnuthSwap r hr (ssytToBoxTab T hT)).val ⟨(c.fst, c.snd), hc'⟩).isLt

/-- `benderKnuthSwap r` fixes every entry outside `{r, r + 1}`. -/
theorem benderKnuthSwap_entry_of_ne {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j : ℕ} (h1 : T i j ≠ r) (h2 : T i j ≠ r + 1) :
    benderKnuthSwap r T i j = T i j := by
  by_cases h : (i, j) ∈ lam
  · have hc : (i, j) ∈ Internal.youngCells (ydToShape lam) := by
      rw [youngCells_ydToShape]; exact h
    unfold benderKnuthSwap
    rw [boxTabToSSYT_apply_mem _ hc]
    let hr : r + 1 < bkBound r T := by dsimp only [bkBound]; omega
    let U := (ssytToBoxTab T (bkBound_lt r T)).val
    have hnf : j ∉ Internal.bkRowFreeCols r hr U i := by
      intro hf
      have hinfo := (Internal.bk_free_cell_info r hr U ⟨(i, j), hc⟩).mp hf
      rcases hinfo.1 with hA | hB
      · exact h1 (congrArg Fin.val hA)
      · exact h2 (congrArg Fin.val hB)
    exact congrArg Fin.val (Internal.bkSwapFn_val_of_not_free r hr U ⟨(i, j), hc⟩ hnf)
  · rw [(benderKnuthSwap r T).zeros h, T.zeros h]

/-- `benderKnuthSwap r` fixes every vertically paired `(r, r + 1)` column. -/
theorem benderKnuthSwap_paired_fixed {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j : ℕ} (hdown : (i + 1, j) ∈ lam)
    (hr : T i j = r) (hr1 : T (i + 1) j = r + 1) :
    benderKnuthSwap r T i j = r ∧ benderKnuthSwap r T (i + 1) j = r + 1 := by
  have hup : (i, j) ∈ lam := lam.up_left_mem (Nat.le_succ i) le_rfl hdown
  have hc1 : (i, j) ∈ Internal.youngCells (ydToShape lam) := by
    rw [youngCells_ydToShape]; exact hup
  have hc2 : (i + 1, j) ∈ Internal.youngCells (ydToShape lam) := by
    rw [youngCells_ydToShape]; exact hdown
  let hrb : r + 1 < bkBound r T := by dsimp only [bkBound]; omega
  let U := (ssytToBoxTab T (bkBound_lt r T)).val
  have hU1 : U ⟨(i, j), hc1⟩ = ⟨r, Nat.lt_of_succ_lt hrb⟩ := Fin.ext hr
  have hU2 : U ⟨(i + 1, j), hc2⟩ = ⟨r + 1, hrb⟩ := Fin.ext hr1
  have hp1 : Internal.bkIsPaired r hrb U ⟨(i, j), hc1⟩ = true :=
    (Internal.bkIsPaired_a_iff r hrb U ⟨(i, j), hc1⟩ hU1).mpr ⟨hc2, hU2⟩
  have hp2 : Internal.bkIsPaired r hrb U ⟨(i + 1, j), hc2⟩ = true :=
    (Internal.bkIsPaired_b_iff r hrb U ⟨(i + 1, j), hc2⟩ hU2).mpr
      ⟨Nat.succ_pos i, hc1, by simpa only [Nat.add_sub_cancel] using hU1⟩
  have hnf1 : j ∉ Internal.bkRowFreeCols r hrb U i := fun hf =>
    Bool.noConfusion (hp1.symm.trans ((Internal.bk_free_cell_info r hrb U ⟨(i, j), hc1⟩).mp hf).2)
  have hnf2 : j ∉ Internal.bkRowFreeCols r hrb U (i + 1) := fun hf =>
    Bool.noConfusion
      (hp2.symm.trans ((Internal.bk_free_cell_info r hrb U ⟨(i + 1, j), hc2⟩).mp hf).2)
  unfold benderKnuthSwap
  rw [boxTabToSSYT_apply_mem _ hc1, boxTabToSSYT_apply_mem _ hc2]
  exact ⟨(congrArg Fin.val (Internal.bkSwapFn_val_of_not_free r hrb U ⟨(i, j), hc1⟩ hnf1)).trans hr,
    (congrArg Fin.val
      (Internal.bkSwapFn_val_of_not_free r hrb U ⟨(i + 1, j), hc2⟩ hnf2)).trans hr1⟩

/-- Row-wise free-letter count swap for `benderKnuthSwap r`: in each row `i`, the number of
unpaired `r`s in `benderKnuthSwap r T` equals the number of unpaired `r + 1`s in `T`. -/
theorem benderKnuthSwap_row_free_count {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) (i : ℕ) :
    ((lam.row i).filter fun c =>
      benderKnuthSwap r T c.fst c.snd = r ∧
        ¬ ((c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap r T (c.fst + 1) c.snd = r + 1)).card =
      ((lam.row i).filter fun c =>
        T c.fst c.snd = r + 1 ∧ ¬ (0 < c.fst ∧ T (c.fst - 1) c.snd = r)).card := by
  let hrb : r + 1 < bkBound r T := by dsimp only [bkBound]; omega
  let U := (ssytToBoxTab T (bkBound_lt r T)).val
  have hU_ssyt : Internal.IsSemiStdYoungTab U :=
    (Internal.mem_semiStdYoungTabFinset_iff U).mp (ssytToBoxTab T (bkBound_lt r T)).prop
  have hswap := (Internal.bkSwapFn_freeCols_swap r hrb hU_ssyt i).2.1
  have hL : ((lam.row i).filter fun c =>
      benderKnuthSwap r T c.fst c.snd = r ∧
        ¬ ((c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap r T (c.fst + 1) c.snd = r + 1)).card =
      (Internal.bkRowFreeACols r hrb (Internal.bkSwapFn r hrb U) i).card := by
    refine Finset.card_bij (fun c _ => c.snd) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, YoungDiagram.mem_row_iff] at hc
      obtain ⟨⟨hcm, hrow⟩, hr_eq, hnotp⟩ := hc
      have hcell : (i, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
        rw [youngCells_ydToShape, ← hrow]; exact hcm
      rw [Internal.bk_mem_freeACols_iff]
      have hval : Internal.bkSwapFn r hrb U ⟨(i, c.snd), hcell⟩ = ⟨r, Nat.lt_of_succ_lt hrb⟩ := by
        apply Fin.ext
        rw [hrow] at hr_eq
        have hbox := boxTabToSSYT_apply_mem
          (Internal.benderKnuthSwap r hrb (ssytToBoxTab T (bkBound_lt r T))) hcell
        exact hbox.symm.trans hr_eq
      refine ⟨hcell, hval, Bool.eq_false_iff.mpr fun hp => hnotp ?_⟩
      obtain ⟨hd, hval2⟩ := (Internal.bkIsPaired_a_iff r hrb _ _ hval).mp hp
      have hdown : (i + 1, c.snd) ∈ lam :=
        (YoungDiagram.mem_cells _).mp (by rw [← youngCells_ydToShape lam]; exact hd)
      rw [hrow]
      refine ⟨hdown, ?_⟩
      unfold benderKnuthSwap
      rw [boxTabToSSYT_apply_mem _ hd]
      exact congrArg Fin.val hval2
    · intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₁).1).2
      have h2 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₂).1).2
      exact Prod.ext (h1.trans h2.symm) hEq
    · intro j hj
      obtain ⟨hcell, hval, hnp⟩ := (Internal.bk_mem_freeACols_iff r hrb _ i j).mp hj
      have hcm : (i, j) ∈ lam :=
        (YoungDiagram.mem_cells _).mp (by rw [← youngCells_ydToShape lam]; exact hcell)
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨YoungDiagram.mem_row_iff.mpr ⟨hcm, rfl⟩, ?_, ?_⟩, rfl⟩
      · unfold benderKnuthSwap
        rw [boxTabToSSYT_apply_mem _ hcell]
        exact congrArg Fin.val hval
      · rintro ⟨hdown, hval2⟩
        have hd : (i + 1, j) ∈ Internal.youngCells (ydToShape lam) := by
          rw [youngCells_ydToShape]; exact hdown
        have hEq2 : Internal.bkSwapFn r hrb U ⟨(i + 1, j), hd⟩ = ⟨r + 1, hrb⟩ := by
          apply Fin.ext
          have hbox := boxTabToSSYT_apply_mem
            (Internal.benderKnuthSwap r hrb (ssytToBoxTab T (bkBound_lt r T))) hd
          exact hbox.symm.trans hval2
        have hp : Internal.bkIsPaired r hrb (Internal.bkSwapFn r hrb U) ⟨(i, j), hcell⟩ = true :=
          (Internal.bkIsPaired_a_iff r hrb _ _ hval).mpr ⟨hd, hEq2⟩
        exact Bool.noConfusion (hp.symm.trans hnp)
  have hR : ((lam.row i).filter fun c =>
      T c.fst c.snd = r + 1 ∧ ¬ (0 < c.fst ∧ T (c.fst - 1) c.snd = r)).card =
      (Internal.bkRowFreeBCols r hrb U i).card := by
    refine Finset.card_bij (fun c _ => c.snd) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, YoungDiagram.mem_row_iff] at hc
      obtain ⟨⟨hcm, hrow⟩, hr1_eq, hnotp⟩ := hc
      have hcell : (i, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
        rw [youngCells_ydToShape, ← hrow]; exact hcm
      rw [Internal.bk_mem_freeBCols_iff]
      have hval : U ⟨(i, c.snd), hcell⟩ = ⟨r + 1, hrb⟩ := Fin.ext (hrow ▸ hr1_eq)
      refine ⟨hcell, hval, Bool.eq_false_iff.mpr fun hp => hnotp ?_⟩
      obtain ⟨hpos, hu, hval2⟩ := (Internal.bkIsPaired_b_iff r hrb U _ hval).mp hp
      rw [hrow]
      exact ⟨hpos, congrArg Fin.val hval2⟩
    · intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₁).1).2
      have h2 := (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₂).1).2
      exact Prod.ext (h1.trans h2.symm) hEq
    · intro j hj
      obtain ⟨hcell, hval, hnp⟩ := (Internal.bk_mem_freeBCols_iff r hrb U i j).mp hj
      have hcm : (i, j) ∈ lam :=
        (YoungDiagram.mem_cells _).mp (by rw [← youngCells_ydToShape lam]; exact hcell)
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨YoungDiagram.mem_row_iff.mpr ⟨hcm, rfl⟩,
        congrArg Fin.val hval, ?_⟩, rfl⟩
      rintro ⟨hpos, hval2⟩
      have hup : (i - 1, j) ∈ lam := lam.up_left_mem (Nat.sub_le i 1) le_rfl hcm
      have hu : (i - 1, j) ∈ Internal.youngCells (ydToShape lam) := by
        rw [youngCells_ydToShape]; exact hup
      have hp : Internal.bkIsPaired r hrb U ⟨(i, j), hcell⟩ = true :=
        (Internal.bkIsPaired_b_iff r hrb U _ hval).mpr ⟨hpos, hu, Fin.ext hval2⟩
      exact Bool.noConfusion (hp.symm.trans hnp)
  rw [hL, hR, hswap]

/-- Direct combinatorial `S_m`-symmetry of `schurMvPoly R m lam` (proved via `benderKnuthSwap` on
adjacent transpositions) over every commutative ring `R`. -/
theorem isSymmetric_schurMvPoly (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) :
    (schurMvPoly R m lam).IsSymmetric := by
  intro σ
  rw [schurMvPoly_eq_internal]
  exact (Internal.schurMvPoly_rename_perm_and_eq_zero_iff R m (ydToShape lam)).1 σ

/-- Exact vanishing criterion for `schurMvPoly R m lam` over any nontrivial commutative ring `R`. -/
theorem schurMvPoly_eq_zero_iff (R : Type u) [CommRing R] [Nontrivial R] (m : ℕ)
    (lam : YoungDiagram) :
    schurMvPoly R m lam = 0 ↔ m < lam.colLen 0 := by
  rw [schurMvPoly_eq_internal, ← length_ydToShape lam]
  exact (Internal.schurMvPoly_rename_perm_and_eq_zero_iff R m (ydToShape lam)).2 inferInstance

/-! ### 2. Pieri's (1893) horizontal and vertical rules -/

/-- Skew diagram `mu / lam` is a horizontal `d`-strip: `lam ≤ mu`, at most one box per column,
and `mu.card = lam.card + d`. -/
@[expose] def IsHorizStrip (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  lam ≤ mu ∧ (∀ i : ℕ, mu.rowLen (i + 1) ≤ lam.rowLen i) ∧ mu.card = lam.card + d

instance instDecidableIsHorizStrip (lam mu : YoungDiagram) (d : ℕ) :
    Decidable (IsHorizStrip lam mu d) :=
  let N := max (lam.col 0).card (mu.col 0).card
  decidable_of_iff
    (lam.cells ⊆ mu.cells ∧
      (∀ i : Fin N, (mu.row (i.val + 1)).card ≤ (lam.row i.val).card) ∧
      mu.card = lam.card + d)
    (by
      rw [YoungDiagram.cells_subset_iff]
      have hN : N = max (lam.colLen 0) (mu.colLen 0) := by
        simp only [N, YoungDiagram.colLen_eq_card]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ?_, h3⟩, fun ⟨h1, h2, h3⟩ =>
        ⟨h1, fun i => by simpa only [← YoungDiagram.rowLen_eq_card] using h2 i.val, h3⟩⟩
      by_cases hi : i < N
      · simpa only [← YoungDiagram.rowLen_eq_card] using h2 ⟨i, hi⟩
      · have h0 : mu.rowLen (i + 1) = 0 := by
          rw [← shapePart_ydToShape]
          exact Internal.shapePart_eq_zero_of_ge (ydToShape mu)
            (by rw [length_ydToShape]; omega)
        rw [h0]
        exact Nat.zero_le _)

/-- Skew diagram `mu / lam` is a vertical `d`-strip: `lam ≤ mu`, at most one box per row,
and `mu.card = lam.card + d`. -/
@[expose] def IsVertStrip (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  lam ≤ mu ∧ (∀ i : ℕ, mu.rowLen i ≤ lam.rowLen i + 1) ∧ mu.card = lam.card + d

instance instDecidableIsVertStrip (lam mu : YoungDiagram) (d : ℕ) :
    Decidable (IsVertStrip lam mu d) :=
  let N := max (lam.col 0).card (mu.col 0).card
  decidable_of_iff
    (lam.cells ⊆ mu.cells ∧
      (∀ i : Fin N, (mu.row i.val).card ≤ (lam.row i.val).card + 1) ∧
      mu.card = lam.card + d)
    (by
      rw [YoungDiagram.cells_subset_iff]
      have hN : N = max (lam.colLen 0) (mu.colLen 0) := by
        simp only [N, YoungDiagram.colLen_eq_card]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ?_, h3⟩, fun ⟨h1, h2, h3⟩ =>
        ⟨h1, fun i => by simpa only [← YoungDiagram.rowLen_eq_card] using h2 i.val, h3⟩⟩
      by_cases hi : i < N
      · simpa only [← YoungDiagram.rowLen_eq_card] using h2 ⟨i, hi⟩
      · have h0 : mu.rowLen i = 0 := by
          rw [← shapePart_ydToShape]
          exact Internal.shapePart_eq_zero_of_ge (ydToShape mu)
            (by rw [length_ydToShape]; omega)
        rw [h0]
        exact Nat.zero_le _)

private theorem le_iff_forall_rowLen_le (lam mu : YoungDiagram) :
    lam ≤ mu ↔ ∀ i : ℕ, lam.rowLen i ≤ mu.rowLen i := by
  constructor
  · intro h i
    by_contra hlt
    have hmem : (i, mu.rowLen i) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (h hmem))
  · intro h c hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hc) (h c.fst))

private theorem isHorizStrip_iff_internal (lam mu : YoungDiagram) (d : ℕ) :
    IsHorizStrip lam mu d ↔ Internal.IsHorizStrip (ydToShape lam) (ydToShape mu) d := by
  simp only [IsHorizStrip, Internal.IsHorizStrip, le_iff_forall_rowLen_le,
    shapePart_ydToShape, shapeSize_ydToShape]

private theorem isVertStrip_iff_internal (lam mu : YoungDiagram) (d : ℕ) :
    IsVertStrip lam mu d ↔ Internal.IsVertStrip (ydToShape lam) (ydToShape mu) d := by
  simp only [IsVertStrip, Internal.IsVertStrip, le_iff_forall_rowLen_le,
    shapePart_ydToShape, shapeSize_ydToShape]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨fun i => ⟨h1 i, h2 i⟩, h3⟩,
    fun ⟨h12, h3⟩ => ⟨fun i => (h12 i).1, fun i => (h12 i).2, h3⟩⟩

private theorem pieri_sum_partition_eq_internal (R : Type u) [CommRing R] (m : ℕ)
    (lam : YoungDiagram) (d : ℕ)
    (P : YoungDiagram → Prop) [DecidablePred P]
    (Q : Internal.YoungShape → Prop) [DecidablePred Q]
    (hPQ : ∀ mu : YoungDiagram, P mu ↔ Q (ydToShape mu)) :
    (∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
        (fun p => P (YoungDiagram.ofPartition p)),
        schurMvPoly R m (YoungDiagram.ofPartition mu)) =
      ∑ mu ∈ (Internal.youngShapesOfSize (Internal.shapeSize (ydToShape lam) + d)).filter Q,
        Internal.schurMvPoly R m mu := by
  refine Finset.sum_bij (fun p _ => ydToShape (YoungDiagram.ofPartition p)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Internal.mem_youngShapesOfSize_iff,
      shapeSize_ydToShape, YoungDiagram.card_ofPartition] at hp ⊢
    exact (hPQ _).mp hp
  · intro p₁ _ p₂ _ hEq
    have hyd : YoungDiagram.ofPartition p₁ = YoungDiagram.ofPartition p₂ := by
      have h := congrArg shapeToYd hEq
      rwa [shapeToYd_ydToShape, shapeToYd_ydToShape] at h
    exact YoungDiagram.equivPartition.symm.injective (Subtype.ext hyd)
  · intro s hs
    simp only [Finset.mem_filter, Internal.mem_youngShapesOfSize_iff, shapeSize_ydToShape] at hs
    have hcard : (shapeToYd s).card = lam.card + d := by
      rw [← shapeSize_ydToShape, ydToShape_shapeToYd]; exact hs.1
    let p : Nat.Partition (lam.card + d) := (shapeToYd s).toPartition hcard
    have hof : YoungDiagram.ofPartition p = shapeToYd s :=
      YoungDiagram.ofPartition_toPartition hcard
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hof, hPQ, ydToShape_shapeToYd]; exact hs.2
    · rw [hof, ydToShape_shapeToYd]
  · intro p _
    exact schurMvPoly_eq_internal R m (YoungDiagram.ofPartition p)

/-- M. Pieri's (1893) horizontal rule against Mathlib's `MvPolynomial.hsymm` over every
commutative ring `R`. -/
theorem pieri_horizontal_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) (d : ℕ) :
    schurMvPoly R m lam * MvPolynomial.hsymm (Fin m) R d =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsHorizStrip lam (YoungDiagram.ofPartition p) d),
        schurMvPoly R m (YoungDiagram.ofPartition mu) := by
  rw [schurMvPoly_eq_internal, hsymm_eq_completeHomogMvPoly,
    Internal.pieri_horizontal_schur R m (ydToShape lam) d,
    ← pieri_sum_partition_eq_internal R m lam d (fun mu => IsHorizStrip lam mu d)
      (fun s => Internal.IsHorizStrip (ydToShape lam) s d)
      (fun mu => isHorizStrip_iff_internal lam mu d)]

/-- M. Pieri's (1893) vertical rule against Mathlib's `MvPolynomial.esymm` over every
commutative ring `R`. -/
theorem pieri_vertical_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) (d : ℕ) :
    schurMvPoly R m lam * MvPolynomial.esymm (Fin m) R d =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsVertStrip lam (YoungDiagram.ofPartition p) d),
        schurMvPoly R m (YoungDiagram.ofPartition mu) := by
  rw [schurMvPoly_eq_internal, esymm_eq_elemSymmMvPoly,
    Internal.pieri_vertical_schur R m (ydToShape lam) d,
    ← pieri_sum_partition_eq_internal R m lam d (fun mu => IsVertStrip lam mu d)
      (fun s => Internal.IsVertStrip (ydToShape lam) s d)
      (fun mu => isVertStrip_iff_internal lam mu d)]

/-! ### 3. Kostka (1882) dominance unitriangularity and the free `R`-module Schur basis -/

/-- Dominance partial order `mu ⊴ lam` (`mu` is dominated by `lam`) on Young diagrams of equal
cardinality. -/
@[expose] def DominatedBy (mu lam : YoungDiagram) : Prop :=
  mu.card = lam.card ∧
    ∀ k : ℕ, (∑ i ∈ Finset.range k, mu.rowLen i) ≤ ∑ i ∈ Finset.range k, lam.rowLen i

/-- C. Kostka's (1882) number `K_{λ, μ}` counting semistandard Young tableaux of shape `λ` and
content `μ`. -/
@[expose] def kostkaNum (lam mu : YoungDiagram) : ℕ :=
  ((boundedSSYTFinset lam (mu.colLen 0)).filter fun T =>
    ∀ a : Fin (mu.colLen 0),
      (lam.cells.filter fun c => T c.fst c.snd = a.val).card = mu.rowLen a.val).card

private theorem kostkaNum_eq_internal (lam mu : YoungDiagram) :
    kostkaNum lam mu = Internal.kostkaNum (ydToShape lam) (ydToShape mu) := by
  unfold kostkaNum Internal.kostkaNum
  have hlen : (ydToShape mu).parts.length = mu.colLen 0 := length_ydToShape mu
  symm
  refine Finset.card_bij
    (fun T hT => boxTabToSSYT (m := mu.colLen 0)
      ⟨fun c => (T c).cast hlen, (Internal.mem_semiStdYoungTabFinset_iff _).mpr
        (by
          have hssyt := (Internal.mem_semiStdYoungTabFinset_iff T).mp (Finset.mem_filter.mp hT).1
          exact ⟨fun a b h1 h2 => hssyt.1 a b h1 h2, fun a b h1 h2 => hssyt.2 a b h1 h2⟩)⟩)
    ?_ ?_ ?_
  · intro T hT
    obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hT
    let U : Internal.SemiStdYoungTab (ydToShape lam) (mu.colLen 0) :=
      ⟨fun c => (T c).cast hlen, (Internal.mem_semiStdYoungTabFinset_iff _).mpr
        (by
          have hssyt := (Internal.mem_semiStdYoungTabFinset_iff T).mp hmem
          exact ⟨fun a b h1 h2 => hssyt.1 a b h1 h2, fun a b h1 h2 => hssyt.2 a b h1 h2⟩)⟩
    refine Finset.mem_filter.mpr
      ⟨(mem_boundedSSYTFinset_iff lam (mu.colLen 0) _).mpr fun c hc => ?_, fun a => ?_⟩
    · have hc' : (c.fst, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
        rw [youngCells_ydToShape]; exact hc
      rw [boxTabToSSYT_apply_mem U hc']
      exact (U.val ⟨(c.fst, c.snd), hc'⟩).isLt
    · have hcard : (lam.cells.filter fun c => boxTabToSSYT U c.fst c.snd = a.val).card =
          (Finset.univ.filter fun c : Internal.YoungBox (ydToShape lam) =>
            T c = a.cast hlen.symm).card := by
        rw [card_cells_boxTabToSSYT_eq U a.val a.isLt]
        apply congrArg Finset.card
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Fin.ext_iff, Fin.val_cast]
      rw [hcard, hwt (a.cast hlen.symm), shapePart_ydToShape]
      rfl
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hU := boxTabToSSYT_injective hEq
    funext c
    have hc := congrArg (fun S : Internal.SemiStdYoungTab (ydToShape lam) (mu.colLen 0) =>
      (S.val c).val) hU
    exact Fin.ext hc
  · intro S hS
    obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hS
    have hlt := (mem_boundedSSYTFinset_iff lam (mu.colLen 0) S).mp hmem
    let Tbox := ssytToBoxTab S hlt
    let Tfn : Internal.YoungBox (ydToShape lam) → Fin (ydToShape mu).parts.length :=
      fun c => (Tbox.val c).cast hlen.symm
    have hTfn_mem :
        Tfn ∈ Internal.semiStdYoungTabFinset (ydToShape lam) (ydToShape mu).parts.length := by
      rw [Internal.mem_semiStdYoungTabFinset_iff]
      have hssyt := (Internal.mem_semiStdYoungTabFinset_iff _).mp Tbox.prop
      exact ⟨fun a b h1 h2 => hssyt.1 a b h1 h2, fun a b h1 h2 => hssyt.2 a b h1 h2⟩
    refine ⟨Tfn, Finset.mem_filter.mpr ⟨hTfn_mem, fun a => ?_⟩, ?_⟩
    · have hcard :
          (Finset.univ.filter fun c : Internal.YoungBox (ydToShape lam) => Tfn c = a).card =
          (lam.cells.filter fun c => S c.fst c.snd = a.val).card := by
        refine Finset.card_bij (fun c _ => c.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact Finset.mem_filter.mpr
            ⟨by rw [← youngCells_ydToShape lam]; exact c.prop, congrArg Fin.val hc⟩
        · intro c hc
          obtain ⟨hcm, hval⟩ := Finset.mem_filter.mp hc
          have hc' : (c.fst, c.snd) ∈ Internal.youngCells (ydToShape lam) := by
            rw [youngCells_ydToShape]; exact hcm
          exact ⟨⟨c, hc'⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.ext hval, rfl⟩
      rw [hcard, shapePart_ydToShape]
      exact hwt (a.cast hlen)
    · convert boxTabToSSYT_ssytToBoxTab S hlt using 2
      apply Subtype.ext
      funext c
      exact Fin.ext rfl

/-- Diagonal Kostka number: `K_{λ, λ} = 1`. -/
theorem kostkaNum_self (lam : YoungDiagram) : kostkaNum lam lam = 1 := by
  rw [kostkaNum_eq_internal]
  exact (Internal.kostkaNum_diag_and_dominatedBy (ydToShape lam) (ydToShape lam)).1

/-- Kostka dominance triangularity: `K_{λ, μ} ≠ 0 → μ ⊴ λ`. -/
theorem dominatedBy_of_kostkaNum_ne_zero {lam mu : YoungDiagram} (h : kostkaNum lam mu ≠ 0) :
    DominatedBy mu lam := by
  rw [kostkaNum_eq_internal] at h
  obtain ⟨hsz, hpre⟩ := (Internal.kostkaNum_diag_and_dominatedBy (ydToShape lam) (ydToShape mu)).2 h
  rw [shapeSize_ydToShape, shapeSize_ydToShape] at hsz
  refine ⟨hsz, fun k => ?_⟩
  have hk := hpre k
  simp only [shapePart_ydToShape] at hk
  exact hk

/-- Young diagrams with at most `m` rows (`lam.colLen 0 ≤ m`). -/
abbrev BoundedYoungDiagram (m : ℕ) : Type :=
  { lam : YoungDiagram // lam.colLen 0 ≤ m }

private def boundedShapeEquiv (m : ℕ) :
    Internal.BoundedYoungShape m ≃ BoundedYoungDiagram m where
  toFun s := ⟨shapeToYd s.val, by rw [← length_ydToShape, ydToShape_shapeToYd]; exact s.prop⟩
  invFun lam := ⟨ydToShape lam.val, by rw [length_ydToShape]; exact lam.prop⟩
  left_inv s := Subtype.ext (ydToShape_shapeToYd s.val)
  right_inv lam := Subtype.ext (shapeToYd_ydToShape lam.val)

/-- Free `R`-module Schur basis `{s_λ : ℓ(λ) ≤ m}` of `MvPolynomial.symmetricSubalgebra (Fin m) R`
over every commutative ring `R` (including `ℤ`, `ZMod 1`, `ZMod 2`, `ZMod 4`, and `m = 0`). -/
noncomputable def schurBasisSymmetricSubalgebra (R : Type u) [CommRing R] (m : ℕ) :
    Module.Basis (BoundedYoungDiagram m) R (MvPolynomial.symmetricSubalgebra (Fin m) R) :=
  ((Internal.schurBasisSymmMvSubmodule R m).map (symmSubmoduleEquiv R m)).reindex
    (boundedShapeEquiv m)

/-- Evaluation formula for `schurBasisSymmetricSubalgebra`. -/
theorem schurBasisSymmetricSubalgebra_apply (R : Type u) [CommRing R] (m : ℕ)
    (lam : BoundedYoungDiagram m) :
    (schurBasisSymmetricSubalgebra R m lam).val = schurMvPoly R m lam.val := by
  unfold schurBasisSymmetricSubalgebra
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, schurMvPoly_eq_internal]
  exact Internal.schurBasisSymmMvSubmodule_apply R m ((boundedShapeEquiv m).symm lam)

end

end Cslib.Combinatorics.PieriAndKostkaSchurBasis
