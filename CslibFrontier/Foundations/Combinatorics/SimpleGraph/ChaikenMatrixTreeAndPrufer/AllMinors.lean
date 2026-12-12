/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian

import CslibFrontier.Foundations.GroupTheory.Perm.InvariantSign
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Chaiken's All-Minors Weighted Directed Matrix-Tree Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
all-`CommRing` formalization of Chaiken's (1982) all-minors weighted directed matrix-tree theorem
and its directed specializations over `Matrix.laplacian`
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian`).

For single-root `W = U = {r}` on general vertex types, see
`CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree`
(`Digraph.det_laplacian_submatrix_eq_finsum_isInArborescence`).

## Main definitions

* `finsetComplMinor`: square submatrix obtained by deleting equal-size row and column sets `W`, `U`.
* `IsRootedInForest`: `Prop`-valued structure characterizing spanning `W`-rooted directed
  in-forest parent functions on `Fin n`.
* `IsChaikenForest`: `Prop`-valued structure for Chaiken `(W, U)`-forests.
* `chaikenInversions`, `chaikenSign`, `forestArcWeight`: root-matching inversion count, exact
  Chaiken sign `∈ {-1, 1}`, and arc-weight monomial `∏_{i ∈ Wᶜ} w i (f i)`.
* `rootStepDist`: distance along parent pointers from a vertex to the root set `W`.

## Main results

* `chaiken_all_minors_matrix_tree`: **Chaiken's all-minors weighted directed matrix-tree theorem**
  over *every* commutative ring `R` (including `ℤ`, `ZMod 2`, `ZMod 4`, and `MvPolynomial`).
* `chaiken_principal_minor_inForest`: unsigned multi-root principal-minor specialization (`W = U`).
* `chaiken_single_cofactor`: Tutte single-root cofactor column-independence law.
* `chaiken_two_root_transfer_minor`: two-root electrical transfer-minor identity.

## Implementation notes

The proof expands `det (w.laplacian|_{Wᶜ × Uᶜ})` multilinearily by rows over all valid parent
functions `f` (`IsValidParent W f`), separating each weight monomial `forestArcWeight w W f` from a
pure integer determinant `(basisDiffMinorInt W U hWU f).det` so the result holds over every
`CommRing R` via `Int.cast` without dividing by `2`. Non-rooted parent functions contain a directed
cycle outside `W`, giving a vanishing row combination. Rooted parent functions are bordered by an
identity block on `W × U` and right-multiplied by a unit-determinant reachability matrix `E`
(whose determinant is evaluated directly via `Matrix.det_eq_prod_diag_of_weight` using
`n - rootStepDist W f i`), collapsing the determinant to the root-matching permutation matrix times
the bordering permutation sign.

## References

* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* S. Chaiken and D. J. Kleitman, *Matrix tree theorems*, J. Combin. Theory Ser. A 24 (1978).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

universe u

/-- The `(n - W.card) × (n - W.card)` submatrix of `M` obtained by deleting row set `W` and
column set `U` (`W.card = U.card`), keeping `Wᶜ` and `Uᶜ` in canonical increasing `Fin n` order. -/
@[expose] def finsetComplMinor {R : Type u} {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (W U : Finset (Fin n)) (hWU : W.card = U.card) :
    Matrix (Fin Wᶜ.card) (Fin Wᶜ.card) R :=
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  M.submatrix (Wᶜ.orderEmbOfFin rfl) (Uᶜ.orderEmbOfFin hcompl)

/-- `f : Fin n → Fin n` is a spanning `W`-rooted in-forest: `f` fixes every `r ∈ W`, moves every
`i ∉ W` to a parent `f i ≠ i`, and reaches `W` within `n` steps from every vertex (`f^[n] i ∈ W`
is the unique root of `i`'s component). -/
structure IsRootedInForest {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  /-- Every root `r ∈ W` is a fixed point of `f`. -/
  fixed_on_roots : ∀ r ∈ W, f r = r
  /-- Every non-root `i ∉ W` has a distinct parent `f i ≠ i`. -/
  ne_self_of_notMem : ∀ i : Fin n, i ∉ W → f i ≠ i
  /-- Iterating `f` `n` times sends every vertex into the root set `W`. -/
  iterate_mem : ∀ i : Fin n, f^[n] i ∈ W

/-- Computable decidability instance for `IsRootedInForest`. -/
instance instDecidableIsRootedInForest {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsRootedInForest W f) :=
  decidable_of_iff
    ((∀ r ∈ W, f r = r) ∧ (∀ i : Fin n, i ∉ W → f i ≠ i) ∧ ∀ i : Fin n, f^[n] i ∈ W)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- `f : Fin n → Fin n` is a Chaiken `(W, U)`-forest: a spanning `W`-rooted in-forest for which
`f^[n]` maps `U` surjectively onto `W` (`U.image (f^[n]) = W`). When `W.card = U.card`, this
surjection is bijective, so every `W`-rooted tree component contains a unique vertex of `U`. -/
structure IsChaikenForest {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  /-- `f` is a spanning `W`-rooted in-forest. -/
  isRootedInForest : IsRootedInForest W f
  /-- The root map `f^[n]` sends `U` onto `W`. -/
  image_iterate_eq : U.image (f^[n]) = W

/-- Computable decidability instance for `IsChaikenForest`. -/
instance instDecidableIsChaikenForest {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsChaikenForest W U f) :=
  decidable_of_iff (IsRootedInForest W f ∧ U.image (f^[n]) = W)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Number of root-matching inversions `{(u₁, u₂) ∈ U × U | u₁ < u₂ ∧ f^[n] u₂ < f^[n] u₁}`. -/
@[expose] def chaikenInversions {n : ℕ} (U : Finset (Fin n)) (f : Fin n → Fin n) : ℕ :=
  ((U ×ˢ U).filter fun p : Fin n × Fin n => p.fst < p.snd ∧ f^[n] p.snd < f^[n] p.fst).card

/-- Exact Chaiken sign `(-1) ^ (∑_{w ∈ W} w + ∑_{u ∈ U} u + chaikenInversions U f) ∈ {-1, 1}`. -/
@[expose] def chaikenSign {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) : ℤ :=
  (-1 : ℤ) ^ ((∑ w ∈ W, w.val) + (∑ u ∈ U, u.val) + chaikenInversions U f)

/-- Arc-weight monomial `∏_{i ∈ Wᶜ} w i (f i)` of a `W`-rooted in-forest `f`. -/
@[expose] def forestArcWeight {R : Type u} [CommRing R] {n : ℕ}
    (w : Matrix (Fin n) (Fin n) R) (W : Finset (Fin n)) (f : Fin n → Fin n) : R :=
  ∏ i ∈ Wᶜ, w i (f i)

/-- Number of initial steps `< n` along `f` from `i` that remain outside the root set `W`. For a
`W`-rooted in-forest `f`, this equals the exact distance from `i` to its unique root in `W`. -/
@[expose] def rootStepDist {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin n) : ℕ :=
  ((Finset.range n).filter fun s => f^[s] i ∉ W).card

/-- In a `W`-rooted in-forest, a vertex and its parent share the same root
`f^[n] (f i) = f^[n] i`. -/
theorem IsRootedInForest.iterate_step {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) (i : Fin n) :
    f^[n] (f i) = f^[n] i := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
    hf.fixed_on_roots _ (hf.iterate_mem i)]

/-- Roots in `W` have distance `0` to `W`. -/
theorem rootStepDist_zero_of_mem {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) {r : Fin n} (hr : r ∈ W) :
    rootStepDist W f r = 0 := by
  dsimp only [rootStepDist]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  rw [Function.iterate_fixed (hf.fixed_on_roots _ hr) s]
  exact not_not.mpr hr

/-- Stepping from a non-root `i ∉ W` to its parent `f i` decreases `rootStepDist` by `1`. -/
theorem rootStepDist_step {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) {i : Fin n} (hi : i ∉ W) :
    rootStepDist W f (f i) + 1 = rootStepDist W f i := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Fin.pos i)
  have hsplit : ((Finset.range (n' + 1)).filter fun s => f^[s] i ∉ W) =
      insert 0 (((Finset.range n').filter fun s => f^[s] (f i) ∉ W).map
        ⟨Nat.succ, Nat.succ_injective⟩) := by
    ext s
    cases s with
    | zero => simp [hi]
    | succ s => simp [Function.iterate_succ_apply]
  have hlast_in : f^[n'] (f i) ∈ W := by
    rw [← Function.iterate_succ_apply]
    exact hf.iterate_mem i
  have hsame : ((Finset.range (n' + 1)).filter fun s => f^[s] (f i) ∉ W) =
      (Finset.range n').filter fun s => f^[s] (f i) ∉ W := by
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (not_not.mpr hlast_in)]
  have h0_not : (0 : ℕ) ∉ ((Finset.range n').filter fun s => f^[s] (f i) ∉ W).map
      ⟨Nat.succ, Nat.succ_injective⟩ := by
    simp
  dsimp only [rootStepDist]
  rw [hsplit, hsame, Finset.card_insert_of_notMem h0_not, Finset.card_map]

/-! #### Private helpers for Chaiken's all-minors determinant theorem -/

private structure IsValidParent {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  fixed_on_roots : ∀ r ∈ W, f r = r
  ne_self_of_notMem : ∀ i : Fin n, i ∉ W → f i ≠ i

private instance instDecidableIsValidParent {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsValidParent W f) :=
  decidable_of_iff ((∀ r ∈ W, f r = r) ∧ ∀ i : Fin n, i ∉ W → f i ≠ i)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

private theorem orderEmbOfFin_symm_val {α : Type _} [LinearOrder α] (S : Finset α) {k : ℕ}
    (hk : S.card = k) {x : α} (hx : x ∈ S) :
    S.orderEmbOfFin hk ((S.orderIsoOfFin hk).symm ⟨x, hx⟩) = x := by
  change ((S.orderIsoOfFin hk) ((S.orderIsoOfFin hk).symm ⟨x, hx⟩)).val = x
  rw [(S.orderIsoOfFin hk).apply_symm_apply]

private def basisDiffMinorInt {n : ℕ} (W U : Finset (Fin n)) (hWU : W.card = U.card)
    (f : Fin n → Fin n) : Matrix (Fin Wᶜ.card) (Fin Wᶜ.card) ℤ :=
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  let rEmb := Wᶜ.orderEmbOfFin rfl
  let cEmb := Uᶜ.orderEmbOfFin hcompl
  Matrix.of fun a b =>
    (if rEmb a = cEmb b then 1 else 0) - (if f (rEmb a) = cEmb b then 1 else 0)

private theorem det_finsetComplMinor_eq_sum_validParent {R : Type u} [CommRing R] {n : ℕ}
    (w : Matrix (Fin n) (Fin n) R) (W U : Finset (Fin n)) (hWU : W.card = U.card) :
    (finsetComplMinor w.laplacian W U hWU).det =
      ∑ f ∈ Finset.univ.filter (IsValidParent W),
        ((basisDiffMinorInt W U hWU f).det : R) * forestArcWeight w W f := by
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  set rEmb := Wᶜ.orderEmbOfFin rfl with hrEmb_def
  set cEmb := Uᶜ.orderEmbOfFin hcompl with hcEmb_def
  -- Phase 1: Write each row `a` of the minor as a sum over non-self neighbors `v ≠ rEmb a`.
  let Choices := ∀ a : Fin Wᶜ.card, {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}
  let rowTerm (a : Fin Wᶜ.card) (v : {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}) :
      Fin Wᶜ.card → R :=
    w (rEmb a) v.val • fun b : Fin Wᶜ.card =>
      (if rEmb a = cEmb b then (1 : R) else 0) - (if v.val = cEmb b then 1 else 0)
  have hmat : finsetComplMinor w.laplacian W U hWU =
      Matrix.of fun a : Fin Wᶜ.card =>
        ∑ v : {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}, rowTerm a v := by
    ext a b
    have hrow_rhs :
        (Matrix.of fun a' : Fin Wᶜ.card =>
          ∑ v : {v : Fin n // v ∈ Finset.univ.erase (rEmb a')}, rowTerm a' v) a b =
        (∑ x ∈ Finset.univ.erase (rEmb a), if rEmb a = cEmb b then w (rEmb a) x else 0) -
          (∑ x ∈ Finset.univ.erase (rEmb a), if x = cEmb b then w (rEmb a) x else 0) := by
      simp only [Matrix.of_apply, Finset.sum_apply, rowTerm, Pi.smul_apply, smul_eq_mul]
      simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.univ.erase (rEmb a))
          (fun x => if rEmb a = cEmb b then w (rEmb a) x else 0),
        Finset.sum_attach (Finset.univ.erase (rEmb a))
          (fun x => if x = cEmb b then w (rEmb a) x else 0)]
    rw [hrow_rhs, finsetComplMinor, Matrix.submatrix_apply, Matrix.laplacian_apply,
      ← hrEmb_def, ← hcEmb_def]
    by_cases hab : rEmb a = cEmb b
    · have hnot : cEmb b ∉ Finset.univ.erase (rEmb a) := by simp [← hab]
      have hzero : (∑ x ∈ Finset.univ.erase (rEmb a),
          if x = cEmb b then w (rEmb a) x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hnot
      rw [hzero, sub_zero, ← hab]
      simp only [↓reduceIte]
      have herase := Finset.add_sum_erase Finset.univ (fun x => w (rEmb a) x)
        (Finset.mem_univ (rEmb a))
      rw [← herase, add_sub_cancel_left]
    · have hmem : cEmb b ∈ Finset.univ.erase (rEmb a) :=
        Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
      have hsingle : (∑ x ∈ Finset.univ.erase (rEmb a),
          if x = cEmb b then w (rEmb a) x else 0) = w (rEmb a) (cEmb b) := by
        rw [Finset.sum_eq_single (cEmb b)
          (fun x _ hx => ite_eq_right_iff.mpr fun h => absurd h hx)
          (fun h => absurd hmem h), ite_eq_left rfl]
      simp [hab, hsingle]
  -- Phase 2: Expand the determinant multilinearily by rows.
  have hdet : (Matrix.of fun a : Fin Wᶜ.card =>
      ∑ v : {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}, rowTerm a v).det =
      ∑ g : Choices, (∏ a : Fin Wᶜ.card, w (rEmb a) (g a).val) *
        (Matrix.of fun a b : Fin Wᶜ.card =>
          (if rEmb a = cEmb b then (1 : R) else 0) - (if (g a).val = cEmb b then 1 else 0)).det :=
    ((Matrix.detRowAlternating :
        (Fin Wᶜ.card → R) [⋀^Fin Wᶜ.card]→ₗ[R] R).toMultilinearMap.map_sum rowTerm).trans
      (Finset.sum_congr rfl fun g _ => by
        dsimp only [rowTerm]
        rw [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl)
  rw [hmat, hdet]
  -- Phase 3: Reindex parent choices `g : Choices` by valid parent functions `f : Fin n → Fin n`.
  let toParent (g : Choices) (i : Fin n) : Fin n :=
    if hi : i ∈ Wᶜ then (g ((Wᶜ.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val else i
  have htoParent_rEmb (g : Choices) (a : Fin Wᶜ.card) : toParent g (rEmb a) = (g a).val := by
    have hmem : rEmb a ∈ Wᶜ := Finset.orderEmbOfFin_mem Wᶜ rfl a
    dsimp only [toParent]
    rw [dite_eq_left hmem]
    have ha : (Wᶜ.orderIsoOfFin rfl).symm ⟨rEmb a, hmem⟩ = a :=
      (Wᶜ.orderIsoOfFin rfl).symm_apply_apply a
    rw [ha]
  refine Finset.sum_nbij toParent ?_ ?_ ?_ ?_
  · intro g _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨fun r hr => ?_, fun i hi => ?_⟩⟩
    · have hnot : r ∉ Wᶜ := by simpa only [Finset.mem_compl, not_not] using hr
      dsimp only [toParent]
      rw [dite_eq_right hnot]
    · have hmem : i ∈ Wᶜ := Finset.mem_compl.mpr hi
      dsimp only [toParent]
      rw [dite_eq_left hmem]
      set a := (Wᶜ.orderIsoOfFin rfl).symm ⟨i, hmem⟩
      have hga := (Finset.mem_erase.mp (g a).property).left
      have hrEmb : rEmb a = i := orderEmbOfFin_symm_val Wᶜ rfl hmem
      exact fun heq => hga (heq.trans hrEmb.symm)
  · intro g₁ _ g₂ _ hfg
    funext a
    apply Subtype.ext
    have h := congrFun hfg (rEmb a)
    rwa [htoParent_rEmb, htoParent_rEmb] at h
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf
    let g : Choices := fun a =>
      ⟨f (rEmb a), Finset.mem_erase.mpr
        ⟨hf.right.ne_self_of_notMem (rEmb a)
            (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl a)),
          Finset.mem_univ _⟩⟩
    refine ⟨g, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    funext i
    by_cases hiW : i ∈ W
    · have hi : i ∉ Wᶜ := fun hc => Finset.mem_compl.mp hc hiW
      dsimp only [toParent]
      rw [dite_eq_right hi]
      exact (hf.right.fixed_on_roots i hiW).symm
    · have hi : i ∈ Wᶜ := Finset.mem_compl.mpr hiW
      dsimp only [toParent, g]
      rw [dite_eq_left hi, orderEmbOfFin_symm_val Wᶜ rfl hi]
  · intro g _
    have hprod : (∏ a : Fin Wᶜ.card, w (rEmb a) (g a).val) = forestArcWeight w W (toParent g) := by
      dsimp only [forestArcWeight]
      have hmap := Finset.prod_map Finset.univ rEmb.toEmbedding fun i => w i (toParent g i)
      rw [hrEmb_def, Finset.map_orderEmbOfFin_univ Wᶜ rfl] at hmap
      rw [hmap]
      exact Finset.prod_congr rfl fun a _ => by
        rw [RelEmbedding.coe_toEmbedding, ← hrEmb_def, htoParent_rEmb]
    have hdetInt : (Matrix.of fun a b : Fin Wᶜ.card =>
        (if rEmb a = cEmb b then (1 : R) else 0) - (if (g a).val = cEmb b then 1 else 0)).det =
        ((basisDiffMinorInt W U hWU (toParent g)).det : R) := by
      rw [Int.cast_det]
      congr 1
      ext a b
      simp [basisDiffMinorInt, ← hrEmb_def, ← hcEmb_def, htoParent_rEmb]
    rw [hprod, hdetInt, mul_comm]

private theorem iterate_notMem_of_iterate_notMem {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hfix : ∀ r ∈ W, f r = r) {i : Fin n} (hni : f^[n] i ∉ W) :
    ∀ t : ℕ, f^[t] i ∉ W := by
  intro t ht
  rcases le_or_gt t n with hle | _
  · have h1 : f^[n] i = f^[n - t] (f^[t] i) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    rw [h1, Function.iterate_fixed (hfix _ ht) (n - t)] at hni
    exact hni ht
  · have hex : ∃ d, f^[d] i ∈ W := ⟨t, ht⟩
    let d := Nat.find hex
    have hd_mem : f^[d] i ∈ W := Nat.find_spec hex
    have hd_min : ∀ s < d, f^[s] i ∉ W := fun s hs => Nat.find_min hex hs
    have hinj : Function.Injective fun s : Fin d => f^[s.val] i := by
      intro s₁ s₂ hs
      by_contra hne
      have hshift : ∀ a b : Fin d, a.val < b.val → f^[a.val] i = f^[b.val] i → False := by
        intro a b hab heq_ab
        have hsub : d - (b.val - a.val) < d := by omega
        have hidx : d - b.val + a.val = d - (b.val - a.val) := by omega
        have heq_it : f^[d - (b.val - a.val)] i = f^[d] i := by
          calc f^[d - (b.val - a.val)] i
              = f^[d - b.val] (f^[a.val] i) := by
                rw [← Function.iterate_add_apply, hidx]
            _ = f^[d - b.val] (f^[b.val] i) := by rw [heq_ab]
            _ = f^[d] i := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt b.isLt)]
        exact hd_min _ hsub (heq_it ▸ hd_mem)
      rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt'
      · exact hshift s₁ s₂ hlt hs
      · exact hne (Fin.ext heq)
      · exact hshift s₂ s₁ hgt' hs.symm
    have hd_le : d ≤ n := by
      have hc := Fintype.card_le_of_injective (fun s : Fin d => f^[s.val] i) hinj
      simpa only [Fintype.card_fin] using hc
    have hn_eq : f^[n] i = f^[d] i := by
      calc f^[n] i = f^[n - d] (f^[d] i) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hd_le]
        _ = f^[d] i := Function.iterate_fixed (hfix _ hd_mem) (n - d)
    exact hni (hn_eq ▸ hd_mem)

private theorem det_basisDiffMinorInt_of_not_rooted {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) {f : Fin n → Fin n} (hval : IsValidParent W f)
    (hnot : ¬ ∀ i : Fin n, f^[n] i ∈ W) :
    (basisDiffMinorInt W U hWU f).det = 0 := by
  -- Phase 1: Extract a directed cycle `Cval ⊆ Wᶜ` from a vertex never reaching `W`.
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hout : ∀ t : ℕ, f^[t] i₀ ∉ W := iterate_notMem_of_iterate_notMem hval.fixed_on_roots hi₀
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨t₁, t₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (n + 1) => f^[t.val] i₀) hcard
  have hex : ∃ a b : Fin (n + 1), a.val < b.val ∧ f^[a.val] i₀ = f^[b.val] i₀ := by
    rcases lt_trichotomy t₁.val t₂.val with hlt | hval_eq | hgt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact absurd (Fin.ext hval_eq) hne
    · exact ⟨t₂, t₁, hgt, heq.symm⟩
  obtain ⟨a, b, hab, hab_eq⟩ := hex
  let c := f^[a.val] i₀
  let L := b.val - a.val
  have hL : 1 ≤ L := by omega
  have hcL : f^[L] c = c := by
    dsimp only [c, L]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hab), hab_eq.symm]
  let Cval : Finset (Fin n) := (Finset.range L).image fun s => f^[s] c
  have hc_mem_C : c ∈ Cval :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, rfl⟩
  have hC_sub : ∀ v ∈ Cval, v ∈ Wᶜ := by
    intro v hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_compl]
    dsimp only [c]
    rw [← Function.iterate_add_apply]
    exact hout (s + a.val)
  have hf_maps : ∀ v ∈ Cval, f v ∈ Cval := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hs
    rw [← Function.iterate_succ_apply' f s c]
    by_cases hsL : s + 1 < L
    · exact Finset.mem_image.mpr ⟨s + 1, Finset.mem_range.mpr hsL, rfl⟩
    · have hs_eq : s + 1 = L := by omega
      rw [Nat.succ_eq_add_one, hs_eq, hcL]
      exact hc_mem_C
  have hf_left_inv : ∀ v ∈ Cval, f^[L - 1] (f v) = v := by
    intro v hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    calc f^[L - 1] (f (f^[s] c))
        = f^[(L - 1) + 1] (f^[s] c) := (Function.iterate_succ_apply f (L - 1) (f^[s] c)).symm
      _ = f^[L] (f^[s] c) := by rw [Nat.sub_add_cancel hL]
      _ = f^[s] (f^[L] c) := by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      _ = f^[s] c := by rw [hcL]
  -- Phase 2: Show the sum of rows indexed by `Cval` vanishes identically.
  let rEmb := Wᶜ.orderEmbOfFin rfl
  let a₀ : Fin Wᶜ.card := (Wᶜ.orderIsoOfFin rfl).symm ⟨c, hC_sub c hc_mem_C⟩
  have hrEmb_a₀ : rEmb a₀ = c := orderEmbOfFin_symm_val Wᶜ rfl (hC_sub c hc_mem_C)
  let coeff (idx : Fin Wᶜ.card) : ℤ := if rEmb idx ∈ Cval then 1 else 0
  have hrow_sum : (∑ idx : Fin Wᶜ.card, coeff idx • basisDiffMinorInt W U hWU f idx) = 0 := by
    funext col
    have hcompl : Uᶜ.card = Wᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hWU]
    let cEmb := Uᶜ.orderEmbOfFin hcompl
    have hsum_eq : ∀ g : Fin n → ℤ,
        (∑ idx : Fin Wᶜ.card, (if rEmb idx ∈ Cval then (1 : ℤ) else 0) * g (rEmb idx)) =
          ∑ v ∈ Cval, g v := by
      intro g
      have hmap :=
        Finset.sum_map Finset.univ rEmb.toEmbedding fun v => (if v ∈ Cval then (1 : ℤ) else 0) * g v
      dsimp only [rEmb] at hmap ⊢
      rw [Finset.map_orderEmbOfFin_univ Wᶜ rfl] at hmap
      calc (∑ idx : Fin Wᶜ.card,
            (if (Wᶜ.orderEmbOfFin rfl) idx ∈ Cval then (1 : ℤ) else 0) *
              g ((Wᶜ.orderEmbOfFin rfl) idx))
          = ∑ v ∈ Wᶜ, (if v ∈ Cval then (1 : ℤ) else 0) * g v := hmap.symm
        _ = ∑ v ∈ Wᶜ.filter (· ∈ Cval), g v := by
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        _ = ∑ v ∈ Cval, g v := by
            congr 1
            ext v
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hv => hC_sub v hv
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul, coeff, basisDiffMinorInt, Matrix.of_apply, mul_sub]
    rw [Finset.sum_sub_distrib,
      hsum_eq (fun v => if v = cEmb col then (1 : ℤ) else 0),
      hsum_eq (fun v => if f v = cEmb col then (1 : ℤ) else 0), sub_eq_zero]
    symm
    refine Finset.sum_nbij f (fun v hv => hf_maps v hv)
      (fun v₁ hv₁ v₂ hv₂ hfv => by
        have := congrArg (f^[L - 1]) hfv
        rwa [hf_left_inv v₁ hv₁, hf_left_inv v₂ hv₂] at this)
      (fun w hw => ⟨f^[L - 1] w, ?_, ?_⟩)
      (fun _ _ => rfl)
    · have hiter : ∀ t : ℕ, ∀ v ∈ Cval, f^[t] v ∈ Cval := by
        intro t
        induction t with
        | zero => exact fun v hv => hv
        | succ t ih =>
          intro v hv
          rw [Function.iterate_succ_apply']
          exact hf_maps _ (ih v hv)
      exact hiter (L - 1) w (Finset.mem_coe.mp hw)
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      calc f (f^[L - 1] (f^[s] c))
          = f^[(L - 1) + 1] (f^[s] c) := (Function.iterate_succ_apply' f (L - 1) (f^[s] c)).symm
        _ = f^[L] (f^[s] c) := by rw [Nat.sub_add_cancel hL]
        _ = f^[s] (f^[L] c) := by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
        _ = f^[s] c := by rw [hcL]
  -- Phase 3: Replace row `a₀` with the vanishing row combination to conclude `det = 0`.
  have hupd := Matrix.det_updateRow_sum (basisDiffMinorInt W U hWU f) a₀ coeff
  have hca₀ : coeff a₀ = 1 := by
    dsimp only [coeff]
    rw [hrEmb_a₀, ite_eq_left hc_mem_C]
  rw [hrow_sum, hca₀, one_smul] at hupd
  exact hupd.symm.trans (Matrix.det_eq_zero_of_row_eq_zero a₀ fun col => by
    simp only [Matrix.updateRow_self, Pi.zero_apply])

private def complSumEquiv {n : ℕ} (S : Finset (Fin n)) {m k : ℕ}
    (hm : Sᶜ.card = m) (hk : S.card = k) : Fin m ⊕ Fin k ≃ Fin n where
  toFun := Sum.elim (Sᶜ.orderEmbOfFin hm) (S.orderEmbOfFin hk)
  invFun x :=
    if hx : x ∈ S then Sum.inr ((S.orderIsoOfFin hk).symm ⟨x, hx⟩)
    else Sum.inl ((Sᶜ.orderIsoOfFin hm).symm ⟨x, Finset.mem_compl.mpr hx⟩)
  left_inv x := by
    cases x with
    | inl a =>
      have hnot : Sᶜ.orderEmbOfFin hm a ∉ S :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hm a)
      dsimp only [Sum.elim_inl]
      rw [dite_eq_right hnot]
      exact congrArg Sum.inl ((Sᶜ.orderIsoOfFin hm).symm_apply_apply a)
    | inr t =>
      have hmem : S.orderEmbOfFin hk t ∈ S := Finset.orderEmbOfFin_mem S hk t
      dsimp only [Sum.elim_inr]
      rw [dite_eq_left hmem]
      exact congrArg Sum.inr ((S.orderIsoOfFin hk).symm_apply_apply t)
  right_inv x := by
    dsimp only
    by_cases hx : x ∈ S
    · rw [dite_eq_left hx, Sum.elim_inr]
      exact orderEmbOfFin_symm_val S hk hx
    · rw [dite_eq_right hx, Sum.elim_inl]
      exact orderEmbOfFin_symm_val Sᶜ hm (Finset.mem_compl.mpr hx)

private theorem perm_sign_eq_pow_inversions {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
          p.fst < p.snd ∧ σ p.snd < σ p.fst).card := by
  rw [Equiv.Perm.sign_eq_prod_inversions, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, Finset.filter_filter, Finset.univ_product_univ]

private theorem card_filter_prod_orderEmbOfFin {n k : ℕ} (S : Finset (Fin n)) (hk : S.card = k)
    (P : Fin n → Fin n → Prop) [DecidableRel P] :
    ((S ×ˢ S).filter fun p : Fin n × Fin n => P p.fst p.snd).card =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
        P (S.orderEmbOfFin hk p.fst) (S.orderEmbOfFin hk p.snd)).card := by
  let emb : Fin k × Fin k ↪ Fin n × Fin n :=
    ⟨fun p => (S.orderEmbOfFin hk p.fst, S.orderEmbOfFin hk p.snd),
      fun p₁ p₂ h => Prod.ext ((S.orderEmbOfFin hk).injective (Prod.mk.inj h).left)
        ((S.orderEmbOfFin hk).injective (Prod.mk.inj h).right)⟩
  have hmap : (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
        P (S.orderEmbOfFin hk p.fst) (S.orderEmbOfFin hk p.snd)).map emb) =
      (S ×ˢ S).filter fun p : Fin n × Fin n => P p.fst p.snd := by
    ext ⟨x, y⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨i₁, i₂, hp, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨Finset.orderEmbOfFin_mem S hk i₁, Finset.orderEmbOfFin_mem S hk i₂⟩, hp⟩
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      refine ⟨(S.orderIsoOfFin hk).symm ⟨x, hx⟩, (S.orderIsoOfFin hk).symm ⟨y, hy⟩, ?_,
        Prod.ext (orderEmbOfFin_symm_val S hk hx) (orderEmbOfFin_symm_val S hk hy)⟩
      rwa [orderEmbOfFin_symm_val S hk hx, orderEmbOfFin_symm_val S hk hy]
  rw [← hmap, Finset.card_map]

private theorem compl_cross_inversions_identity {n k : ℕ} (S : Finset (Fin n)) (hk : S.card = k) :
    ((Sᶜ ×ˢ S).filter fun p : Fin n × Fin n => p.snd < p.fst).card +
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.fst < p.snd).card +
      (∑ s ∈ S, s.val) + k = k * n := by
  have hper_elem : ∀ s : Fin n,
      (Sᶜ.filter fun c => s < c).card + (S.filter fun s' => s < s').card + s.val + 1 = n := by
    intro s
    have hdisj : Disjoint (Sᶜ.filter fun c => s < c) (S.filter fun s' => s < s') :=
      Finset.disjoint_filter_filter disjoint_compl_left
    have hunion : (Sᶜ.filter fun c => s < c) ∪ (S.filter fun s' => s < s') =
        Finset.univ.filter fun y : Fin n => s < y := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    have hgt_add_le : (Finset.univ.filter fun y : Fin n => s < y).card +
        (Finset.univ.filter fun y : Fin n => y ≤ s).card = n := by
      have hcov := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun y : Fin n => s < y)
      simpa only [not_lt, Finset.card_univ, Fintype.card_fin] using hcov
    have hle_card : (Finset.univ.filter fun y : Fin n => y ≤ s).card = s.val + 1 := by
      refine Finset.card_nbij (fun y : Fin n => y.val) ?_ ?_ ?_
        |>.trans (Finset.card_range (s.val + 1))
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val] at hy
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))
      · intro y₁ _ y₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_range] at hm
        have hmn : m < n := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hm) s.isLt
        refine ⟨⟨m, hmn⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val]
        omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hsum := Finset.sum_congr (s₁ := S) rfl fun s _ => hper_elem s
  simp only [Finset.sum_add_distrib, Finset.sum_const, hk, smul_eq_mul] at hsum
  have hcross : (∑ s ∈ S, (Sᶜ.filter fun c => s < c).card) =
      ((Sᶜ ×ˢ S).filter fun p : Fin n × Fin n => p.snd < p.fst).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_filter]
  have hself : (∑ s ∈ S, (S.filter fun s' => s < s').card) =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.fst < p.snd).card := by
    have hprod : (∑ s ∈ S, (S.filter fun s' => s < s').card) =
        ((S ×ˢ S).filter fun p : Fin n × Fin n => p.fst < p.snd).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    rw [hprod, card_filter_prod_orderEmbOfFin S hk (· < ·)]
    congr 1
    ext p
    simp [(S.orderEmbOfFin hk).lt_iff_lt]
  omega

private theorem sign_complSumEquiv_trans_symm {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) (hcompl : Uᶜ.card = Wᶜ.card) :
    (Equiv.Perm.sign ((complSumEquiv U hcompl hWU.symm).trans
        (complSumEquiv W rfl rfl).symm) : ℤ) =
      (-1 : ℤ) ^ ((∑ w ∈ W, w.val) + (∑ u ∈ U, u.val)) := by
  have hmk : Wᶜ.card + W.card = n := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  let e₀ : Fin Wᶜ.card ⊕ Fin W.card ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  let σS (S : Finset (Fin n)) (hm : Sᶜ.card = Wᶜ.card) (hk : S.card = W.card) :
      Equiv.Perm (Fin n) :=
    e₀.symm.trans (complSumEquiv S hm hk)
  -- Phase 1: Express the sign of each block-sorting permutation `σS S` via cross-inversions.
  have hsign_σ : ∀ (S : Finset (Fin n)) (hm : Sᶜ.card = Wᶜ.card) (hk : S.card = W.card),
      (Equiv.Perm.sign (σS S hm hk) : ℤ) =
        (-1 : ℤ) ^ ((Sᶜ ×ˢ S).filter fun p : Fin n × Fin n => p.snd < p.fst).card := by
    intro S hm hk
    rw [perm_sign_eq_pow_inversions]
    congr 1
    let cEmb := Sᶜ.orderEmbOfFin hm
    let sEmb := S.orderEmbOfFin hk
    have happly_inl : ∀ a : Fin Wᶜ.card, σS S hm hk (e₀ (Sum.inl a)) = cEmb a := fun a => by
      dsimp only [σS, complSumEquiv]
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    have happly_inr : ∀ t : Fin W.card, σS S hm hk (e₀ (Sum.inr t)) = sEmb t := fun t => by
      dsimp only [σS, complSumEquiv]
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    have he₀_inl_val : ∀ a : Fin Wᶜ.card, (e₀ (Sum.inl a)).val = a.val := fun a => by simp [e₀]
    have he₀_inr_val : ∀ t : Fin W.card, (e₀ (Sum.inr t)).val = Wᶜ.card + t.val := fun t => by
      simp [e₀]
    have he₀_mono : ∀ x y : Fin Wᶜ.card ⊕ Fin W.card,
        e₀ x < e₀ y ↔
          (∃ a₁ a₂ : Fin Wᶜ.card, x = Sum.inl a₁ ∧ y = Sum.inl a₂ ∧ a₁ < a₂) ∨
          (∃ t₁ t₂ : Fin W.card, x = Sum.inr t₁ ∧ y = Sum.inr t₂ ∧ t₁ < t₂) ∨
          (∃ (a : Fin Wᶜ.card) (t : Fin W.card), x = Sum.inl a ∧ y = Sum.inr t) := by
      intro x y
      cases x with
      | inl a₁ =>
        cases y with
        | inl a₂ =>
          have hlt_iff : e₀ (Sum.inl a₁) < e₀ (Sum.inl a₂) ↔ a₁ < a₂ := by
            rw [Fin.lt_def, Fin.lt_def, he₀_inl_val, he₀_inl_val]
          rw [hlt_iff]
          simp
        | inr t₂ =>
          have hlt_val : (e₀ (Sum.inl a₁)).val < (e₀ (Sum.inr t₂)).val := by
            rw [he₀_inl_val, he₀_inr_val]
            omega
          exact ⟨fun _ => Or.inr (Or.inr ⟨a₁, t₂, rfl, rfl⟩), fun _ => Fin.lt_def.mpr hlt_val⟩
      | inr t₁ =>
        cases y with
        | inl a₂ =>
          have hnlt : ¬ e₀ (Sum.inr t₁) < e₀ (Sum.inl a₂) := by
            rw [Fin.lt_def, he₀_inr_val, he₀_inl_val]
            omega
          refine ⟨fun h => absurd h hnlt, fun h => False.elim ?_⟩
          rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> nomatch h
        | inr t₂ =>
          have hlt_iff : e₀ (Sum.inr t₁) < e₀ (Sum.inr t₂) ↔ t₁ < t₂ := by
            rw [Fin.lt_def, Fin.lt_def, he₀_inr_val, he₀_inr_val]
            omega
          rw [hlt_iff]
          simp
    refine Finset.card_nbij
      (fun p : Fin n × Fin n => (σS S hm hk p.fst, σS S hm hk p.snd)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp
      dsimp only
      obtain ⟨x, hx⟩ := e₀.surjective p.fst
      obtain ⟨y, hy⟩ := e₀.surjective p.snd
      rw [← hx, ← hy] at hp ⊢
      rcases (he₀_mono x y).mp hp.left with ⟨a₁, a₂, rfl, rfl, hlt⟩ | ⟨t₁, t₂, rfl, rfl, hlt⟩ |
        ⟨a, t, rfl, rfl⟩
      · rw [happly_inl, happly_inl] at hp
        exact absurd (cEmb.strictMono hlt) (not_lt.mpr (le_of_lt hp.right))
      · rw [happly_inr, happly_inr] at hp
        exact absurd (sEmb.strictMono hlt) (not_lt.mpr (le_of_lt hp.right))
      · rw [happly_inl, happly_inr] at hp ⊢
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.orderEmbOfFin_mem Sᶜ hm a, Finset.orderEmbOfFin_mem S hk t⟩, hp.right⟩
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      exact Prod.ext ((σS S hm hk).injective heq.left) ((σS S hm hk).injective heq.right)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      let a := (Sᶜ.orderIsoOfFin hm).symm ⟨q.fst, hq.left.left⟩
      let t := (S.orderIsoOfFin hk).symm ⟨q.snd, hq.left.right⟩
      have ha : cEmb a = q.fst := orderEmbOfFin_symm_val Sᶜ hm hq.left.left
      have ht : sEmb t = q.snd := orderEmbOfFin_symm_val S hk hq.left.right
      refine ⟨(e₀ (Sum.inl a), e₀ (Sum.inr t)), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨(he₀_mono _ _).mpr (Or.inr (Or.inr ⟨a, t, rfl, rfl⟩)), ?_⟩
        rw [happly_inl, happly_inr, ha, ht]
        exact hq.right
      · rw [Prod.mk.injEq, happly_inl, happly_inr, ha, ht]
        exact ⟨rfl, rfl⟩
  -- Phase 2: Multiply the `W` and `U` signs and cancel equal-parity terms via the index-sum law.
  have hrel : (complSumEquiv U hcompl hWU.symm).trans (complSumEquiv W rfl rfl).symm =
      (e₀.trans ((σS W rfl rfl)⁻¹ * σS U hcompl hWU.symm)).trans e₀.symm := by
    ext x
    simp [σS, Equiv.Perm.inv_def]
  have hsign_prod : Equiv.Perm.sign ((complSumEquiv U hcompl hWU.symm).trans
      (complSumEquiv W rfl rfl).symm) =
      Equiv.Perm.sign (σS W rfl rfl) * Equiv.Perm.sign (σS U hcompl hWU.symm) := by
    rw [hrel, Equiv.Perm.sign_trans_trans_symm, map_mul, Equiv.Perm.sign_inv]
  rw [hsign_prod, Units.val_mul, hsign_σ W rfl rfl, hsign_σ U hcompl hWU.symm, ← pow_add]
  have hW_id := compl_cross_inversions_identity W rfl
  have hU_id := compl_cross_inversions_identity U hWU.symm
  set IW := ((Wᶜ ×ˢ W).filter fun p : Fin n × Fin n => p.snd < p.fst).card
  set IU := ((Uᶜ ×ˢ U).filter fun p : Fin n × Fin n => p.snd < p.fst).card
  set Tk := ((Finset.univ ×ˢ Finset.univ).filter
    fun p : Fin W.card × Fin W.card => p.fst < p.snd).card
  set SW := ∑ w ∈ W, w.val
  set SU := ∑ u ∈ U, u.val
  have hsum_even : (IW + IU) + (SW + SU) + 2 * (Tk + W.card) = 2 * (W.card * n) := by omega
  have hpow_one : (-1 : ℤ) ^ ((IW + IU) + (SW + SU)) = 1 := by
    calc (-1 : ℤ) ^ ((IW + IU) + (SW + SU))
        = (-1 : ℤ) ^ ((IW + IU) + (SW + SU)) * ((-1 : ℤ) ^ 2) ^ (Tk + W.card) := by norm_num
      _ = (-1 : ℤ) ^ ((IW + IU) + (SW + SU) + 2 * (Tk + W.card)) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℤ) ^ (2 * (W.card * n)) := by rw [hsum_even]
      _ = ((-1 : ℤ) ^ 2) ^ (W.card * n) := by rw [pow_mul]
      _ = 1 := by norm_num
  calc (-1 : ℤ) ^ (IW + IU)
      = (-1 : ℤ) ^ (IW + IU) * (((-1 : ℤ) ^ 2) ^ (SW + SU)) := by norm_num
    _ = (-1 : ℤ) ^ ((IW + IU) + (SW + SU)) * (-1 : ℤ) ^ (SW + SU) := by
        rw [← pow_mul, mul_comm 2 (SW + SU), pow_mul, pow_two, ← mul_assoc, ← pow_add]
    _ = (-1 : ℤ) ^ (SW + SU) := by rw [hpow_one, one_mul]

private theorem det_basisDiffMinorInt_of_rooted {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) {f : Fin n → Fin n} (hf : IsRootedInForest W f) :
    (basisDiffMinorInt W U hWU f).det =
      if U.image (f^[n]) = W then chaikenSign W U f else 0 := by
  have hcompl : Uᶜ.card = Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hWU]
  set rEmb := Wᶜ.orderEmbOfFin rfl with hrEmb_def
  set wEmb := W.orderEmbOfFin rfl with hwEmb_def
  set cEmb := Uᶜ.orderEmbOfFin hcompl with hcEmb_def
  set uEmb := U.orderEmbOfFin hWU.symm with huEmb_def
  let eW := complSumEquiv W rfl rfl
  let eU := complSumEquiv U hcompl hWU.symm
  -- Phase 1: Border `basisDiffMinorInt W U hWU f` into an `n × n` matrix `N`.
  let N : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if hi : i ∈ W then
      if uEmb ((W.orderIsoOfFin rfl).symm ⟨i, hi⟩) = j then 1 else 0
    else
      (if i = j then 1 else 0) - (if f i = j then 1 else 0)
  let B₁₂ : Matrix (Fin Wᶜ.card) (Fin W.card) ℤ := Matrix.of fun a s =>
    (if rEmb a = uEmb s then 1 else 0) - (if f (rEmb a) = uEmb s then 1 else 0)
  have hN_sub : N.submatrix eW eU =
      Matrix.fromBlocks (basisDiffMinorInt W U hWU f) B₁₂ 0
        (1 : Matrix (Fin W.card) (Fin W.card) ℤ) := by
    ext x y
    cases x with
    | inl a =>
      have ha_not : rEmb a ∉ W := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl a)
      cases y with
      | inl b =>
        change N (rEmb a) (cEmb b) = basisDiffMinorInt W U hWU f a b
        dsimp only [N, basisDiffMinorInt]
        rw [Matrix.of_apply, Matrix.of_apply, dite_eq_right ha_not, ← hrEmb_def, ← hcEmb_def]
      | inr s =>
        change N (rEmb a) (uEmb s) = B₁₂ a s
        dsimp only [N, B₁₂]
        rw [Matrix.of_apply, Matrix.of_apply, dite_eq_right ha_not]
    | inr t =>
      have ht_mem : wEmb t ∈ W := Finset.orderEmbOfFin_mem W rfl t
      have ht_symm : (W.orderIsoOfFin rfl).symm ⟨wEmb t, ht_mem⟩ = t :=
        (W.orderIsoOfFin rfl).symm_apply_apply t
      cases y with
      | inl b =>
        have hne : uEmb t ≠ cEmb b := by
          intro heq
          have hu : uEmb t ∈ U := Finset.orderEmbOfFin_mem U hWU.symm t
          have hc : cEmb b ∉ U := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Uᶜ hcompl b)
          exact hc (heq ▸ hu)
        change N (wEmb t) (cEmb b) = 0
        dsimp only [N]
        rw [Matrix.of_apply, dite_eq_left ht_mem, ht_symm, ite_eq_right hne]
      | inr s =>
        change N (wEmb t) (uEmb s) = (1 : Matrix (Fin W.card) (Fin W.card) ℤ) t s
        dsimp only [N]
        rw [Matrix.of_apply, dite_eq_left ht_mem, ht_symm, Matrix.one_apply]
        simp only [uEmb.eq_iff_eq]
  have hdet_border : (basisDiffMinorInt W U hWU f).det =
      (Equiv.Perm.sign (eU.trans eW.symm) : ℤ) * N.det := by
    have hreidx : (Matrix.fromBlocks (basisDiffMinorInt W U hWU f) B₁₂ 0
        (1 : Matrix (Fin W.card) (Fin W.card) ℤ)).reindex eW eU = N := by
      rw [← hN_sub]
      ext i j
      simp
    have hdetN := Matrix.det_reindex eW eU
      (Matrix.fromBlocks (basisDiffMinorInt W U hWU f) B₁₂ 0
        (1 : Matrix (Fin W.card) (Fin W.card) ℤ))
    rw [hreidx, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Int.cast_id] at hdetN
    calc (basisDiffMinorInt W U hWU f).det
        = ((Equiv.Perm.sign (eU.trans eW.symm) * Equiv.Perm.sign (eU.trans eW.symm) : ℤˣ) : ℤ) *
            (basisDiffMinorInt W U hWU f).det := by
          rw [Int.units_mul_self, Units.val_one, one_mul]
      _ = (Equiv.Perm.sign (eU.trans eW.symm) : ℤ) * N.det := by
          rw [Units.val_mul, mul_assoc, ← hdetN]
  -- Phase 2: Define the unit-determinant reachability matrix `E` and verify `E.det = 1`.
  let E : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j ∈ W then
      if f^[n] i = j then 1 else 0
    else
      ∑ s ∈ Finset.range n, if f^[s] i = j then 1 else 0
  have hE_diff_Wc : ∀ (i j : Fin n), j ∉ W →
      E i j - E (f i) j = if i = j then 1 else 0 := by
    intro i j hj
    dsimp only [E]
    rw [Matrix.of_apply, Matrix.of_apply, ite_eq_right hj, ite_eq_right hj]
    have hlast : (if f^[n] i = j then (1 : ℤ) else 0) = 0 :=
      ite_eq_right fun heq : f^[n] i = j => hj (heq ▸ hf.iterate_mem i)
    have hsum1 := Finset.sum_range_succ (fun s => if f^[s] i = j then (1 : ℤ) else 0) n
    have hsum2 := Finset.sum_range_succ' (fun s => if f^[s] i = j then (1 : ℤ) else 0) n
    rw [hlast, add_zero] at hsum1
    have hshift : (∑ s ∈ Finset.range n, if f^[s + 1] i = j then (1 : ℤ) else 0) =
        ∑ s ∈ Finset.range n, if f^[s] (f i) = j then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun s _ => by rw [Function.iterate_succ_apply]
    rw [hshift, Function.iterate_zero_apply] at hsum2
    linarith [hsum1.symm.trans hsum2]
  have hd_le_n : ∀ i : Fin n, rootStepDist W f i ≤ n := fun i =>
    le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hd_iter : ∀ (s : ℕ) (i : Fin n), f^[s] i ∉ W →
      rootStepDist W f (f^[s] i) + s = rootStepDist W f i := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro i hsi
      have hsi0 : f^[s] i ∉ W := fun h =>
        hsi (by
          rw [Function.iterate_succ_apply', hf.fixed_on_roots _ h]
          exact h)
      have hstep := rootStepDist_step hf hsi0
      rw [← Function.iterate_succ_apply' f s i, Nat.succ_eq_add_one] at hstep
      have hprev := ih i hsi0
      omega
  have hE_det : E.det = 1 := by
    rw [Matrix.det_eq_prod_diag_of_weight E (fun i => n - rootStepDist W f i)]
    · refine Finset.prod_eq_one fun i _ => ?_
      dsimp only [E]
      rw [Matrix.of_apply]
      by_cases hi : i ∈ W
      · rw [ite_eq_left hi, Function.iterate_fixed (hf.fixed_on_roots _ hi) n, ite_eq_left rfl]
      · rw [ite_eq_right hi, Finset.sum_eq_single 0]
        · simp
        · intro s _ hs0
          refine ite_eq_right fun heq : f^[s] i = i => ?_
          have hd_eq := hd_iter s i (heq.symm ▸ hi)
          rw [heq] at hd_eq
          omega
        · intro h0
          exact absurd (Finset.mem_range.mpr (Fin.pos i)) h0
    · intro i j hij hEij
      dsimp only [E] at hEij
      rw [Matrix.of_apply] at hEij
      have hdi := hd_le_n i
      by_cases hj : j ∈ W
      · rw [ite_eq_left hj] at hEij
        have hfn : f^[n] i = j := by
          by_contra hne
          exact hEij (ite_eq_right hne)
        have hi : i ∉ W := fun hiW =>
          hij ((Function.iterate_fixed (hf.fixed_on_roots _ hiW) n).symm.trans hfn)
        have hstep := rootStepDist_step hf hi
        have hdj := rootStepDist_zero_of_mem hf hj
        omega
      · rw [ite_eq_right hj] at hEij
        obtain ⟨s, _, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEij
        have hfs : f^[s] i = j := by
          by_contra hne
          exact hs_ne (ite_eq_right hne)
        have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 => hij (by simpa [hs0] using hfs)
        have hd_eq := hd_iter s i (hfs.symm ▸ hj)
        rw [hfs] at hd_eq
        omega
  -- Phase 3: Multiply `N * E` to reduce `N.det` to the root-matching matrix `P.det`.
  let P : Matrix (Fin W.card) (Fin W.card) ℤ :=
    Matrix.of fun t s => if f^[n] (uEmb t) = wEmb s then 1 else 0
  let C₂₁ : Matrix (Fin W.card) (Fin Wᶜ.card) ℤ :=
    Matrix.of fun t b => E (uEmb t) (rEmb b)
  have hNE_sub : (N * E).submatrix eW eW = Matrix.fromBlocks 1 0 C₂₁ P := by
    ext x y
    cases x with
    | inl a =>
      have ha_not : rEmb a ∉ W := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl a)
      have hrow_mul : ∀ j : Fin n, (N * E) (rEmb a) j = E (rEmb a) j - E (f (rEmb a)) j := by
        intro j
        simp [Matrix.mul_apply, N, dite_eq_right ha_not, sub_mul, Finset.sum_sub_distrib]
      cases y with
      | inl b =>
        have hb_not : rEmb b ∉ W := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl b)
        change (N * E) (rEmb a) (rEmb b) = (1 : Matrix (Fin Wᶜ.card) (Fin Wᶜ.card) ℤ) a b
        rw [hrow_mul, hE_diff_Wc _ _ hb_not, Matrix.one_apply]
        simp only [rEmb.eq_iff_eq]
      | inr s =>
        have hs_mem : wEmb s ∈ W := Finset.orderEmbOfFin_mem W rfl s
        change (N * E) (rEmb a) (wEmb s) = 0
        rw [hrow_mul]
        dsimp only [E]
        rw [Matrix.of_apply, Matrix.of_apply, ite_eq_left hs_mem, ite_eq_left hs_mem,
          hf.iterate_step, sub_self]
    | inr t =>
      have ht_mem : wEmb t ∈ W := Finset.orderEmbOfFin_mem W rfl t
      have ht_symm : (W.orderIsoOfFin rfl).symm ⟨wEmb t, ht_mem⟩ = t :=
        (W.orderIsoOfFin rfl).symm_apply_apply t
      have hrow_mul : ∀ j : Fin n, (N * E) (wEmb t) j = E (uEmb t) j := by
        intro j
        simp [Matrix.mul_apply, N, dite_eq_left ht_mem, ht_symm]
      cases y with
      | inl b =>
        change (N * E) (wEmb t) (rEmb b) = C₂₁ t b
        rw [hrow_mul]
        rfl
      | inr s =>
        have hs_mem : wEmb s ∈ W := Finset.orderEmbOfFin_mem W rfl s
        change (N * E) (wEmb t) (wEmb s) = P t s
        rw [hrow_mul]
        dsimp only [E, P]
        rw [Matrix.of_apply, Matrix.of_apply, ite_eq_left hs_mem]
  have hN_det : N.det = P.det := by
    calc N.det = N.det * E.det := by rw [hE_det, mul_one]
      _ = (N * E).det := (Matrix.det_mul N E).symm
      _ = ((N * E).submatrix eW eW).det := (Matrix.det_submatrix_equiv_self eW (N * E)).symm
      _ = P.det := by rw [hNE_sub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  -- Phase 4: Evaluate `P.det` as the permutation sign when `U.image (f^[n]) = W`, else `0`.
  let φ (t : Fin W.card) : Fin W.card :=
    (W.orderIsoOfFin rfl).symm ⟨f^[n] (uEmb t), hf.iterate_mem (uEmb t)⟩
  have hwEmb_φ : ∀ t : Fin W.card, wEmb (φ t) = f^[n] (uEmb t) := fun t =>
    orderEmbOfFin_symm_val W rfl (hf.iterate_mem (uEmb t))
  have hP_eq : P = Matrix.of fun t s => if φ t = s then 1 else 0 := by
    ext t s
    simp only [P, Matrix.of_apply, ← hwEmb_φ t, wEmb.eq_iff_eq]
  rw [hdet_border, hN_det]
  split_ifs with himg
  · have hφ_inj : Function.Injective φ := by
      have himg_eq : Finset.univ.image (wEmb ∘ φ) = W := by
        calc Finset.univ.image (wEmb ∘ φ)
            = (Finset.univ.image uEmb).image (f^[n]) := by
              rw [Finset.image_image]
              exact Finset.image_congr fun t _ => hwEmb_φ t
          _ = U.image (f^[n]) := by rw [huEmb_def, Finset.image_orderEmbOfFin_univ U hWU.symm]
          _ = W := himg
      have hcard_eq : (Finset.univ.image (wEmb ∘ φ)).card =
          (Finset.univ : Finset (Fin W.card)).card := by
        rw [himg_eq, Finset.card_univ, Fintype.card_fin]
      have hinj_comp := Finset.injOn_of_card_image_eq hcard_eq
      intro t₁ t₂ ht
      apply hinj_comp (Finset.mem_univ t₁) (Finset.mem_univ t₂)
      simp only [Function.comp_apply, ht]
    let π : Equiv.Perm (Fin W.card) :=
      Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
    have hP_perm : P = (1 : Matrix (Fin W.card) (Fin W.card) ℤ).submatrix π id := by
      rw [hP_eq]
      ext t s
      simp [Matrix.one_apply, π]
    have hP_det : P.det = (-1 : ℤ) ^ chaikenInversions U f := by
      rw [hP_perm, Matrix.det_permute, Matrix.det_one, mul_one, perm_sign_eq_pow_inversions,
        chaikenInversions, card_filter_prod_orderEmbOfFin U hWU.symm
          (fun x y => x < y ∧ f^[n] y < f^[n] x)]
      refine congrArg ((-1 : ℤ) ^ ·) ?_
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      simp only [π, Equiv.ofBijective_apply, ← huEmb_def, uEmb.lt_iff_lt, ← wEmb.lt_iff_lt,
        hwEmb_φ]
    rw [sign_complSumEquiv_trans_symm W U hWU hcompl, hP_det, ← pow_add]
    rfl
  · have hnot_inj : ¬ Function.Injective φ := by
      intro hinj
      apply himg
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
        exact hf.iterate_mem u
      · have heq_img : U.image (f^[n]) = Finset.univ.image (wEmb ∘ φ) := by
          rw [← Finset.image_orderEmbOfFin_univ U hWU.symm, Finset.image_image, ← huEmb_def]
          exact Finset.image_congr fun t _ => (hwEmb_φ t).symm
        rw [heq_img, Finset.card_image_of_injective _ (wEmb.injective.comp hinj),
          Finset.card_univ, Fintype.card_fin]
    simp only [Function.Injective, not_forall] at hnot_inj
    obtain ⟨t₁, t₂, hφ_eq, hne⟩ := hnot_inj
    have hP_zero : P.det = 0 := by
      refine Matrix.det_zero_of_row_eq hne ?_
      funext s
      simp only [hP_eq, Matrix.of_apply, hφ_eq]
    rw [hP_zero, mul_zero]

/-! #### Chaiken's all-minors theorem and directed specializations -/

section AllMinorsTheorems

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **Chaiken's All-Minors Weighted Directed Matrix-Tree Theorem (1982):** over *every*
commutative ring `R` (including `ℤ`, `ZMod 2`, `ZMod 4`, and `MvPolynomial`), for any
`W, U : Finset (Fin n)` with `W.card = U.card`, `det (w.laplacian|_{Wᶜ × Uᶜ})` equals the
Chaiken-signed weight sum over all `(W, U)`-forests. -/
theorem chaiken_all_minors_matrix_tree
    (w : Matrix (Fin n) (Fin n) R) (W U : Finset (Fin n)) (hWU : W.card = U.card) :
    (finsetComplMinor w.laplacian W U hWU).det =
      ∑ f ∈ Finset.univ.filter (IsChaikenForest W U),
        (chaikenSign W U f : R) * forestArcWeight w W f := by
  rw [det_finsetComplMinor_eq_sum_validParent w W U hWU]
  have hterm : ∀ f ∈ Finset.univ.filter (IsValidParent W),
      ((basisDiffMinorInt W U hWU f).det : R) * forestArcWeight w W f =
        if IsChaikenForest W U f then (chaikenSign W U f : R) * forestArcWeight w W f else 0 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    by_cases hroot : ∀ i : Fin n, f^[n] i ∈ W
    · have hrf : IsRootedInForest W f :=
        ⟨hf.right.fixed_on_roots, hf.right.ne_self_of_notMem, hroot⟩
      rw [det_basisDiffMinorInt_of_rooted W U hWU hrf]
      by_cases himg : U.image (f^[n]) = W
      · have hcf : IsChaikenForest W U f := ⟨hrf, himg⟩
        rw [ite_eq_left himg, ite_eq_left hcf]
      · have hncf : ¬ IsChaikenForest W U f := fun h => himg h.image_iterate_eq
        rw [ite_eq_right himg, ite_eq_right hncf, Int.cast_zero, zero_mul]
    · have hncf : ¬ IsChaikenForest W U f := fun h => hroot h.isRootedInForest.iterate_mem
      rw [det_basisDiffMinorInt_of_not_rooted W U hWU hf.right hroot, ite_eq_right hncf,
        Int.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hf => ⟨hf.isRootedInForest.fixed_on_roots, hf.isRootedInForest.ne_self_of_notMem⟩

/-- **Chaiken's Principal-Minor `W`-Rooted Spanning In-Forest Theorem:** when `W = U`, every
`W`-rooted in-forest is a `(W, W)`-forest with `chaikenSign W W f = 1`, so
`det (w.laplacian|_{Wᶜ × Wᶜ})` is the unsigned weight sum over all spanning `W`-rooted
in-forests. -/
theorem chaiken_principal_minor_inForest
    (w : Matrix (Fin n) (Fin n) R) (W : Finset (Fin n)) :
    (finsetComplMinor w.laplacian W W rfl).det =
      ∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight w W f := by
  rw [chaiken_all_minors_matrix_tree w W W rfl]
  have hfilt : Finset.univ.filter (IsChaikenForest W W) =
      Finset.univ.filter (IsRootedInForest W) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h.isRootedInForest, fun hf => ⟨hf, ?_⟩⟩
    calc W.image (f^[n]) = W.image id :=
          Finset.image_congr fun r hr => Function.iterate_fixed (hf.fixed_on_roots _ hr) n
      _ = W := Finset.image_id
  rw [hfilt]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.mem_filter] at hf
  have hinv : chaikenInversions W f = 0 := by
    rw [chaikenInversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    rw [Finset.mem_product] at hp
    rw [Function.iterate_fixed (hf.right.fixed_on_roots _ hp.left) n,
      Function.iterate_fixed (hf.right.fixed_on_roots _ hp.right) n]
    exact fun h => Nat.lt_asymm h.left h.right
  have hsign : chaikenSign W W f = 1 := by
    dsimp only [chaikenSign]
    rw [hinv, add_zero, ← two_mul, pow_mul]
    norm_num
  rw [hsign, Int.cast_one, one_mul]

/-- **Cofactor column-independence (Tutte single-root cofactor law):** for any `r u : Fin n`,
`(-1) ^ (r + u) * det (w.laplacian|_{\{r\}ᶜ × \{u\}ᶜ})` equals the `{r}`-rooted in-arborescence
sum. -/
theorem chaiken_single_cofactor
    (w : Matrix (Fin n) (Fin n) R) (r u : Fin n) :
    ((-1 : R) ^ (r.val + u.val)) *
        (finsetComplMinor w.laplacian {r} {u}
          (by simp only [Finset.card_singleton])).det =
      ∑ f ∈ Finset.univ.filter (IsRootedInForest {r}), forestArcWeight w {r} f := by
  rw [chaiken_all_minors_matrix_tree w {r} {u} (by simp only [Finset.card_singleton]),
    Finset.mul_sum]
  have hfilt : Finset.univ.filter (IsChaikenForest {r} {u}) =
      Finset.univ.filter (IsRootedInForest {r}) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h.isRootedInForest, fun hf => ⟨hf, ?_⟩⟩
    rw [Finset.image_singleton, Finset.mem_singleton.mp (hf.iterate_mem u)]
  rw [hfilt]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hinv : chaikenInversions {u} f = 0 := by
    rw [chaikenInversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_singleton] at hp
    rw [hp.left, hp.right]
    exact fun h => lt_irrefl u h.left
  have hsign : ((-1 : R) ^ (r.val + u.val)) * (chaikenSign {r} {u} f : R) = 1 := by
    dsimp only [chaikenSign]
    rw [Finset.sum_singleton, Finset.sum_singleton, hinv, add_zero, Int.cast_pow, Int.cast_neg,
      Int.cast_one, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [← mul_assoc, hsign, one_mul]

/-- **Two-root electrical transfer-minor identity:** for `r₁ < r₂` and `u₁ < u₂` in `Fin n`,
`(-1) ^ (r₁ + r₂ + u₁ + u₂) * det (w.laplacian|_{\{r₁, r₂\}ᶜ × \{u₁, u₂\}ᶜ})` equals the weight
sum of `{r₁, r₂}`-rooted in-forests routing `(u₁ ↦ r₁, u₂ ↦ r₂)` minus those routing
`(u₁ ↦ r₂, u₂ ↦ r₁)`. -/
theorem chaiken_two_root_transfer_minor
    (w : Matrix (Fin n) (Fin n) R) {r₁ r₂ u₁ u₂ : Fin n} (hr : r₁ < r₂) (hu : u₁ < u₂) :
    ((-1 : R) ^ (r₁.val + r₂.val + u₁.val + u₂.val)) *
        (finsetComplMinor w.laplacian {r₁, r₂} {u₁, u₂}
          (by rw [Finset.card_pair hr.ne, Finset.card_pair hu.ne])).det =
      (∑ f ∈ Finset.univ.filter (fun f =>
          IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₁ ∧ f^[n] u₂ = r₂),
        forestArcWeight w {r₁, r₂} f) -
      (∑ f ∈ Finset.univ.filter (fun f =>
          IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₂ ∧ f^[n] u₂ = r₁),
        forestArcWeight w {r₁, r₂} f) := by
  rw [chaiken_all_minors_matrix_tree w {r₁, r₂} {u₁, u₂}
    (by rw [Finset.card_pair hr.ne, Finset.card_pair hu.ne]), Finset.mul_sum]
  set Fpos := Finset.univ.filter fun f : Fin n → Fin n =>
    IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₁ ∧ f^[n] u₂ = r₂
  set Fneg := Finset.univ.filter fun f : Fin n → Fin n =>
    IsRootedInForest {r₁, r₂} f ∧ f^[n] u₁ = r₂ ∧ f^[n] u₂ = r₁
  -- Partition `(W, U)`-forests into order-preserving (`Fpos`) and reversing (`Fneg`) matchings.
  have hdisj : Disjoint Fpos Fneg := by
    rw [Finset.disjoint_filter]
    intro f _ h1 h2
    exact hr.ne (h1.right.left.symm.trans h2.right.left)
  have hunion : Finset.univ.filter (IsChaikenForest {r₁, r₂} {u₁, u₂}) = Fpos ∪ Fneg := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fpos, Fneg]
    constructor
    · rintro ⟨hrf, himg⟩
      have hr₁_mem : r₁ ∈ ({u₁, u₂} : Finset (Fin n)).image (f^[n]) := by
        rw [himg]
        exact Finset.mem_insert_self r₁ {r₂}
      have hr₂_mem : r₂ ∈ ({u₁, u₂} : Finset (Fin n)).image (f^[n]) := by
        rw [himg]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
      rw [Finset.image_insert, Finset.image_singleton] at hr₁_mem hr₂_mem
      rcases Finset.mem_insert.mp hr₁_mem with h11 | h12 <;>
        rcases Finset.mem_insert.mp hr₂_mem with h21 | h22
      · exact absurd (h11.trans h21.symm) hr.ne
      · exact Or.inl ⟨hrf, h11.symm, (Finset.mem_singleton.mp h22).symm⟩
      · exact Or.inr ⟨hrf, h21.symm, (Finset.mem_singleton.mp h12).symm⟩
      · exact absurd ((Finset.mem_singleton.mp h12).trans (Finset.mem_singleton.mp h22).symm) hr.ne
    · rintro (⟨hrf, h1, h2⟩ | ⟨hrf, h1, h2⟩)
      · refine ⟨hrf, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, h1, h2]
      · refine ⟨hrf, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, h1, h2, Finset.pair_comm]
  rw [hunion, Finset.sum_union hdisj]
  -- Evaluate the Chaiken sign on `Fpos` (`+1`) and `Fneg` (`-1`).
  set S := r₁.val + r₂.val + u₁.val + u₂.val
  have hsum_pair : (∑ w ∈ ({r₁, r₂} : Finset (Fin n)), w.val) +
      (∑ u ∈ ({u₁, u₂} : Finset (Fin n)), u.val) = S := by
    rw [Finset.sum_pair hr.ne, Finset.sum_pair hu.ne]
    dsimp only [S]
    omega
  have hpos_eq : ∀ f ∈ Fpos,
      ((-1 : R) ^ S) * ((chaikenSign {r₁, r₂} {u₁, u₂} f : R) * forestArcWeight w {r₁, r₂} f) =
        forestArcWeight w {r₁, r₂} f := by
    intro f hf
    simp only [Fpos, Finset.mem_filter] at hf
    have hinv : chaikenInversions {u₁, u₂} f = 0 := by
      rw [chaikenInversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab.left with rfl | rfl <;> rcases hab.right with rfl | rfl
      · exact fun h => lt_irrefl _ h.left
      · rw [hf.right.right.left, hf.right.right.right]
        exact fun h => Nat.lt_asymm hr h.right
      · exact fun h => Nat.lt_asymm hu h.left
      · exact fun h => lt_irrefl _ h.left
    have hsign : ((-1 : R) ^ S) * (chaikenSign {r₁, r₂} {u₁, u₂} f : R) = 1 := by
      dsimp only [chaikenSign]
      rw [hsum_pair, hinv, add_zero, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add,
        ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsign, one_mul]
  have hneg_eq : ∀ f ∈ Fneg,
      ((-1 : R) ^ S) * ((chaikenSign {r₁, r₂} {u₁, u₂} f : R) * forestArcWeight w {r₁, r₂} f) =
        -forestArcWeight w {r₁, r₂} f := by
    intro f hf
    simp only [Fneg, Finset.mem_filter] at hf
    have hinv : chaikenInversions {u₁, u₂} f = 1 := by
      have hset : ((({u₁, u₂} : Finset (Fin n)) ×ˢ ({u₁, u₂} : Finset (Fin n))).filter
          fun p : Fin n × Fin n => p.fst < p.snd ∧ f^[n] p.snd < f^[n] p.fst) = {(u₁, u₂)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hlt, _⟩
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd hlt (lt_irrefl _)
          · exact ⟨rfl, rfl⟩
          · exact absurd hlt (not_lt.mpr (le_of_lt hu))
          · exact absurd hlt (lt_irrefl _)
        · rintro ⟨rfl, rfl⟩
          rw [hf.right.right.left, hf.right.right.right]
          exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hu, hr⟩
      rw [chaikenInversions, hset, Finset.card_singleton]
    have hsign : ((-1 : R) ^ S) * (chaikenSign {r₁, r₂} {u₁, u₂} f : R) = -1 := by
      dsimp only [chaikenSign]
      rw [hsum_pair, hinv, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add (-1 : R) S 1,
        pow_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← mul_assoc, hsign, neg_one_mul]
  rw [Finset.sum_congr rfl hpos_eq, Finset.sum_congr rfl hneg_eq,
    Finset.sum_neg_distrib, sub_eq_add_neg]

end AllMinorsTheorems

end Cslib.Combinatorics.ChaikenAndPrufer
