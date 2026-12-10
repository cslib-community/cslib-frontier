/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.TypeStar

/-!
# Chaiken's All-Minors Matrix-Tree Theorem, Scoins's Formulas, and Prüfer's Bijection

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
all-`CommRing` formalization of multi-root determinantal forest identities and constructive
labelled-tree bijections building on `Matrix.laplacian`
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian`) and Mathlib's
`completeBipartiteGraph`:

1. **Chaiken's (1982) all-minors weighted directed matrix-tree theorem**
   (`chaiken_all_minors_matrix_tree`) over *every* commutative ring `R` (including `ℤ`, `ZMod 2`,
   `ZMod 4`, and `MvPolynomial`, with zero division by `2`), for arbitrary equal-size deleted row
   and column sets `W, U : Finset (Fin n)` (`W.card = U.card`, `0 ≤ W.card ≤ n`), together with
   its unsigned multi-root principal-minor specialization (`chaiken_principal_minor_inForest`),
   single-row cofactor column-independence (`chaiken_single_cofactor`), two-root electrical
   transfer-minor identity (`chaiken_two_root_transfer_minor`), and undirected Kirchhoff–Chaiken
   weighted `W`-rooted spanning-forest minor (`kirchhoff_chaiken_undirected_rootedForest`).
   For single-root `W = U = {r}` on general vertex types, see
   `CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree`
   (`Digraph.det_laplacian_submatrix_eq_finsum_isInArborescence`) and
   `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree`
   (`SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`).
2. **Cayley's `W`-rooted spanning-forest formula, Scoins's (1962) `m ^ (n - 1) * n ^ (m - 1)`
   spanning-tree formula for `completeBipartiteGraph (Fin m) (Fin n)`, and its multi-root
   `W`-rooted forest generalization** (`card_rootedInForests_complete`,
   `scoins_card_rootedForests_completeBipartite`, `scoins_card_spanningTrees_completeBipartite`).
3. **Prüfer's (1918) constructive bijection and Cayley's multinomial / vertex-weight laws**
   (`pruferDecodeEdges`, `pruferDecode`, `pruferEncodeList`, `pruferEncode`, `pruferEquiv`,
   `isTree_pruferDecode`, `degree_pruferDecode`, `pruferEncode_pruferDecode`,
   `pruferDecode_pruferEncode`, `degree_eq_count_pruferEquiv_add_one`,
   `cayley_card_trees_with_degreeSeq`, `exists_tree_with_degreeSeq_iff`,
   `cayley_sum_prod_vertexWeight_trees`; compare single-root determinantal
   `SimpleGraph.natCard_isTree_eq_card_pow`).

## Main definitions

* `finsetComplMinor`: square submatrix obtained by deleting equal-size row and column sets `W`, `U`.
* `IsRootedInForest`: spanning `W`-rooted directed in-forest parent functions on `Fin n`.
* `IsChaikenForest`, `chaikenInversions`, `chaikenSign`, `forestArcWeight`: Chaiken
  `(W, U)`-forests, root-matching inversions, signs, and arc-weight monomials.
* `IsSpanningRootedForest`: undirected spanning `W`-rooted forests of a simple graph.
* `pruferDecodeEdges`, `pruferDecode`, `pruferEncodeList`, `pruferEncode`, `pruferEquiv`:
  computable Prüfer decoder/encoder and equivalence between labelled trees on `Fin (n + 2)` and
  `Fin n → Fin (n + 2)`.

## Main results

* `chaiken_all_minors_matrix_tree`: **Chaiken's all-minors weighted directed matrix-tree theorem**
  over every commutative ring.
* `chaiken_principal_minor_inForest`, `chaiken_single_cofactor`, `chaiken_two_root_transfer_minor`:
  principal multi-root minor, single-root cofactor column-independence, and two-root transfer-minor
  specializations.
* `kirchhoff_chaiken_undirected_rootedForest`: weighted undirected `W`-rooted spanning-forest minor.
* `card_rootedInForests_complete`: Cayley's `W`-rooted spanning-forest count on `Fin n`.
* `scoins_card_spanningTrees_completeBipartite`, `scoins_card_rootedForests_completeBipartite`:
  Scoins's (1962) `m ^ (n - 1) * n ^ (m - 1)` spanning-tree formula for
  `completeBipartiteGraph (Fin m) (Fin n)` and its multi-root `W`-rooted forest generalization.
* `isTree_pruferDecode`, `degree_pruferDecode`, `pruferEncode_pruferDecode`,
  `pruferDecode_pruferEncode`, `degree_eq_count_pruferEquiv_add_one`: Prüfer two-sided roundtrip
  and exact degree-frequency law.
* `cayley_card_trees_with_degreeSeq`, `exists_tree_with_degreeSeq_iff`,
  `cayley_sum_prod_vertexWeight_trees`: Cayley's multinomial degree-sequence formula, realizability
  `iff`, and all-ring multivariate vertex-weight generating polynomial `(∑ v, x v) ^ n`.

## References

* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* S. Chaiken and D. J. Kleitman, *Matrix tree theorems*, J. Combin. Theory Ser. A 24 (1978).
* H. I. Scoins, *The number of trees with nodes of alternate parity*, Proc. Cambridge Philos. Soc.
  58 (1962).
* H. Prüfer, *Neuer Beweis eines Satzes über Permutationen*, Arch. Math. Phys. (3) 27 (1918).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

universe u

/-! ### 1. Chaiken's (1982) all-minors weighted directed matrix-tree theorem over all `CommRing` -/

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
@[expose] def IsRootedInForest {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  (∀ r ∈ W, f r = r) ∧ (∀ i : Fin n, i ∉ W → f i ≠ i) ∧ ∀ i : Fin n, f^[n] i ∈ W

/-- Computable decidability instance for `IsRootedInForest`. -/
instance instDecidableIsRootedInForest {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsRootedInForest W f) :=
  inferInstanceAs (Decidable
    ((∀ r ∈ W, f r = r) ∧ (∀ i : Fin n, i ∉ W → f i ≠ i) ∧ ∀ i : Fin n, f^[n] i ∈ W))

/-- `f : Fin n → Fin n` is a Chaiken `(W, U)`-forest: a spanning `W`-rooted in-forest for which
`f^[n]` maps `U` surjectively onto `W` (`U.image (f^[n]) = W`). When `W.card = U.card`, this
surjection is bijective, so every `W`-rooted tree component contains a unique vertex of `U`. -/
@[expose] def IsChaikenForest {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  IsRootedInForest W f ∧ U.image (f^[n]) = W

/-- Computable decidability instance for `IsChaikenForest`. -/
instance instDecidableIsChaikenForest {n : ℕ} (W U : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsChaikenForest W U f) :=
  inferInstanceAs (Decidable (IsRootedInForest W f ∧ U.image (f^[n]) = W))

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

/-! #### Private helpers for Chaiken's all-minors determinant theorem -/

private def IsValidParent {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  (∀ r ∈ W, f r = r) ∧ ∀ i : Fin n, i ∉ W → f i ≠ i

private instance instDecidableIsValidParent {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Decidable (IsValidParent W f) :=
  inferInstanceAs (Decidable ((∀ r ∈ W, f r = r) ∧ ∀ i : Fin n, i ∉ W → f i ≠ i))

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
  let Choices := ∀ a : Fin Wᶜ.card, {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}
  let rowTerm (a : Fin Wᶜ.card) (v : {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}) :
      Fin Wᶜ.card → R :=
    w (rEmb a) v.val • fun b : Fin Wᶜ.card =>
      (if rEmb a = cEmb b then (1 : R) else 0) - (if v.val = cEmb b then 1 else 0)
  have hmat : finsetComplMinor w.laplacian W U hWU =
      Matrix.of fun a : Fin Wᶜ.card =>
        ∑ v : {v : Fin n // v ∈ Finset.univ.erase (rEmb a)}, rowTerm a v := by
    ext a b
    simp only [finsetComplMinor, Matrix.submatrix_apply, Matrix.laplacian_apply, Matrix.of_apply,
      ← hrEmb_def, ← hcEmb_def, Finset.sum_apply, rowTerm, Pi.smul_apply, smul_eq_mul, mul_sub,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (Finset.univ.erase (rEmb a))
        (fun x => if rEmb a = cEmb b then w (rEmb a) x else 0),
      Finset.sum_attach (Finset.univ.erase (rEmb a))
        (fun x => if x = cEmb b then w (rEmb a) x else 0)]
    by_cases hab : rEmb a = cEmb b
    · have hnot : cEmb b ∉ Finset.univ.erase (rEmb a) := by
        simp only [← hab, Finset.notMem_erase, not_false_eq_true]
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
          (fun h => absurd hmem h)]
        simp only [↓reduceIte]
      simp only [hab, ↓reduceIte, Finset.sum_const_zero, hsingle]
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
      have hrEmb : rEmb a = i := by
        change ((Wᶜ.orderIsoOfFin rfl) a).val = i
        rw [(Wᶜ.orderIsoOfFin rfl).apply_symm_apply]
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
        ⟨hf.right.right (rEmb a) (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl a)),
          Finset.mem_univ _⟩⟩
    refine ⟨g, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    funext i
    by_cases hiW : i ∈ W
    · have hi : i ∉ Wᶜ := fun hc => Finset.mem_compl.mp hc hiW
      dsimp only [toParent]
      rw [dite_eq_right hi]
      exact (hf.right.left i hiW).symm
    · have hi : i ∈ Wᶜ := Finset.mem_compl.mpr hiW
      dsimp only [toParent, g]
      rw [dite_eq_left hi]
      have hrEmb : rEmb ((Wᶜ.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
        change ((Wᶜ.orderIsoOfFin rfl) ((Wᶜ.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val = i
        rw [(Wᶜ.orderIsoOfFin rfl).apply_symm_apply]
      rw [hrEmb]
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
      simp only [Matrix.of_apply, Matrix.map_apply, basisDiffMinorInt, ← hrEmb_def, ← hcEmb_def,
        htoParent_rEmb, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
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
        have heq_it : f^[d - (b.val - a.val)] i = f^[d] i := by
          calc f^[d - (b.val - a.val)] i
              = f^[d - b.val] (f^[a.val] i) := by
                rw [← Function.iterate_add_apply,
                  show d - b.val + a.val = d - (b.val - a.val) by omega]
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
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hout : ∀ t : ℕ, f^[t] i₀ ∉ W := iterate_notMem_of_iterate_notMem hval.left hi₀
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]
    omega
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
  let rEmb := Wᶜ.orderEmbOfFin rfl
  let a₀ : Fin Wᶜ.card := (Wᶜ.orderIsoOfFin rfl).symm ⟨c, hC_sub c hc_mem_C⟩
  have hrEmb_a₀ : rEmb a₀ = c := by
    change ((Wᶜ.orderIsoOfFin rfl) a₀).val = c
    rw [(Wᶜ.orderIsoOfFin rfl).apply_symm_apply]
  let coeff (idx : Fin Wᶜ.card) : ℤ := if rEmb idx ∈ Cval then 1 else 0
  have hrow_sum : (∑ idx : Fin Wᶜ.card, coeff idx • basisDiffMinorInt W U hWU f idx) = 0 := by
    funext col
    have hcompl : Uᶜ.card = Wᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hWU]
    let cEmb := Uᶜ.orderEmbOfFin hcompl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeff,
      basisDiffMinorInt, Matrix.of_apply]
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
    simp only [mul_sub]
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
      change ((S.orderIsoOfFin hk) ((S.orderIsoOfFin hk).symm ⟨x, hx⟩)).val = x
      rw [(S.orderIsoOfFin hk).apply_symm_apply]
    · rw [dite_eq_right hx, Sum.elim_inl]
      change ((Sᶜ.orderIsoOfFin hm) ((Sᶜ.orderIsoOfFin hm).symm
        ⟨x, Finset.mem_compl.mpr hx⟩)).val = x
      rw [(Sᶜ.orderIsoOfFin hm).apply_symm_apply]

private theorem perm_sign_eq_pow_inversions {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
          p.fst < p.snd ∧ σ p.snd < σ p.fst).card := by
  have hsign : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    change Equiv.Perm.signAux3 σ Finset.mem_univ = Equiv.Perm.signAux σ
    exact Quotient.inductionOn
      (motive := fun s : Multiset (Fin k) => ∀ hs : ∀ x : Fin k, x ∈ s,
        Equiv.Perm.signAux3 σ hs = Equiv.Perm.signAux σ)
      (Finset.univ : Finset (Fin k)).val
      (fun l hs => (Equiv.Perm.signAux_eq_signAux2 l σ (Equiv.refl (Fin k))
        fun x _ => hs x).symm) Finset.mem_univ
  rw [hsign]
  dsimp only [Equiv.Perm.signAux]
  rw [Units.coe_prod]
  have hval : ∀ x ∈ Equiv.Perm.finPairsLT k,
      ((if σ x.fst ≤ σ x.snd then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) =
        if σ x.fst ≤ σ x.snd then (-1 : ℤ) else 1 := by
    intro x _
    split_ifs <;> rfl
  rw [Finset.prod_congr rfl hval, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  congr 1
  refine Finset.card_nbij (fun x : Σ _ : Fin k, Fin k => (x.snd, x.fst)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_self, true_and]
    exact ⟨hx.left, lt_of_le_of_ne hx.right fun heq => hx.left.ne' (σ.injective heq)⟩
  · intro x₁ _ x₂ _ heq
    rw [Prod.mk.injEq] at heq
    cases x₁
    cases x₂
    dsimp only at heq
    rw [heq.left, heq.right]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_self, true_and] at hp
    refine ⟨⟨p.snd, p.fst⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
    exact ⟨hp.left, le_of_lt hp.right⟩

private theorem orderEmbOfFin_symm_val {α : Type*} [LinearOrder α] (S : Finset α) {k : ℕ}
    (hk : S.card = k) {x : α} (hx : x ∈ S) :
    S.orderEmbOfFin hk ((S.orderIsoOfFin hk).symm ⟨x, hx⟩) = x := by
  change ((S.orderIsoOfFin hk) ((S.orderIsoOfFin hk).symm ⟨x, hx⟩)).val = x
  rw [(S.orderIsoOfFin hk).apply_symm_apply]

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
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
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
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
      (S.orderEmbOfFin hk).lt_iff_lt]
  omega

private theorem sign_complSumEquiv_trans_symm {n : ℕ} (W U : Finset (Fin n))
    (hWU : W.card = U.card) :
    have hcompl : Uᶜ.card = Wᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hWU]
    (Equiv.Perm.sign ((complSumEquiv U hcompl hWU.symm).trans
        (complSumEquiv W rfl rfl).symm) : ℤ) =
      (-1 : ℤ) ^ ((∑ w ∈ W, w.val) + (∑ u ∈ U, u.val)) := by
  intro hcompl
  have hmk : Wᶜ.card + W.card = n := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  let e₀ : Fin Wᶜ.card ⊕ Fin W.card ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  let σS (S : Finset (Fin n)) (hm : Sᶜ.card = Wᶜ.card) (hk : S.card = W.card) :
      Equiv.Perm (Fin n) :=
    e₀.symm.trans (complSumEquiv S hm hk)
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
          simp only [e₀, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.lt_def,
            Fin.val_cast, Fin.val_castAdd, Sum.inl.injEq, reduceCtorEq, false_and, exists_false,
            exists_and_left, exists_eq_left', or_false]
        | inr t₂ =>
          have hlt_val : (e₀ (Sum.inl a₁)).val < (e₀ (Sum.inr t₂)).val := by
            simp only [e₀, Equiv.trans_apply, finSumFinEquiv_apply_left,
              finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
              Fin.val_natAdd]
            exact Nat.lt_of_lt_of_le a₁.isLt (Nat.le_add_right Wᶜ.card t₂.val)
          exact ⟨fun _ => Or.inr (Or.inr ⟨a₁, t₂, rfl, rfl⟩), fun _ => Fin.lt_def.mpr hlt_val⟩
      | inr t₁ =>
        cases y with
        | inl a₂ =>
          have hnlt : ¬ e₀ (Sum.inr t₁) < e₀ (Sum.inl a₂) := by
            rw [Fin.lt_def]
            simp only [e₀, Equiv.trans_apply, finSumFinEquiv_apply_right,
              finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              Fin.val_castAdd, not_lt]
            exact le_trans (le_of_lt a₂.isLt) (Nat.le_add_right Wᶜ.card t₁.val)
          refine ⟨fun h => absurd h hnlt, fun h => False.elim ?_⟩
          rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> nomatch h
        | inr t₂ =>
          simp only [e₀, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.lt_def,
            Fin.val_cast, Fin.val_natAdd, reduceCtorEq, false_and, exists_false, Sum.inr.injEq,
            false_or, or_false]
          exact ⟨fun h => ⟨t₁, t₂, rfl, rfl, by omega⟩,
            fun ⟨_, _, ht₁, ht₂, h⟩ => by subst ht₁ ht₂; omega⟩
    refine Finset.card_nbij
      (fun p : Fin n × Fin n => (σS S hm hk p.fst, σS S hm hk p.snd)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_self, true_and] at hp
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
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_self, true_and]
        refine ⟨(he₀_mono _ _).mpr (Or.inr (Or.inr ⟨a, t, rfl, rfl⟩)), ?_⟩
        rw [happly_inl, happly_inr, ha, ht]
        exact hq.right
      · rw [Prod.mk.injEq, happly_inl, happly_inr, ha, ht]
        exact ⟨rfl, rfl⟩
  have hrel : (complSumEquiv U hcompl hWU.symm).trans (complSumEquiv W rfl rfl).symm =
      (e₀.trans ((σS W rfl rfl)⁻¹ * σS U hcompl hWU.symm)).trans e₀.symm := by
    ext x
    simp only [σS, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
      Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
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

private def rootStepDist {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin n) : ℕ :=
  ((Finset.range n).filter fun s => f^[s] i ∉ W).card

private theorem rootStepDist_zero_of_mem {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) {r : Fin n} (hr : r ∈ W) :
    rootStepDist W f r = 0 := by
  dsimp only [rootStepDist]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  rw [Function.iterate_fixed (hf.left _ hr) s]
  exact not_not.mpr hr

private theorem rootStepDist_step {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) {i : Fin n} (hi : i ∉ W) :
    rootStepDist W f (f i) + 1 = rootStepDist W f i := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Fin.pos i)
  have hsplit : ((Finset.range (n' + 1)).filter fun s => f^[s] i ∉ W) =
      insert 0 (((Finset.range n').filter fun s => f^[s] (f i) ∉ W).map
        ⟨Nat.succ, Nat.succ_injective⟩) := by
    ext s
    cases s with
    | zero =>
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ,
        Function.iterate_zero_apply, hi, not_false_eq_true, and_self, Finset.mem_insert, true_or]
    | succ s =>
      simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
        Function.iterate_succ_apply, Finset.mem_insert, Nat.succ_ne_zero, Finset.mem_map,
        Function.Embedding.coeFn_mk, Nat.succ.injEq, exists_eq_right, false_or]
  have hlast_in : f^[n'] (f i) ∈ W := by
    rw [← Function.iterate_succ_apply]
    exact hf.right.right i
  have hsame : ((Finset.range (n' + 1)).filter fun s => f^[s] (f i) ∉ W) =
      (Finset.range n').filter fun s => f^[s] (f i) ∉ W := by
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (not_not.mpr hlast_in)]
  dsimp only [rootStepDist]
  rw [hsplit, hsame, Finset.card_insert_of_notMem (by simp only [Finset.mem_map,
    Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, not_false_eq_true]),
    Finset.card_map]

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
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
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
  let E : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j ∈ W then
      if f^[n] i = j then 1 else 0
    else
      ∑ s ∈ Finset.range n, if f^[s] i = j then 1 else 0
  have hroot_step : ∀ i : Fin n, f^[n] (f i) = f^[n] i := by
    intro i
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hf.left _ (hf.right.right i)]
  have hE_diff_Wc : ∀ (i j : Fin n), j ∉ W →
      E i j - E (f i) j = if i = j then 1 else 0 := by
    intro i j hj
    dsimp only [E]
    rw [Matrix.of_apply, Matrix.of_apply, ite_eq_right hj, ite_eq_right hj]
    have hlast : (if f^[n] i = j then (1 : ℤ) else 0) = 0 :=
      ite_eq_right fun heq : f^[n] i = j => hj (heq ▸ hf.right.right i)
    have hsum1 := Finset.sum_range_succ (fun s => if f^[s] i = j then (1 : ℤ) else 0) n
    have hsum2 := Finset.sum_range_succ' (fun s => if f^[s] i = j then (1 : ℤ) else 0) n
    rw [hlast, add_zero] at hsum1
    have hshift : (∑ s ∈ Finset.range n, if f^[s + 1] i = j then (1 : ℤ) else 0) =
        ∑ s ∈ Finset.range n, if f^[s] (f i) = j then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun s _ => by rw [Function.iterate_succ_apply]
    rw [hshift, Function.iterate_zero_apply] at hsum2
    linarith [hsum1.symm.trans hsum2]
  have hE_W_Wc : ∀ (r j : Fin n), r ∈ W → j ∉ W → E r j = 0 := by
    intro r j hr hj
    dsimp only [E]
    rw [Matrix.of_apply, ite_eq_right hj]
    refine Finset.sum_eq_zero fun s _ => ite_eq_right fun heq : f^[s] r = j => hj ?_
    rw [← heq, Function.iterate_fixed (hf.left _ hr) s]
    exact hr
  have hE_det : E.det = 1 := by
    let EWc : Matrix (Fin Wᶜ.card) (Fin Wᶜ.card) ℤ := E.submatrix rEmb rEmb
    let EWcW : Matrix (Fin Wᶜ.card) (Fin W.card) ℤ := E.submatrix rEmb wEmb
    have hE_sub : E.submatrix eW eW = Matrix.fromBlocks EWc EWcW 0 1 := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl b => rfl
        | inr s => rfl
      | inr t =>
        have ht : wEmb t ∈ W := Finset.orderEmbOfFin_mem W rfl t
        cases y with
        | inl b =>
          have hb : rEmb b ∉ W := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl b)
          change E (wEmb t) (rEmb b) = 0
          exact hE_W_Wc (wEmb t) (rEmb b) ht hb
        | inr s =>
          have hs : wEmb s ∈ W := Finset.orderEmbOfFin_mem W rfl s
          change E (wEmb t) (wEmb s) = (1 : Matrix (Fin W.card) (Fin W.card) ℤ) t s
          dsimp only [E]
          rw [Matrix.of_apply, ite_eq_left hs, Function.iterate_fixed (hf.left _ ht) n,
            Matrix.one_apply]
          simp only [wEmb.eq_iff_eq]
    have hd_iter : ∀ (s : ℕ) (i : Fin n), f^[s] i ∉ W →
        rootStepDist W f (f^[s] i) + s = rootStepDist W f i := by
      intro s
      induction s with
      | zero => simp only [Function.iterate_zero_apply, add_zero, implies_true]
      | succ s ih =>
        intro i hsi
        have hsi0 : f^[s] i ∉ W := fun h =>
          hsi (by rw [Function.iterate_succ_apply', hf.left _ h]; exact h)
        have hstep := rootStepDist_step hf hsi0
        rw [← Function.iterate_succ_apply' f s i, Nat.succ_eq_add_one] at hstep
        have hprev := ih i hsi0
        omega
    let τ := Tuple.sortDesc (fun a : Fin Wᶜ.card => rootStepDist W f (rEmb a))
    have hanti : Antitone ((fun a : Fin Wᶜ.card => rootStepDist W f (rEmb a)) ∘ τ) :=
      Tuple.antitone_sortDesc _
    have hupper : (EWc.submatrix τ τ).IsUpperTriangular := by
      intro x y hxy
      simp only [EWc, Matrix.submatrix_apply, E, Matrix.of_apply]
      have hy_not : rEmb (τ y) ∉ W :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl (τ y))
      rw [ite_eq_right hy_not]
      refine Finset.sum_eq_zero fun s _ =>
        ite_eq_right fun heq : f^[s] (rEmb (τ x)) = rEmb (τ y) => ?_
      rcases s.eq_zero_or_pos with rfl | hs_pos
      · exact hxy.ne' (τ.injective (rEmb.injective heq))
      · have hd_eq := hd_iter s (rEmb (τ x)) (heq.symm ▸ hy_not)
        rw [heq] at hd_eq
        have hle : rootStepDist W f (rEmb (τ x)) ≤ rootStepDist W f (rEmb (τ y)) :=
          hanti (le_of_lt hxy)
        omega
    have hdiag : ∀ x : Fin Wᶜ.card, (EWc.submatrix τ τ) x x = 1 := by
      intro x
      simp only [EWc, Matrix.submatrix_apply, E, Matrix.of_apply]
      have hx_not : rEmb (τ x) ∉ W :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Wᶜ rfl (τ x))
      rw [ite_eq_right hx_not]
      have hn_pos : 1 ≤ n := Fin.pos (rEmb (τ x))
      rw [Finset.sum_eq_single 0]
      · simp only [Function.iterate_zero_apply, ↓reduceIte]
      · intro s _ hs0
        refine ite_eq_right fun heq : f^[s] (rEmb (τ x)) = rEmb (τ x) => ?_
        have hd_eq := hd_iter s (rEmb (τ x)) (heq.symm ▸ hx_not)
        rw [heq] at hd_eq
        omega
      · intro h0
        exact absurd (Finset.mem_range.mpr hn_pos) h0
    have hEWc_det : EWc.det = 1 := by
      rw [← Matrix.det_submatrix_equiv_self τ EWc, Matrix.det_of_isUpperTriangular hupper]
      exact Finset.prod_eq_one fun x _ => hdiag x
    rw [← Matrix.det_submatrix_equiv_self eW E, hE_sub, Matrix.det_fromBlocks_zero₂₁, hEWc_det,
      Matrix.det_one, one_mul]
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
        simp only [Matrix.mul_apply, N, Matrix.of_apply, dite_eq_right ha_not, sub_mul, ite_mul,
          one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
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
          hroot_step, sub_self]
    | inr t =>
      have ht_mem : wEmb t ∈ W := Finset.orderEmbOfFin_mem W rfl t
      have ht_symm : (W.orderIsoOfFin rfl).symm ⟨wEmb t, ht_mem⟩ = t :=
        (W.orderIsoOfFin rfl).symm_apply_apply t
      have hrow_mul : ∀ j : Fin n, (N * E) (wEmb t) j = E (uEmb t) j := by
        intro j
        simp only [Matrix.mul_apply, N, Matrix.of_apply, dite_eq_left ht_mem, ht_symm, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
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
  let φ (t : Fin W.card) : Fin W.card :=
    (W.orderIsoOfFin rfl).symm ⟨f^[n] (uEmb t), hf.right.right (uEmb t)⟩
  have hwEmb_φ : ∀ t : Fin W.card, wEmb (φ t) = f^[n] (uEmb t) := fun t => by
    change ((W.orderIsoOfFin rfl) (φ t)).val = f^[n] (uEmb t)
    rw [(W.orderIsoOfFin rfl).apply_symm_apply]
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
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, π,
        Equiv.ofBijective_apply]
    have hP_det : P.det = (-1 : ℤ) ^ chaikenInversions U f := by
      rw [hP_perm, Matrix.det_permute, Matrix.det_one, mul_one, perm_sign_eq_pow_inversions,
        chaikenInversions, card_filter_prod_orderEmbOfFin U hWU.symm
          (fun x y => x < y ∧ f^[n] y < f^[n] x)]
      refine congrArg ((-1 : ℤ) ^ ·) ?_
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        π, Equiv.ofBijective_apply, ← huEmb_def, uEmb.lt_iff_lt, ← wEmb.lt_iff_lt, hwEmb_φ]
    rw [sign_complSumEquiv_trans_symm W U hWU, hP_det, ← pow_add]
    rfl
  · have hnot_inj : ¬ Function.Injective φ := by
      intro hinj
      apply himg
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
        exact hf.right.right u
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

/-- **Chaiken's All-Minors Weighted Directed Matrix-Tree Theorem (1982):** over *every*
commutative ring `R` (including `ℤ`, `ZMod 2`, `ZMod 4`, and `MvPolynomial`), for any
`W, U : Finset (Fin n)` with `W.card = U.card`, `det (w.laplacian|_{Wᶜ × Uᶜ})` equals the
Chaiken-signed weight sum over all `(W, U)`-forests. -/
theorem chaiken_all_minors_matrix_tree {R : Type u} [CommRing R] {n : ℕ}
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
    · have hrf : IsRootedInForest W f := ⟨hf.right.left, hf.right.right, hroot⟩
      rw [det_basisDiffMinorInt_of_rooted W U hWU hrf]
      by_cases himg : U.image (f^[n]) = W
      · have hcf : IsChaikenForest W U f := ⟨hrf, himg⟩
        rw [ite_eq_left himg, ite_eq_left hcf]
      · have hncf : ¬ IsChaikenForest W U f := fun h => himg h.right
        rw [ite_eq_right himg, ite_eq_right hncf, Int.cast_zero, zero_mul]
    · have hncf : ¬ IsChaikenForest W U f := fun h => hroot h.left.right.right
      rw [det_basisDiffMinorInt_of_not_rooted W U hWU hf.right hroot, ite_eq_right hncf,
        Int.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hf => ⟨hf.left.left, hf.left.right.left⟩

/-- **Chaiken's Principal-Minor `W`-Rooted Spanning In-Forest Theorem:** when `W = U`, every
`W`-rooted in-forest is a `(W, W)`-forest with `chaikenSign W W f = 1`, so
`det (w.laplacian|_{Wᶜ × Wᶜ})` is the unsigned weight sum over all spanning `W`-rooted
in-forests. -/
theorem chaiken_principal_minor_inForest {R : Type u} [CommRing R] {n : ℕ}
    (w : Matrix (Fin n) (Fin n) R) (W : Finset (Fin n)) :
    (finsetComplMinor w.laplacian W W rfl).det =
      ∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight w W f := by
  rw [chaiken_all_minors_matrix_tree w W W rfl]
  have hfilt : Finset.univ.filter (IsChaikenForest W W) =
      Finset.univ.filter (IsRootedInForest W) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsChaikenForest,
      and_iff_left_iff_imp]
    intro hf
    calc W.image (f^[n]) = W.image id :=
          Finset.image_congr fun r hr => Function.iterate_fixed (hf.left _ hr) n
      _ = W := Finset.image_id
  rw [hfilt]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.mem_filter] at hf
  have hinv : chaikenInversions W f = 0 := by
    rw [chaikenInversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    rw [Finset.mem_product] at hp
    rw [Function.iterate_fixed (hf.right.left _ hp.left) n,
      Function.iterate_fixed (hf.right.left _ hp.right) n]
    exact fun h => Nat.lt_asymm h.left h.right
  have hsign : chaikenSign W W f = 1 := by
    dsimp only [chaikenSign]
    rw [hinv, add_zero, ← two_mul, pow_mul]
    norm_num
  rw [hsign, Int.cast_one, one_mul]

/-- **Cofactor column-independence (Tutte single-root cofactor law):** for any `r u : Fin n`,
`(-1) ^ (r + u) * det (w.laplacian|_{\{r\}ᶜ × \{u\}ᶜ})` equals the `{r}`-rooted in-arborescence
sum. -/
theorem chaiken_single_cofactor {R : Type u} [CommRing R] {n : ℕ}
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
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsChaikenForest,
      Finset.image_singleton, Finset.singleton_inj, and_iff_left_iff_imp]
    intro hf
    exact Finset.mem_singleton.mp (hf.right.right u)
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
theorem chaiken_two_root_transfer_minor {R : Type u} [CommRing R] {n : ℕ}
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
  have hdisj : Disjoint Fpos Fneg := by
    rw [Finset.disjoint_filter]
    intro f _ h1 h2
    exact hr.ne (h1.right.left.symm.trans h2.right.left)
  have hunion : Finset.univ.filter (IsChaikenForest {r₁, r₂} {u₁, u₂}) = Fpos ∪ Fneg := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, IsChaikenForest,
      Fpos, Fneg]
    constructor
    · rintro ⟨hrf, himg⟩
      have hr₁_mem : r₁ ∈ ({u₁, u₂} : Finset (Fin n)).image (f^[n]) := by
        rw [himg]
        exact Finset.mem_insert_self r₁ {r₂}
      have hr₂_mem : r₂ ∈ ({u₁, u₂} : Finset (Fin n)).image (f^[n]) := by
        rw [himg]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left] at hr₁_mem hr₂_mem
      rcases hr₁_mem with h11 | h12 <;> rcases hr₂_mem with h21 | h22
      · exact absurd (h11.symm.trans h21) hr.ne
      · exact Or.inl ⟨hrf, h11, h22⟩
      · exact Or.inr ⟨hrf, h21, h12⟩
      · exact absurd (h12.symm.trans h22) hr.ne
    · rintro (⟨hrf, h1, h2⟩ | ⟨hrf, h1, h2⟩)
      · refine ⟨hrf, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, h1, h2]
      · refine ⟨hrf, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, h1, h2, Finset.pair_comm]
  rw [hunion, Finset.sum_union hdisj]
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

/-- An undirected spanning `W`-rooted forest of `G`: an acyclic subgraph `F ≤ G` in which every
vertex reaches a unique root in `W`. -/
@[expose] def IsSpanningRootedForest {V : Type*} (G : SimpleGraph V)
    (W : Finset V) (F : SimpleGraph V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ ∀ v : V, ∃! r : V, r ∈ W ∧ F.Reachable v r

private theorem edgesOfForest_injOn {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) :
    Set.InjOn (fun i : Fin n => s(i, f i)) ((Wᶜ : Finset (Fin n)) : Set (Fin n)) := by
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_compl] at hi hj
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have h2cycle : ∀ t : ℕ, f^[t] i = i ∨ f^[t] i = j := by
      intro t
      induction t with
      | zero => exact Or.inl rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with hti | htj
        · rw [hti, h2]
          exact Or.inr rfl
        · rw [htj, ← h1]
          exact Or.inl rfl
    rcases h2cycle n with hni | hnj
    · exact absurd (hni ▸ hf.right.right i) hi
    · exact absurd (hnj ▸ hf.right.right i) hj

private theorem walk_snd_copy {V : Type*} {F : SimpleGraph V} {u v u' v' : V}
    (p : F.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).snd = p.snd := by
  subst hu hv
  rfl

private def forestEdgeFinset {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Finset (Sym2 (Fin n)) :=
  Wᶜ.image fun i => s(i, f i)

private theorem adj_fromEdgeSet_forestEdgeFinset {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) (u v : Fin n) :
    (SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))).Adj u v ↔
      (u ∈ Wᶜ ∧ f u = v) ∨ (v ∈ Wᶜ ∧ f v = u) := by
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Finset.mem_coe, forestEdgeFinset, Finset.mem_image, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩
    · exact Or.inl ⟨hi, rfl⟩
    · exact Or.inr ⟨hi, rfl⟩
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact ⟨⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩,
        (hf.right.left u (Finset.mem_compl.mp hu)).symm⟩
    · exact ⟨⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩,
        hf.right.left v (Finset.mem_compl.mp hv)⟩

private theorem isSpanningRootedForest_of_rootedInForest {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} {f : Fin n → Fin n} (hf : IsRootedInForest W f)
    (hadjG : ∀ i ∈ Wᶜ, G.Adj i (f i)) :
    IsSpanningRootedForest G W
      (SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))) := by
  set F := SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))
  have hF_le : F ≤ G := by
    intro u v huv
    rcases (adj_fromEdgeSet_forestEdgeFinset hf u v).mp huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hadjG u hu
    · exact (hadjG v hv).symm
  have hF_acyc : F.IsAcyclic := by
    by_contra hnot_acyc
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot_acyc
    obtain ⟨v₀, c₀, hc₀⟩ := hnot_acyc
    let Dset : Set ℕ := {k : ℕ | ∃ (u : Fin n) (c : F.Walk u u),
      c.IsCycle ∧ rootStepDist W f u = k}
    have hD_fin : Dset.Finite := by
      refine Set.Finite.subset (Set.finite_le_nat n) ?_
      rintro k ⟨u, _, _, rfl⟩
      exact le_trans (Finset.card_filter_le (Finset.range n) (fun s => f^[s] u ∉ W))
        (by rw [Finset.card_range])
    obtain ⟨kmax, ⟨u, c', hc', hkmax⟩, hmax_prop⟩ :=
      hD_fin.exists_maximal ⟨rootStepDist W f v₀, ⟨v₀, c₀, hc₀, rfl⟩⟩
    have hsnd_mem : ∀ {a b : Fin n} (p : F.Walk a b), ¬ p.Nil → p.snd ∈ p.support := by
      intro a b p hp
      cases p with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
      | cons _ q =>
        rw [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ q.start_mem_support
    have h_adj_forced : ∀ x : Fin n, F.Adj u x → x ∈ c'.support → x = f u := by
      intro x hux hx_supp
      have hc_x : (c'.rotate x hx_supp).IsCycle := hc'.rotate hx_supp
      have hdx : rootStepDist W f x ≤ kmax := by
        by_contra hgt
        exact hgt (hmax_prop ⟨x, c'.rotate x hx_supp, hc_x, rfl⟩ (le_of_lt (not_le.mp hgt)))
      rw [← hkmax] at hdx
      rcases (adj_fromEdgeSet_forestEdgeFinset hf u x).mp hux with ⟨_, hfu⟩ | ⟨hxWc, hfx⟩
      · exact hfu.symm
      · have hstep := rootStepDist_step hf (Finset.mem_compl.mp hxWc)
        rw [hfx] at hstep
        omega
    have hpen_mem : c'.penultimate ∈ c'.support := by
      have hrev_not_nil : ¬ c'.reverse.Nil := hc'.reverse.not_nil
      have hmem_rev := hsnd_mem c'.reverse hrev_not_nil
      rw [SimpleGraph.Walk.snd_reverse, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hmem_rev
      exact hmem_rev
    have hsnd_eq : c'.snd = f u :=
      h_adj_forced c'.snd (c'.adj_snd hc'.not_nil) (hsnd_mem c' hc'.not_nil)
    have hpen_eq : c'.penultimate = f u :=
      h_adj_forced c'.penultimate (c'.adj_penultimate hc'.not_nil).symm hpen_mem
    exact hc'.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)
  have hreach_inv : ∀ {u v : Fin n}, F.Reachable u v → f^[n] u = f^[n] v := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      rw [← ih]
      rcases (adj_fromEdgeSet_forestEdgeFinset hf a b).mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
          hf.left _ (hf.right.right a)]
      · symm
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
          hf.left _ (hf.right.right b)]
  have hreach_iter : ∀ (s : ℕ) (v : Fin n), F.Reachable v (f^[s] v) := by
    intro s
    induction s with
    | zero => exact fun v => SimpleGraph.Reachable.refl v
    | succ s ih =>
      intro v
      rw [Function.iterate_succ_apply']
      by_cases hfs : f^[s] v ∈ W
      · rw [hf.left _ hfs]
        exact ih v
      · have hadj_step : F.Adj (f^[s] v) (f (f^[s] v)) :=
          (adj_fromEdgeSet_forestEdgeFinset hf _ _).mpr (Or.inl ⟨Finset.mem_compl.mpr hfs, rfl⟩)
        exact (ih v).trans hadj_step.reachable
  refine ⟨hF_le, hF_acyc, fun v => ⟨f^[n] v, ⟨hf.right.right v, hreach_iter n v⟩, ?_⟩⟩
  rintro r ⟨hrW, hvr⟩
  rw [hreach_inv hvr, Function.iterate_fixed (hf.left _ hrW) n]

private theorem exists_path_to_root_of_rootedInForest {n : ℕ} {W : Finset (Fin n)}
    {f : Fin n → Fin n} (hf : IsRootedInForest W f) (i : Fin n) :
    let F := SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))
    ∃ p : F.Walk i (f^[n] i), p.IsPath ∧ (i ∈ Wᶜ → p.snd = f i) := by
  set F := SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))
  suffices ∀ (k : ℕ) (j : Fin n), rootStepDist W f j = k →
      ∃ p : F.Walk j (f^[n] j), p.IsPath ∧
        (∀ x ∈ p.support, rootStepDist W f x ≤ k) ∧ (j ∈ Wᶜ → p.snd = f j) by
    obtain ⟨p, hp, _, hsnd⟩ := this (rootStepDist W f i) i rfl
    exact ⟨p, hp, hsnd⟩
  intro k
  induction k with
  | zero =>
    intro j hdj
    have hjW : j ∈ W := by
      by_contra hj_not
      have hstep := rootStepDist_step hf hj_not
      omega
    have hroot_eq : f^[n] j = j := Function.iterate_fixed (hf.left _ hjW) n
    refine ⟨SimpleGraph.Walk.nil.copy rfl hroot_eq.symm, ?_, ?_,
      fun hc => absurd hjW (Finset.mem_compl.mp hc)⟩
    · rw [SimpleGraph.Walk.isPath_copy]
      exact SimpleGraph.Walk.IsPath.nil
    · intro x hx
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rw [hx, hdj]
  | succ k ih =>
    intro j hdj
    have hj_not : j ∉ W := by
      intro hjW
      have h0 := rootStepDist_zero_of_mem hf hjW
      omega
    have hjWc : j ∈ Wᶜ := Finset.mem_compl.mpr hj_not
    have hdfj : rootStepDist W f (f j) = k := by
      have := rootStepDist_step hf hj_not
      omega
    obtain ⟨q, hq_path, hq_le, _⟩ := ih (f j) hdfj
    have hroot_eq : f^[n] (f j) = f^[n] j := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
        hf.left _ (hf.right.right j)]
    have hadj_step : F.Adj j (f j) :=
      (adj_fromEdgeSet_forestEdgeFinset hf j (f j)).mpr (Or.inl ⟨hjWc, rfl⟩)
    have hj_not_supp : j ∉ q.support := by
      intro hmem
      have hle := hq_le j hmem
      omega
    let p : F.Walk j (f^[n] j) := (SimpleGraph.Walk.cons hadj_step q).copy rfl hroot_eq
    refine ⟨p, ?_, ?_, fun _ => ?_⟩
    · dsimp only [p]
      rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hq_path, hj_not_supp⟩
    · intro x hx
      dsimp only [p] at hx
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq
      · omega
      · exact Nat.le_succ_of_le (hq_le x hxq)
    · dsimp only [p]
      rw [walk_snd_copy, SimpleGraph.Walk.snd_cons]

/-- **Undirected Kirchhoff–Chaiken weighted `W`-rooted spanning-forest theorem:** for symmetric
edge weights `wt : Sym2 (Fin n) → R` on `G`, orienting every tree component toward its unique root
in `W` identifies `det (L|_{Wᶜ × Wᶜ})` (for the Laplacian of the weighted adjacency matrix) with
the edge-weight sum over all edge subsets `E ⊆ G.edgeFinset` forming a spanning `W`-rooted forest
of `G` (recovering Kirchhoff's weighted spanning-tree sum at `W = {r}`). -/
theorem kirchhoff_chaiken_undirected_rootedForest {R : Type u} [CommRing R] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → R)
    (W : Finset (Fin n))
    [DecidablePred fun E : Finset (Sym2 (Fin n)) =>
      IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))] :
    (finsetComplMinor
      (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0).laplacian W W rfl).det =
      ∑ E ∈ G.edgeFinset.powerset.filter (fun E : Finset (Sym2 (Fin n)) =>
          IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))),
        ∏ e ∈ E, wt e := by
  rw [chaiken_principal_minor_inForest]
  have hfilter_adj :
      (∑ f ∈ Finset.univ.filter (IsRootedInForest W),
        forestArcWeight (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0) W f) =
      ∑ f ∈ Finset.univ.filter (fun f => IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)),
        ∏ i ∈ Wᶜ, wt s(i, f i) := by
    have hrewrite : ∀ f ∈ Finset.univ.filter (IsRootedInForest W),
        forestArcWeight (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0) W f =
          if ∀ i ∈ Wᶜ, G.Adj i (f i) then ∏ i ∈ Wᶜ, wt s(i, f i) else 0 := by
      intro f _
      dsimp only [forestArcWeight, Matrix.of_apply]
      by_cases hadj : ∀ i ∈ Wᶜ, G.Adj i (f i)
      · rw [ite_eq_left hadj]
        exact Finset.prod_congr rfl fun i hi => ite_eq_left (hadj i hi)
      · rw [ite_eq_right hadj]
        push Not at hadj
        obtain ⟨i₀, hi₀, hnot⟩ := hadj
        exact Finset.prod_eq_zero hi₀ (ite_eq_right hnot)
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter, Finset.filter_filter]
  rw [hfilter_adj]
  refine Finset.sum_nbij (forestEdgeFinset W) ?_ ?_ ?_ ?_
  · intro f hf_mem
    rw [Finset.mem_filter] at hf_mem
    obtain ⟨_, hf, hadjG⟩ := hf_mem
    have hE_sub : forestEdgeFinset W f ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr (hadjG i hi)
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hE_sub, isSpanningRootedForest_of_rootedInForest hf hadjG⟩
  · intro f₁ hf₁_mem f₂ hf₂_mem heq_edges
    rw [Finset.mem_coe, Finset.mem_filter] at hf₁_mem hf₂_mem
    obtain ⟨_, hf₁, hadj₁⟩ := hf₁_mem
    obtain ⟨_, hf₂, _⟩ := hf₂_mem
    set F := SimpleGraph.fromEdgeSet (forestEdgeFinset W f₁ : Set (Sym2 (Fin n)))
    have hF_forest : IsSpanningRootedForest G W F :=
      isSpanningRootedForest_of_rootedInForest hf₁ hadj₁
    funext i
    by_cases hi : i ∈ W
    · rw [hf₁.left i hi, hf₂.left i hi]
    · have hiWc : i ∈ Wᶜ := Finset.mem_compl.mpr hi
      obtain ⟨p₁, hp₁, hsnd₁⟩ := exists_path_to_root_of_rootedInForest hf₁ i
      have hF_eq : SimpleGraph.fromEdgeSet (forestEdgeFinset W f₂ : Set (Sym2 (Fin n))) = F := by
        dsimp only [F]
        rw [heq_edges]
      obtain ⟨p₂, hp₂, hsnd₂⟩ : ∃ p₂ : F.Walk i (f₂^[n] i), p₂.IsPath ∧ (i ∈ Wᶜ → p₂.snd = f₂ i) :=
        hF_eq ▸ exists_path_to_root_of_rootedInForest hf₂ i
      have hroot_eq : f₁^[n] i = f₂^[n] i :=
        (hF_forest.right.right i).unique ⟨hf₁.right.right i, p₁.reachable⟩
          ⟨hf₂.right.right i, p₂.reachable⟩
      have hp_eq : p₁ = p₂.copy rfl hroot_eq.symm :=
        Subtype.mk.inj (hF_forest.right.left.subsingleton_path i (f₁^[n] i) |>.elim
          ⟨p₁, hp₁⟩ ⟨p₂.copy rfl hroot_eq.symm, (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp₂⟩)
      rw [← hsnd₁ hiWc, ← hsnd₂ hiWc, hp_eq, walk_snd_copy]
  · intro E hE_mem
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hE_mem
    obtain ⟨hE_sub, hFG, hAcyc, hUniqueRoot⟩ := hE_mem
    set F := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
    choose root hroot_spec hroot_uniq using hUniqueRoot
    have hex_path : ∀ v : Fin n, ∃ p : F.Walk v (root v), p.IsPath :=
      fun v => (hroot_spec v).right.exists_isPath
    choose path hpath using hex_path
    let f (v : Fin n) : Fin n := if v ∈ W then v else (path v).snd
    have hroot_of_W : ∀ r ∈ W, root r = r :=
      fun r hr => (hroot_uniq r r ⟨hr, SimpleGraph.Reachable.refl r⟩).symm
    have hadj_step : ∀ i : Fin n, i ∉ W → F.Adj i (f i) := by
      intro i hi
      dsimp only [f]
      rw [ite_eq_right hi]
      have hne : i ≠ root i := fun heq => hi (heq ▸ (hroot_spec i).left)
      exact (path i).adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
    have hlen_step : ∀ i : Fin n, i ∉ W → (path (f i)).length + 1 = (path i).length := by
      intro i hi
      have hne : i ≠ root i := fun heq => hi (heq ▸ (hroot_spec i).left)
      have hnot_nil : ¬ (path i).Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hroot_fi : root (f i) = root i :=
        (hroot_uniq (f i) (root i)
          ⟨(hroot_spec i).left, (hadj_step i hi).symm.reachable.trans (hroot_spec i).right⟩).symm
      have hfi_eq : f i = (path i).snd := by
        dsimp only [f]
        rw [ite_eq_right hi]
      let q : F.Walk (f i) (root (f i)) := (path i).tail.copy hfi_eq.symm hroot_fi.symm
      have hq_path : q.IsPath := by
        dsimp only [q]
        rw [SimpleGraph.Walk.isPath_copy]
        exact (hpath i).tail
      have hq_eq : path (f i) = q :=
        Subtype.mk.inj (hAcyc.subsingleton_path (f i) (root (f i)) |>.elim
          ⟨path (f i), hpath (f i)⟩ ⟨q, hq_path⟩)
      rw [hq_eq]
      dsimp only [q]
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_tail_add_one hnot_nil]
    have hpath_W_zero : ∀ r ∈ W, (path r).length = 0 := by
      intro r hr
      let hnil : F.Walk r (root r) := SimpleGraph.Walk.nil.copy rfl (hroot_of_W r hr).symm
      have hnil_path : hnil.IsPath :=
        (SimpleGraph.Walk.isPath_copy _ _ _).mpr SimpleGraph.Walk.IsPath.nil
      have heq : path r = hnil :=
        Subtype.mk.inj (hAcyc.subsingleton_path r (root r) |>.elim
          ⟨path r, hpath r⟩ ⟨hnil, hnil_path⟩)
      rw [heq]
      simp only [hnil, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
    have hlen_lt_n : ∀ v : Fin n, (path v).length < n := by
      intro v
      have hle := (hpath v).support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
      omega
    have hreach_W : ∀ v : Fin n, f^[n] v ∈ W := by
      suffices ∀ (k : ℕ) (v : Fin n), (path v).length ≤ k → f^[k] v ∈ W by
        exact fun v => this n v (Nat.le_of_lt (hlen_lt_n v))
      intro k
      induction k with
      | zero =>
        intro v hv
        rw [Function.iterate_zero_apply]
        by_contra hv_not
        have := hlen_step v hv_not
        omega
      | succ k ih =>
        intro v hv
        rw [Function.iterate_succ_apply]
        by_cases hvW : v ∈ W
        · have hfv : f v = v := ite_eq_left hvW
          rw [hfv]
          exact ih v (by rw [hpath_W_zero v hvW]; exact Nat.zero_le k)
        · have hstep := hlen_step v hvW
          exact ih (f v) (by omega)
    have hf_valid : IsRootedInForest W f :=
      ⟨fun r hr => ite_eq_left hr, fun i hi => (hadj_step i hi).ne.symm, hreach_W⟩
    have hf_adjG : ∀ i ∈ Wᶜ, G.Adj i (f i) :=
      fun i hi => hFG (hadj_step i (Finset.mem_compl.mp hi))
    have hedges_eq : forestEdgeFinset W f = E := by
      apply Finset.Subset.antisymm
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        have hadjF := hadj_step i (Finset.mem_compl.mp hi)
        rw [SimpleGraph.fromEdgeSet_adj] at hadjF
        exact Finset.mem_coe.mp hadjF.left
      · intro e he
        have heG : e ∈ G.edgeFinset := hE_sub he
        induction e using Sym2.ind with
        | _ u v =>
          have huvG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
          have huvF : F.Adj u v := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr he, huvG.ne⟩
          have hru_eq_rv : root u = root v :=
            (hroot_uniq u (root v)
              ⟨(hroot_spec v).left, huvF.reachable.trans (hroot_spec v).right⟩).symm
          by_cases hv_supp : v ∈ (path u).support
          · have hv_eq_snd : v = (path u).snd :=
              hAcyc.eq_snd_of_adj_start (hpath u) huvF hv_supp
            have hu_not_W : u ∉ W := by
              intro huW
              have hlen0 := hpath_W_zero u huW
              rw [SimpleGraph.Walk.length_eq_zero_iff] at hlen0
              have hv_eq_u : v = u := by
                have hsupp := SimpleGraph.Walk.nil_iff_support_eq.mp hlen0
                rw [hsupp, List.mem_singleton] at hv_supp
                exact hv_supp
              exact huvF.ne hv_eq_u.symm
            have hfu : f u = v := by
              dsimp only [f]
              rw [ite_eq_right hu_not_W, hv_eq_snd]
            rw [← hfu]
            exact Finset.mem_image.mpr ⟨u, Finset.mem_compl.mpr hu_not_W, rfl⟩
          · have hu_supp : u ∈ (path v).support := by
              by_contra hu_not_supp
              let q : F.Walk u (root u) :=
                (SimpleGraph.Walk.cons huvF (path v)).copy rfl hru_eq_rv.symm
              have hq_path : q.IsPath := by
                dsimp only [q]
                rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.cons_isPath_iff]
                exact ⟨hpath v, hu_not_supp⟩
              have hpu_eq : path u = q :=
                Subtype.mk.inj (hAcyc.subsingleton_path u (root u) |>.elim
                  ⟨path u, hpath u⟩ ⟨q, hq_path⟩)
              apply hv_supp
              rw [hpu_eq]
              dsimp only [q]
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem u (path v).start_mem_support
            have hu_eq_snd : u = (path v).snd :=
              hAcyc.eq_snd_of_adj_start (hpath v) huvF.symm hu_supp
            have hv_not_W : v ∉ W := by
              intro hvW
              have hlen0 := hpath_W_zero v hvW
              rw [SimpleGraph.Walk.length_eq_zero_iff] at hlen0
              have hu_eq_v : u = v := by
                have hsupp := SimpleGraph.Walk.nil_iff_support_eq.mp hlen0
                rw [hsupp, List.mem_singleton] at hu_supp
                exact hu_supp
              exact huvF.ne hu_eq_v
            have hfv : f v = u := by
              dsimp only [f]
              rw [ite_eq_right hv_not_W, hu_eq_snd]
            rw [Sym2.eq_swap, ← hfv]
            exact Finset.mem_image.mpr ⟨v, Finset.mem_compl.mpr hv_not_W, rfl⟩
    refine ⟨f, ?_, hedges_eq⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hf_valid, hf_adjG⟩
  · intro f hf_mem
    rw [Finset.mem_filter] at hf_mem
    exact (Finset.prod_image (edgesOfForest_injOn hf_mem.right.left)).symm

/-! ### 2. Cayley's `W`-rooted forest formula & Scoins's (1962) `K_{m, n}` formulas -/

/-- **Cayley's `W`-rooted spanning-forest formula:** for every `W : Finset (Fin n)`, the number of
spanning `W`-rooted in-forests on `Fin n` is `1` if `W.card = n` and
`W.card * n ^ (n - W.card - 1)` if `W.card < n`. -/
theorem card_rootedInForests_complete {n : ℕ} (W : Finset (Fin n)) :
    (Finset.univ.filter (IsRootedInForest W)).card =
      if W.card = n then 1 else W.card * n ^ (n - W.card - 1) := by
  by_cases hW : W.Nonempty
  · obtain ⟨r₀, _⟩ := hW
    have hn_pos : 1 ≤ n := Fin.pos r₀
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_le : W.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ W
    apply Nat.cast_injective (R := ℚ)
    let wAll : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun _ _ => 1
    have hdet := chaiken_principal_minor_inForest wAll W
    have hrhs : (∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight wAll W f) =
        ((Finset.univ.filter (IsRootedInForest W)).card : ℚ) := by
      have h1 : ∀ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight wAll W f = 1 :=
        fun _ _ => Finset.prod_const_one
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hrhs, ← hdet]
    split_ifs with hWn
    · have hWc0 : Wᶜ.card = 0 := by
        rw [Finset.card_compl, Fintype.card_fin, hWn, Nat.sub_self]
      have : IsEmpty (Fin Wᶜ.card) := ⟨fun a => by have := a.isLt; omega⟩
      rw [Matrix.det_isEmpty, Nat.cast_one]
    · have hWlt : W.card < n := lt_of_le_of_ne hcard_le hWn
      have hs_pos : 1 ≤ Wᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      let u : Fin Wᶜ.card → ℚ := fun _ => 1
      have hmat : finsetComplMinor wAll.laplacian W W rfl =
          (n : ℚ) • (1 + Matrix.replicateCol Unit (-(n : ℚ)⁻¹ • u) *
            Matrix.replicateRow Unit u) := by
        ext a b
        simp only [finsetComplMinor, Matrix.submatrix_apply, Matrix.laplacian_apply, wAll,
          Matrix.of_apply, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff, ← Fin.ext_iff,
          Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
          Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
          Matrix.replicateRow_apply, Pi.smul_apply, u, smul_eq_mul, mul_one]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          field_simp
          ring
        · simp only [hab, ↓reduceIte, zero_sub, zero_add]
          field_simp
      rw [hmat, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
      simp only [u, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs_eq : Wᶜ.card = (n - W.card - 1) + 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      have hk_eq : (n : ℚ) - (Wᶜ.card : ℚ) = (W.card : ℚ) := by
        have hadd : Wᶜ.card + W.card = n := by
          rw [Finset.card_compl_add_card, Fintype.card_fin]
        have haddQ : (Wᶜ.card : ℚ) + (W.card : ℚ) = (n : ℚ) := by exact_mod_cast hadd
        linarith
      have hpow : (n : ℚ) ^ Wᶜ.card = (n : ℚ) ^ (n - W.card - 1) * (n : ℚ) := by
        conv_lhs => rw [hs_eq]
        rw [pow_succ]
      rw [hpow]
      push_cast
      rw [← hk_eq]
      field_simp
      ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hW
    subst hW
    simp only [Finset.card_empty, zero_mul]
    split_ifs with h0n
    · subst h0n
      have huniv : Finset.univ.filter (IsRootedInForest (∅ : Finset (Fin 0))) = Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, IsRootedInForest,
          Finset.notMem_empty, IsEmpty.forall_iff, and_self]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      exact Finset.notMem_empty _ (hf.right.right ⟨0, Nat.pos_of_ne_zero (Ne.symm h0n)⟩)

private def finCompleteBipartite (m n : ℕ) : SimpleGraph (Fin (m + n)) where
  Adj i j := (i.val < m ∧ m ≤ j.val) ∨ (j.val < m ∧ m ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Nat.not_lt.mpr h2 h1⟩

private instance instDecidableRelFinCompleteBipartiteAdj (m n : ℕ) :
    DecidableRel (finCompleteBipartite m n).Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val < m ∧ m ≤ j.val) ∨ (j.val < m ∧ m ≤ i.val)))

private theorem card_leftPart_fin_add (m n : ℕ) :
    (Finset.univ.filter fun i : Fin (m + n) => i.val < m).card = m := by
  refine (Finset.card_nbij (fun x : Fin m => (⟨x.val, by omega⟩ : Fin (m + n))) ?_ ?_ ?_).symm.trans
    (Finset.card_fin m)
  · intro x _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, x.isLt, and_self]
  · intro x₁ _ x₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨y.val, hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩

private theorem card_rightPart_fin_add (m n : ℕ) :
    (Finset.univ.filter fun i : Fin (m + n) => m ≤ i.val).card = n := by
  refine (Finset.card_nbij
    (fun y : Fin n => (⟨m + y.val, by omega⟩ : Fin (m + n))) ?_ ?_ ?_).symm.trans
    (Finset.card_fin n)
  · intro y _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Nat.le_add_right, and_self]
  · intro y₁ _ y₂ _ h
    have hm_eq := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨⟨z.val - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    exact Fin.ext (by dsimp only; omega)

private theorem sum_forestArcWeight_indicator {R : Type*} [CommRing R] {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N)) :
    (∑ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then (1 : R) else 0) W f) =
    ((Finset.univ.filter fun f : Fin N → Fin N =>
      IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card : R) := by
  have hterm : ∀ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then (1 : R) else 0) W f =
        if ∀ i ∈ Wᶜ, G.Adj i (f i) then 1 else 0 := by
    intro f _
    dsimp only [forestArcWeight, Matrix.of_apply]
    by_cases hadj : ∀ i ∈ Wᶜ, G.Adj i (f i)
    · rw [ite_eq_left hadj]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (hadj i hi)
    · rw [ite_eq_right hadj]
      push Not at hadj
      obtain ⟨i₀, hi₀, hnot⟩ := hadj
      exact Finset.prod_eq_zero hi₀ (ite_eq_right hnot)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem card_rootedInForests_finCompleteBipartite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Finset (Fin (m + n))) (hW : W.Nonempty) :
    let a := (W.filter fun i : Fin (m + n) => i.val < m).card
    let b := (W.filter fun i : Fin (m + n) => m ≤ i.val).card
    (Finset.univ.filter fun f : Fin (m + n) → Fin (m + n) =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, (finCompleteBipartite m n).Adj i (f i)).card =
      if a = m then m ^ (n - b)
      else if b = n then n ^ (m - a)
      else n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b) := by
  obtain ⟨w₀, hw₀⟩ := hW
  set a := (W.filter fun i : Fin (m + n) => i.val < m).card
  set b := (W.filter fun i : Fin (m + n) => m ≤ i.val).card
  have hab_pos : 1 ≤ a + b := by
    by_cases hw₀_lt : w₀.val < m
    · have ha_pos : 0 < a :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hw₀_lt⟩⟩
      omega
    · have hb_pos : 0 < b :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, not_lt.mp hw₀_lt⟩⟩
      omega
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : Matrix (Fin (m + n)) (Fin (m + n)) ℚ :=
    Matrix.of fun i j => if (finCompleteBipartite m n).Adj i j then 1 else 0
  have hdet := chaiken_principal_minor_inForest w W
  have hrhs : (∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight w W f) =
      ((Finset.univ.filter fun f : Fin (m + n) → Fin (m + n) =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, (finCompleteBipartite m n).Adj i (f i)).card : ℚ) :=
    sum_forestArcWeight_indicator (finCompleteBipartite m n) W
  set WLc := Wᶜ.filter fun i : Fin (m + n) => i.val < m
  set WRc := Wᶜ.filter fun i : Fin (m + n) => m ≤ i.val
  have hp_add : WLc.card + a = m := by
    have hdisj : Disjoint WLc (W.filter fun i : Fin (m + n) => i.val < m) :=
      Finset.disjoint_filter_filter disjoint_compl_left
    have hunion : WLc ∪ (W.filter fun i : Fin (m + n) => i.val < m) =
        Finset.univ.filter fun i : Fin (m + n) => i.val < m := by
      ext i
      simp only [WLc, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_leftPart_fin_add]
  have hq_add : WRc.card + b = n := by
    have hdisj : Disjoint WRc (W.filter fun i : Fin (m + n) => m ≤ i.val) :=
      Finset.disjoint_filter_filter disjoint_compl_left
    have hunion : WRc ∪ (W.filter fun i : Fin (m + n) => m ≤ i.val) =
        Finset.univ.filter fun i : Fin (m + n) => m ≤ i.val := by
      ext i
      simp only [WRc, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_rightPart_fin_add]
  set p := WLc.card
  set q := WRc.card
  have hp_eq : p = m - a := by omega
  have hq_eq : q = n - b := by omega
  have ha_le : a ≤ m := by omega
  have hb_le : b ≤ n := by omega
  -- Equivalence splitting `Fin Wᶜ.card` into `Fin p ⊕ Fin q`
  let lEmb := WLc.orderEmbOfFin rfl
  let rEmbR := WRc.orderEmbOfFin rfl
  let wcIso := Wᶜ.orderIsoOfFin rfl
  have hl_wc : ∀ x : Fin p, lEmb x ∈ Wᶜ :=
    fun x => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x)).left
  have hr_wc : ∀ y : Fin q, rEmbR y ∈ Wᶜ :=
    fun y => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y)).left
  let e : Fin p ⊕ Fin q ≃ Fin Wᶜ.card := {
    toFun := Sum.elim (fun x => wcIso.symm ⟨lEmb x, hl_wc x⟩)
      (fun y => wcIso.symm ⟨rEmbR y, hr_wc y⟩)
    invFun := fun z =>
      if hz : (wcIso z).val.val < m then
        Sum.inl ((WLc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, hz⟩⟩)
      else
        Sum.inr ((WRc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, not_lt.mp hz⟩⟩)
    left_inv := fun s => by
      cases s with
      | inl x =>
        dsimp only [Sum.elim_inl]
        have hx_lt : (lEmb x).val < m :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x)).right
        have hwc : (wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).val = lEmb x := by
          rw [wcIso.apply_symm_apply]
        have hz : (wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).val.val < m := by rwa [hwc]
        rw [dite_eq_left hz]
        congr 1
        have hsub : (⟨(wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).val,
            Finset.mem_filter.mpr ⟨(wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).property, hz⟩⟩ :
            {v // v ∈ WLc}) = (WLc.orderIsoOfFin rfl) x := Subtype.ext hwc
        rw [hsub, (WLc.orderIsoOfFin rfl).symm_apply_apply]
      | inr y =>
        dsimp only [Sum.elim_inr]
        have hy_ge : m ≤ (rEmbR y).val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y)).right
        have hwc : (wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).val = rEmbR y := by
          rw [wcIso.apply_symm_apply]
        have hz : ¬ (wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).val.val < m := by
          rw [hwc]
          exact not_lt.mpr hy_ge
        rw [dite_eq_right hz]
        congr 1
        have hsub : (⟨(wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).val,
            Finset.mem_filter.mpr
              ⟨(wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).property, not_lt.mp hz⟩⟩ :
            {v // v ∈ WRc}) = (WRc.orderIsoOfFin rfl) y := Subtype.ext hwc
        rw [hsub, (WRc.orderIsoOfFin rfl).symm_apply_apply]
    right_inv := fun z => by
      dsimp only
      by_cases hz : (wcIso z).val.val < m
      · rw [dite_eq_left hz, Sum.elim_inl]
        set x := (WLc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, hz⟩⟩
        have hl : lEmb x = (wcIso z).val := by
          change ((WLc.orderIsoOfFin rfl) x).val = (wcIso z).val
          rw [(WLc.orderIsoOfFin rfl).apply_symm_apply]
        have hsub : (⟨lEmb x, hl_wc x⟩ : {v // v ∈ Wᶜ}) = wcIso z := Subtype.ext hl
        rw [hsub, wcIso.symm_apply_apply]
      · rw [dite_eq_right hz, Sum.elim_inr]
        set y := (WRc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, not_lt.mp hz⟩⟩
        have hr : rEmbR y = (wcIso z).val := by
          change ((WRc.orderIsoOfFin rfl) y).val = (wcIso z).val
          rw [(WRc.orderIsoOfFin rfl).apply_symm_apply]
        have hsub : (⟨rEmbR y, hr_wc y⟩ : {v // v ∈ Wᶜ}) = wcIso z := Subtype.ext hr
        rw [hsub, wcIso.symm_apply_apply]
  }
  have hout_left : ∀ i : Fin (m + n), i.val < m → (∑ j : Fin (m + n), w i j) = (n : ℚ) := by
    intro i hi
    have hfilt : Finset.univ.filter (fun j => (finCompleteBipartite m n).Adj i j) =
        Finset.univ.filter fun j : Fin (m + n) => m ≤ j.val := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, finCompleteBipartite]
      constructor
      · rintro (⟨_, hj⟩ | ⟨_, hmi⟩)
        · exact hj
        · omega
      · exact fun hj => Or.inl ⟨hi, hj⟩
    simp only [w, Matrix.of_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
      card_rightPart_fin_add, nsmul_eq_mul, mul_one]
  have hout_right : ∀ i : Fin (m + n), m ≤ i.val → (∑ j : Fin (m + n), w i j) = (m : ℚ) := by
    intro i hi
    have hfilt : Finset.univ.filter (fun j => (finCompleteBipartite m n).Adj i j) =
        Finset.univ.filter fun j : Fin (m + n) => j.val < m := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, finCompleteBipartite]
      constructor
      · rintro (⟨him, _⟩ | ⟨hj, _⟩)
        · omega
        · exact hj
      · exact fun hj => Or.inr ⟨hj, hi⟩
    simp only [w, Matrix.of_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
      card_leftPart_fin_add, nsmul_eq_mul, mul_one]
  let A : Matrix (Fin p) (Fin p) ℚ := (n : ℚ) • 1
  let B : Matrix (Fin p) (Fin q) ℚ := Matrix.of fun _ _ => -1
  let C : Matrix (Fin q) (Fin p) ℚ := Matrix.of fun _ _ => -1
  let D : Matrix (Fin q) (Fin q) ℚ := (m : ℚ) • 1
  have hblock : (finsetComplMinor w.laplacian W W rfl).submatrix e e =
      Matrix.fromBlocks A B C D := by
    have hwc_e_inl : ∀ x : Fin p, (Wᶜ.orderEmbOfFin rfl) (e (Sum.inl x)) = lEmb x := fun x => by
      change (wcIso (wcIso.symm ⟨lEmb x, _⟩)).val = lEmb x
      rw [wcIso.apply_symm_apply]
    have hwc_e_inr : ∀ y : Fin q, (Wᶜ.orderEmbOfFin rfl) (e (Sum.inr y)) = rEmbR y := fun y => by
      change (wcIso (wcIso.symm ⟨rEmbR y, _⟩)).val = rEmbR y
      rw [wcIso.apply_symm_apply]
    have hoff_adj : ∀ {i j : Fin (m + n)}, (finCompleteBipartite m n).Adj i j →
        w.laplacian i j = -1 := fun hadj => by
      simp only [Matrix.laplacian_apply, hadj.ne, ↓reduceIte, w, Matrix.of_apply, hadj, zero_sub]
    ext u v
    cases u with
    | inl x₁ =>
      have hx₁ : (lEmb x₁).val < m :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x₁)).right
      cases v with
      | inl x₂ =>
        have hx₂ : (lEmb x₂).val < m :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x₂)).right
        simp only [Matrix.submatrix_apply, finsetComplMinor, hwc_e_inl, Matrix.laplacian_apply,
          Matrix.fromBlocks_apply₁₁, A, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hx : x₁ = x₂
        · subst hx
          have hself : w (lEmb x₁) (lEmb x₁) = 0 := by
            simp only [w, Matrix.of_apply, (finCompleteBipartite m n).irrefl, ↓reduceIte]
          simp only [↓reduceIte, hout_left _ hx₁, hself, sub_zero, mul_one]
        · have hne : lEmb x₁ ≠ lEmb x₂ := lEmb.injective.ne hx
          have hnadj : ¬ (finCompleteBipartite m n).Adj (lEmb x₁) (lEmb x₂) := by
            simp only [finCompleteBipartite]
            omega
          simp only [hne, hx, ↓reduceIte, w, Matrix.of_apply, hnadj, sub_zero, mul_zero]
      | inr y₂ =>
        have hy₂ : m ≤ (rEmbR y₂).val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y₂)).right
        simp only [Matrix.submatrix_apply, finsetComplMinor, hwc_e_inl, hwc_e_inr,
          hoff_adj (Or.inl ⟨hx₁, hy₂⟩), Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply]
    | inr y₁ =>
      have hy₁ : m ≤ (rEmbR y₁).val :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y₁)).right
      cases v with
      | inl x₂ =>
        have hx₂ : (lEmb x₂).val < m :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x₂)).right
        simp only [Matrix.submatrix_apply, finsetComplMinor, hwc_e_inr, hwc_e_inl,
          hoff_adj (Or.inr ⟨hx₂, hy₁⟩), Matrix.fromBlocks_apply₂₁, C, Matrix.of_apply]
      | inr y₂ =>
        have hy₂ : m ≤ (rEmbR y₂).val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y₂)).right
        simp only [Matrix.submatrix_apply, finsetComplMinor, hwc_e_inr, Matrix.laplacian_apply,
          Matrix.fromBlocks_apply₂₂, D, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hy : y₁ = y₂
        · subst hy
          have hself : w (rEmbR y₁) (rEmbR y₁) = 0 := by
            simp only [w, Matrix.of_apply, (finCompleteBipartite m n).irrefl, ↓reduceIte]
          simp only [↓reduceIte, hout_right _ hy₁, hself, sub_zero, mul_one]
        · have hne : rEmbR y₁ ≠ rEmbR y₂ := rEmbR.injective.ne hy
          have hnadj : ¬ (finCompleteBipartite m n).Adj (rEmbR y₁) (rEmbR y₂) := by
            simp only [finCompleteBipartite]
            omega
          simp only [hne, hy, ↓reduceIte, w, Matrix.of_apply, hnadj, sub_zero, mul_zero]
  let instInvA : Invertible A :=
    ⟨(n : ℚ)⁻¹ • 1,
      by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        rw [mul_inv_cancel₀ hn_ne, one_smul],
      by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        rw [inv_mul_cancel₀ hn_ne, one_smul]⟩
  let uq : Fin q → ℚ := fun _ => 1
  have hschur : D - C * ⅟A * B =
      (m : ℚ) • (1 + Matrix.replicateCol Unit (-((p : ℚ) / ((m : ℚ) * (n : ℚ))) • uq) *
        Matrix.replicateRow Unit uq) := by
    ext y₁ y₂
    have hinvA : (⅟A : Matrix (Fin p) (Fin p) ℚ) = (n : ℚ)⁻¹ • 1 := rfl
    have hCAB : (C * ⅟A * B) y₁ y₂ = (p : ℚ) * (n : ℚ)⁻¹ := by
      rw [hinvA, Matrix.mul_apply]
      have hCA : ∀ x : Fin p, (C * ((n : ℚ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℚ))) y₁ x =
          -(n : ℚ)⁻¹ := by
        intro x
        simp only [C, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      simp only [hCA, B, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [Matrix.sub_apply, hCAB]
    simp only [D, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Pi.smul_apply, uq, smul_eq_mul, mul_one]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceIte]
      field_simp
      ring
    · simp only [hy, ↓reduceIte, zero_add]
      field_simp
      ring
  have hdet_val : (finsetComplMinor w.laplacian W W rfl).det =
      (n : ℚ) ^ p * ((m : ℚ) ^ q * (1 - (q : ℚ) * (p : ℚ) / ((m : ℚ) * (n : ℚ)))) := by
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks₁₁, hschur]
    have hdetA : A.det = (n : ℚ) ^ p := by
      dsimp only [A]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    rw [hdetA, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
    simp only [uq, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  apply Nat.cast_injective (R := ℚ)
  rw [← hrhs, ← hdet, hdet_val]
  split_ifs with ham hbn
  · have hp0 : p = 0 := by omega
    rw [hp0, hq_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one,
      Nat.cast_pow]
  · have hq0 : q = 0 := by omega
    rw [hq0, hp_eq, pow_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero, mul_one, mul_one,
      Nat.cast_pow]
  · have hp_succ : p = (m - a - 1) + 1 := by omega
    have hq_succ : q = (n - b - 1) + 1 := by omega
    have hab_le : a * b < a * n + b * m := by
      by_cases ha0 : 1 ≤ a
      · have hbn_lt : b < n := lt_of_le_of_ne hb_le hbn
        have hlt : a * b < a * n := Nat.mul_lt_mul_of_pos_left hbn_lt ha0
        omega
      · have hb0 : 1 ≤ b := by omega
        have ham_lt : a < m := lt_of_le_of_ne ha_le ham
        have hlt : a * b < m * b := Nat.mul_lt_mul_of_pos_right ham_lt hb0
        rw [mul_comm m b] at hlt
        omega
    have hpow_p : (n : ℚ) ^ p = (n : ℚ) ^ (m - a - 1) * (n : ℚ) := by
      conv_lhs => rw [hp_succ]
      rw [pow_succ]
    have hpow_q : (m : ℚ) ^ q = (m : ℚ) ^ (n - b - 1) * (m : ℚ) := by
      conv_lhs => rw [hq_succ]
      rw [pow_succ]
    have hpQ : (p : ℚ) = (m : ℚ) - (a : ℚ) := by
      have : (p : ℚ) + (a : ℚ) = (m : ℚ) := by exact_mod_cast hp_add
      linarith
    have hqQ : (q : ℚ) = (n : ℚ) - (b : ℚ) := by
      have : (q : ℚ) + (b : ℚ) = (n : ℚ) := by exact_mod_cast hq_add
      linarith
    rw [hpow_p, hpow_q, hpQ, hqQ]
    push_cast [Nat.cast_sub (le_of_lt hab_le)]
    field_simp
    ring

private theorem natCard_isSpanningRootedForest_eq_card_rootedInForest {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N)) :
    Nat.card {F : SimpleGraph (Fin N) // IsSpanningRootedForest G W F} =
      (Finset.univ.filter fun f : Fin N → Fin N =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card := by
  let _ : DecidablePred fun E : Finset (Sym2 (Fin N)) =>
      IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) :=
    Classical.decPred _
  let S := G.edgeFinset.powerset.filter fun E : Finset (Sym2 (Fin N)) =>
    IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))
  have hundir := kirchhoff_chaiken_undirected_rootedForest G (fun _ => (1 : ℤ)) W
  have hdir := chaiken_principal_minor_inForest
    (Matrix.of fun i j => if G.Adj i j then (1 : ℤ) else 0) W
  have hforest_card :
      (Finset.univ.filter fun f : Fin N → Fin N =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card = S.card := by
    apply Nat.cast_injective (R := ℤ)
    have hlhs := sum_forestArcWeight_indicator (R := ℤ) G W
    have hrhs : (∑ E ∈ S, ∏ _e ∈ E, (1 : ℤ)) = (S.card : ℤ) := by
      simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hlhs, ← hdir, hundir, hrhs]
  have hcardS : S.card = Nat.card {E : Finset (Sym2 (Fin N)) // E ∈ S} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hforest_card, hcardS]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun E : {E // E ∈ S} =>
      ⟨SimpleGraph.fromEdgeSet (E.val : Set (Sym2 (Fin N))),
        (Finset.mem_filter.mp E.property).right⟩) ⟨?_, ?_⟩)).symm
  · intro E₁ E₂ heq
    have hG_eq := Subtype.mk.inj heq
    have hE_eq : ∀ E : {E // E ∈ S},
        (SimpleGraph.fromEdgeSet (E.val : Set (Sym2 (Fin N)))).edgeSet =
          (E.val : Set (Sym2 (Fin N))) := by
      intro E
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp E.property).left
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
      intro he
      exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hsub he))
    have hset_eq : (E₁.val : Set (Sym2 (Fin N))) = (E₂.val : Set (Sym2 (Fin N))) := by
      rw [← hE_eq E₁, ← hE_eq E₂, hG_eq]
    exact Subtype.ext (Finset.coe_injective hset_eq)
  · rintro ⟨F, hF⟩
    let _ : DecidableRel F.Adj := Classical.decRel F.Adj
    let E : Finset (Sym2 (Fin N)) := F.edgeFinset
    have hfrom : SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))) = F := by
      simp only [E, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    have hE_sub : E ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono hF.left (SimpleGraph.mem_edgeFinset.mp he))
    have hE_mem : E ∈ S := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hE_sub, by rwa [hfrom]⟩
    exact ⟨⟨E, hE_mem⟩, Subtype.ext hfrom⟩

private theorem isSpanningRootedForest_comap_of_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    {W : Finset V₁} {F : SimpleGraph V₁} (hF : IsSpanningRootedForest G₁ W F) :
    IsSpanningRootedForest G₂ (W.map φ.toEquiv.toEmbedding) (F.comap φ.symm) := by
  let isoF : F ≃g F.comap φ.symm :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        change F.Adj (φ.symm (φ a)) (φ.symm (φ b)) ↔ F.Adj a b
        rw [φ.symm_apply_apply, φ.symm_apply_apply] }
  refine ⟨fun u v huv => φ.symm.map_rel_iff.mp (hF.left huv),
    isoF.isAcyclic_iff.mp hF.right.left, fun v => ?_⟩
  obtain ⟨r, ⟨hrW, ⟨p⟩⟩, huniq⟩ := hF.right.right (φ.symm v)
  have hreach : (F.comap φ.symm).Reachable v (φ r) := by
    have hq : (F.comap φ.symm).Walk (φ (φ.symm v)) (φ r) := p.map isoF.toHom
    rw [φ.apply_symm_apply] at hq
    exact ⟨hq⟩
  refine ⟨φ r, ⟨Finset.mem_map.mpr ⟨r, hrW, rfl⟩, hreach⟩, ?_⟩
  rintro r' ⟨hr'W, ⟨q⟩⟩
  obtain ⟨r₀, hr₀W, rfl⟩ := Finset.mem_map.mp hr'W
  have hq' : F.Walk (φ.symm v) (φ.symm (φ r₀)) := q.map isoF.symm.toHom
  rw [φ.symm_apply_apply] at hq'
  exact congrArg φ (huniq r₀ ⟨hr₀W, ⟨hq'⟩⟩)

private theorem natCard_isSpanningRootedForest_congr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (W : Finset V₁) :
    Nat.card {F : SimpleGraph V₁ // IsSpanningRootedForest G₁ W F} =
      Nat.card {F : SimpleGraph V₂ //
        IsSpanningRootedForest G₂ (W.map φ.toEquiv.toEmbedding) F} := by
  have hW_back : (W.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = W := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have hback : φ.symm.toEquiv (φ.toEquiv y) = y := φ.symm_apply_apply y
      rw [hback] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  refine Nat.card_congr
    { toFun := fun F => ⟨F.val.comap φ.symm, isSpanningRootedForest_comap_of_iso φ F.property⟩
      invFun := fun F =>
        ⟨F.val.comap φ, by
          have h := isSpanningRootedForest_comap_of_iso φ.symm F.property
          rwa [hW_back] at h⟩
      left_inv := fun F => Subtype.ext (by
        ext u v
        simp only [SimpleGraph.comap_adj, φ.symm_apply_apply])
      right_inv := fun F => Subtype.ext (by
        ext u v
        simp only [SimpleGraph.comap_adj, φ.apply_symm_apply]) }

private def finCompleteBipartiteIso (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g finCompleteBipartite m n where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [finSumFinEquiv_apply_left, finCompleteBipartite, completeBipartiteGraph_adj,
          Sum.isLeft_inl, Sum.isRight_inl, Fin.val_castAdd, Bool.false_eq_true,
          and_false, false_and, or_self, iff_false, not_or, not_and, not_le]
        exact ⟨fun _ => j.isLt, fun _ => i.isLt⟩
      | inr j =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCompleteBipartite,
          completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, Sum.isLeft_inr,
          Sum.isRight_inl, Fin.val_castAdd, Fin.val_natAdd, Bool.false_eq_true,
          and_self, or_false, iff_true]
        exact Or.inl ⟨i.isLt, Nat.le_add_right m j.val⟩
    | inr i =>
      cases v with
      | inl j =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCompleteBipartite,
          completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, Sum.isLeft_inr,
          Sum.isRight_inl, Fin.val_castAdd, Fin.val_natAdd, Bool.false_eq_true,
          and_self, false_or, iff_true]
        exact Or.inr ⟨j.isLt, Nat.le_add_right m i.val⟩
      | inr j =>
        simp only [finSumFinEquiv_apply_right, finCompleteBipartite, completeBipartiteGraph_adj,
          Sum.isLeft_inr, Sum.isRight_inr, Fin.val_natAdd, Bool.false_eq_true,
          and_false, false_and, or_self, iff_false, not_or, not_and, not_le]
        exact ⟨fun h => absurd h (Nat.not_lt.mpr (Nat.le_add_right m i.val)),
          fun h => absurd h (Nat.not_lt.mpr (Nat.le_add_right m j.val))⟩

private theorem natCard_isSpanningRootedForest_bot {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) :
    Nat.card {F : SimpleGraph V // IsSpanningRootedForest (⊥ : SimpleGraph V) W F} =
      if W = Finset.univ then 1 else 0 := by
  have hbot_reach : ∀ {u v : V}, (⊥ : SimpleGraph V).Reachable u v ↔ u = v := by
    intro u v
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | cons h _ => exact False.elim h
    · rintro rfl
      exact SimpleGraph.Reachable.refl u
  split_ifs with hW
  · subst hW
    have huniq : Unique {F : SimpleGraph V //
        IsSpanningRootedForest (⊥ : SimpleGraph V) Finset.univ F} :=
      { default := ⟨⊥, le_rfl, SimpleGraph.isAcyclic_bot, fun v =>
          ⟨v, ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩,
            fun r hr => (hbot_reach.mp hr.right).symm⟩⟩
        uniq := fun ⟨F, hF⟩ => Subtype.ext (le_bot_iff.mp hF.left) }
    exact Nat.card_unique
  · have hnot_all : ∃ v : V, v ∉ W := by
      by_contra hall
      push Not at hall
      exact hW (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v₀, hv₀⟩ := hnot_all
    have hempty : IsEmpty {F : SimpleGraph V // IsSpanningRootedForest (⊥ : SimpleGraph V) W F} :=
      ⟨fun ⟨F, hF⟩ => by
        have hFbot : F = ⊥ := le_bot_iff.mp hF.left
        obtain ⟨r, ⟨hrW, hreach⟩, _⟩ := hF.right.right v₀
        rw [hFbot, hbot_reach] at hreach
        exact hv₀ (hreach ▸ hrW)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- **Generalized Scoins `W`-rooted complete-bipartite forest formula:** for all `m, n : ℕ` and
any root set `W : Finset (Fin m ⊕ Fin n)` having `a` left roots and `b` right roots, the number of
spanning `W`-rooted forests of `completeBipartiteGraph (Fin m) (Fin n)` equals `m ^ (n - b)` if
`a = m`, `n ^ (m - a)` if `b = n`, and
`n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)` otherwise. -/
theorem scoins_card_rootedForests_completeBipartite {m n : ℕ}
    (W : Finset (Fin m ⊕ Fin n)) :
    let a := (W.filter fun v => v.isLeft).card
    let b := (W.filter fun v => v.isRight).card
    Nat.card {F : SimpleGraph (Fin m ⊕ Fin n) //
        IsSpanningRootedForest (completeBipartiteGraph (Fin m) (Fin n)) W F} =
      if a = m then m ^ (n - b)
      else if b = n then n ^ (m - a)
      else n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b) := by
  set a := (W.filter fun v => v.isLeft).card
  set b := (W.filter fun v => v.isRight).card
  have ha_le : a ≤ m := by
    have hsub : W.filter (fun v => v.isLeft) ⊆
        (Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro v hv
      rcases v with i | j
      · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · exact absurd (Finset.mem_filter.mp hv).right (by simp only [Sum.isLeft_inr,
          Bool.false_eq_true, not_false_eq_true])
    calc a ≤ ((Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩).card :=
          Finset.card_le_card hsub
      _ = m := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hb_le : b ≤ n := by
    have hsub : W.filter (fun v => v.isRight) ⊆
        (Finset.univ : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro v hv
      rcases v with i | j
      · exact absurd (Finset.mem_filter.mp hv).right (by simp only [Sum.isRight_inl,
          Bool.false_eq_true, not_false_eq_true])
      · exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    calc b ≤ ((Finset.univ : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
          Finset.card_le_card hsub
      _ = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hab_card : a + b = W.card := by
    have hdisj : Disjoint (W.filter fun v => v.isLeft) (W.filter fun v => v.isRight) := by
      rw [Finset.disjoint_filter]
      intro v _ hl hr
      cases v <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
        Bool.false_eq_true] at hl hr
    have hunion : (W.filter fun v => v.isLeft) ∪ (W.filter fun v => v.isRight) = W := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      cases v <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
        Bool.false_eq_true, and_true, and_false, or_false, false_or]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huniv_iff : W = Finset.univ ↔ a = m ∧ b = n := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← hab_card]
    omega
  by_cases hm : m = 0
  · subst hm
    have hbot : completeBipartiteGraph (Fin 0) (Fin n) = ⊥ := by
      ext u v
      cases u with
      | inl i => exact Fin.elim0 i
      | inr i =>
        cases v with
        | inl j => exact Fin.elim0 j
        | inr j =>
          simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
            Bool.false_eq_true, and_false, false_and, or_self, SimpleGraph.bot_adj]
    have ha0 : a = 0 := by omega
    rw [hbot, natCard_isSpanningRootedForest_bot]
    dsimp only
    simp only [huniv_iff, ha0, ↓reduceIte, true_and]
    split_ifs with hbn
    · rw [hbn, Nat.sub_self, pow_zero]
    · exact (zero_pow (by omega)).symm
  · by_cases hn : n = 0
    · subst hn
      have hbot : completeBipartiteGraph (Fin m) (Fin 0) = ⊥ := by
        ext u v
        cases u with
        | inl i =>
          cases v with
          | inl j =>
            simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
              Bool.false_eq_true, and_false, false_and, or_self, SimpleGraph.bot_adj]
          | inr j => exact Fin.elim0 j
        | inr i => exact Fin.elim0 i
      have hb0 : b = 0 := by omega
      rw [hbot, natCard_isSpanningRootedForest_bot]
      dsimp only
      simp only [huniv_iff, hb0, ↓reduceIte, and_true]
      split_ifs with ham
      · rw [Nat.sub_self, pow_zero]
      · exact (zero_pow (by omega)).symm
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      by_cases hW : W.Nonempty
      · set W' := W.map finSumFinEquiv.toEmbedding
        have hW' : W'.Nonempty := hW.map
        have ha' : (W'.filter fun i : Fin (m + n) => i.val < m).card = a := by
          dsimp only [W', a]
          rw [Finset.filter_map, Finset.card_map]
          congr 1
          ext v
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
          refine and_congr_right fun _ => ?_
          cases v with
          | inl i =>
            simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i.isLt, Sum.isLeft_inl]
          | inr j =>
            simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.isLeft_inr,
              Bool.false_eq_true, iff_false]
            omega
        have hb' : (W'.filter fun i : Fin (m + n) => m ≤ i.val).card = b := by
          dsimp only [W', b]
          rw [Finset.filter_map, Finset.card_map]
          congr 1
          ext v
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
          refine and_congr_right fun _ => ?_
          cases v with
          | inl i =>
            simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.isRight_inl,
              Bool.false_eq_true, iff_false]
            omega
          | inr j =>
            simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.le_add_right,
              Sum.isRight_inr]
        rw [natCard_isSpanningRootedForest_congr (finCompleteBipartiteIso m n) W]
        have hmap_eq : W.map (finCompleteBipartiteIso m n).toEquiv.toEmbedding = W' := rfl
        rw [hmap_eq, natCard_isSpanningRootedForest_eq_card_rootedInForest]
        have hfin := card_rootedInForests_finCompleteBipartite hm1 hn1 W' hW'
        dsimp only at hfin
        rw [ha', hb'] at hfin
        exact hfin
      · rw [Finset.not_nonempty_iff_eq_empty] at hW
        have ha0 : a = 0 := by simp only [a, hW, Finset.filter_empty, Finset.card_empty]
        have hb0 : b = 0 := by simp only [b, hW, Finset.filter_empty, Finset.card_empty]
        have hempty : IsEmpty {F : SimpleGraph (Fin m ⊕ Fin n) //
            IsSpanningRootedForest (completeBipartiteGraph (Fin m) (Fin n)) W F} :=
          ⟨fun ⟨_, hF⟩ => by
            obtain ⟨r, ⟨hrW, _⟩, _⟩ := hF.right.right (Sum.inl ⟨0, hm1⟩)
            exact Finset.notMem_empty r (hW ▸ hrW)⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
        dsimp only
        rw [ha0, hb0]
        have hne_m : (0 : ℕ) ≠ m := by omega
        have hne_n : (0 : ℕ) ≠ n := by omega
        simp only [hne_m, hne_n, ↓reduceIte, zero_mul, add_zero, Nat.sub_self, mul_zero]

/-- **Scoins's Complete-Bipartite Spanning-Tree Formula (1962):** for all `m, n : ℕ` with
`1 ≤ m + n`, `completeBipartiteGraph (Fin m) (Fin n)` has exactly `m ^ (n - 1) * n ^ (m - 1)`
labelled spanning trees. -/
theorem scoins_card_spanningTrees_completeBipartite (m n : ℕ) (hmn : 1 ≤ m + n) :
    Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) //
        T ≤ completeBipartiteGraph (Fin m) (Fin n) ∧ T.IsTree} =
      m ^ (n - 1) * n ^ (m - 1) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let r₀ : Fin m ⊕ Fin n :=
    if hm : 1 ≤ m then Sum.inl ⟨0, hm⟩ else Sum.inr ⟨0, by omega⟩
  have htree_iff : ∀ F : SimpleGraph (Fin m ⊕ Fin n),
      IsSpanningRootedForest G {r₀} F ↔ F ≤ G ∧ F.IsTree := by
    intro F
    simp only [IsSpanningRootedForest, SimpleGraph.isTree_iff]
    refine ⟨fun ⟨hle, hacyc, huniq⟩ => ⟨hle, ?_, hacyc⟩, fun ⟨hle, hconn, hacyc⟩ =>
      ⟨hle, hacyc, fun v => ⟨r₀, ⟨Finset.mem_singleton_self r₀, hconn v r₀⟩,
        fun r hr => Finset.mem_singleton.mp hr.left⟩⟩⟩
    have : Nonempty (Fin m ⊕ Fin n) := ⟨r₀⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨r₀, fun v => ?_⟩
    obtain ⟨r, ⟨hr_mem, hvr⟩, _⟩ := huniq v
    rw [Finset.mem_singleton.mp hr_mem] at hvr
    exact hvr.symm
  have hcard_eq : Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) // T ≤ G ∧ T.IsTree} =
      Nat.card {F : SimpleGraph (Fin m ⊕ Fin n) // IsSpanningRootedForest G {r₀} F} :=
    Nat.card_congr
      { toFun := fun T => ⟨T.val, (htree_iff T.val).mpr T.property⟩
        invFun := fun F => ⟨F.val, (htree_iff F.val).mp F.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_eq]
  have hscoins := scoins_card_rootedForests_completeBipartite (m := m) (n := n) {r₀}
  dsimp only at hscoins
  rw [hscoins]
  by_cases hm : 1 ≤ m
  · have hr₀ : r₀ = Sum.inl ⟨0, hm⟩ := dite_eq_left hm
    have ha1 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isLeft).card = 1 := by
      rw [hr₀, Finset.filter_singleton, Sum.isLeft_inl, ite_eq_left rfl, Finset.card_singleton]
    have hb0 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isRight).card = 0 := by
      rw [hr₀, Finset.filter_singleton, Sum.isRight_inl, ite_eq_right Bool.false_ne_true,
        Finset.card_empty]
    rw [ha1, hb0]
    split_ifs with h1m h0n
    · subst h1m
      simp only [Nat.sub_zero, one_pow, Nat.sub_self, pow_zero, mul_one]
    · subst h0n
      simp only [Nat.zero_sub, pow_zero, one_mul]
    · have hm_pow : n ^ (m - 1 - 1) * n = n ^ (m - 1) := by
        rw [← pow_succ, show m - 1 - 1 + 1 = m - 1 by omega]
      calc n ^ (m - 1 - 1) * m ^ (n - 0 - 1) * (1 * n + 0 * m - 1 * 0)
          = m ^ (n - 1) * (n ^ (m - 1 - 1) * n) := by
            simp only [Nat.sub_zero, one_mul, zero_mul, add_zero, mul_zero]
            ring
        _ = m ^ (n - 1) * n ^ (m - 1) := by rw [hm_pow]
  · have hm0 : m = 0 := by omega
    have hr₀ : r₀ = Sum.inr ⟨0, by omega⟩ := dite_eq_right hm
    have ha0 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isLeft).card = 0 := by
      rw [hr₀, Finset.filter_singleton, Sum.isLeft_inr, ite_eq_right Bool.false_ne_true,
        Finset.card_empty]
    have hb1 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isRight).card = 1 := by
      rw [hr₀, Finset.filter_singleton, Sum.isRight_inr, ite_eq_left rfl, Finset.card_singleton]
    rw [ha0, hb1, hm0]
    simp only [↓reduceIte, Nat.zero_sub, pow_zero, mul_one]

/-! ### 3. Prüfer's (1918) constructive bijection & Cayley's multinomial / vertex-weight laws -/

/-- Recursive Prüfer edge-set decoder on a live vertex set `alive : Finset (Fin (n + 2))` and code
suffix `List (Fin (n + 2))`: repeatedly joins the smallest element of `alive` absent from
`p :: rest` to `p`, finishing with the single edge between the last two live vertices. -/
@[expose] def pruferDecodeEdges {n : ℕ} (alive : Finset (Fin (n + 2))) :
    List (Fin (n + 2)) → Finset (Sym2 (Fin (n + 2)))
  | [] =>
    if h : alive.Nonempty then {s(alive.min' h, alive.max' h)} else ∅
  | p :: rest =>
    let leaves := alive.filter fun v => v ∉ p :: rest
    if h : leaves.Nonempty then
      insert s(leaves.min' h, p) (pruferDecodeEdges (alive.erase (leaves.min' h)) rest)
    else ∅

/-- Computable Prüfer decoder mapping a code `c : Fin n → Fin (n + 2)` to a simple graph on
`Fin (n + 2)`. -/
@[expose] def pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) : SimpleGraph (Fin (n + 2)) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges Finset.univ (List.ofFn c)
  symm := ⟨fun _ _ h => ⟨h.left.symm, by simpa only [Sym2.eq_swap] using h.right⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `pruferDecode n c`. -/
instance instDecidableRelPruferDecodeAdj (n : ℕ) (c : Fin n → Fin (n + 2)) :
    DecidableRel (pruferDecode n c).Adj :=
  fun u w => inferInstanceAs
    (Decidable (u ≠ w ∧ s(u, w) ∈ pruferDecodeEdges Finset.univ (List.ofFn c)))

/-- Computable Prüfer encoder on a decidable adjacency relation on `Fin (n + 2)`: iteratively
deletes the minimum-label degree-`1` live vertex and records its unique live neighbor. -/
@[expose] def pruferEncodeList {n : ℕ} (adj : Fin (n + 2) → Fin (n + 2) → Bool) :
    ℕ → Finset (Fin (n + 2)) → List (Fin (n + 2))
  | 0, _ => []
  | k + 1, alive =>
    let deg1 := alive.filter fun v => (alive.filter fun w => adj v w = true).card = 1
    if h1 : deg1.Nonempty then
      let leaf := deg1.min' h1
      let nbrs := alive.filter fun w => adj leaf w = true
      if h2 : nbrs.Nonempty then
        nbrs.min' h2 :: pruferEncodeList adj k (alive.erase leaf)
      else []
    else []

/-- Computable Prüfer code `Fin n → Fin (n + 2)` of a decidable graph on `Fin (n + 2)`. -/
@[expose] def pruferEncode (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (j : Fin n) : Fin (n + 2) :=
  (pruferEncodeList (fun u w => decide (G.Adj u w)) n Finset.univ).getD j.val 0

/-! #### Private helpers for Prüfer's constructive bijection -/

private def IsTreeOn {N : ℕ} (alive : Finset (Fin N)) (H : SimpleGraph (Fin N)) : Prop :=
  (∀ u w : Fin N, H.Adj u w → u ∈ alive ∧ w ∈ alive) ∧
    alive.Nonempty ∧
    (∀ u ∈ alive, ∀ w ∈ alive, H.Reachable u w) ∧
    H.IsAcyclic

private theorem isTreeOn_univ_iff {n : ℕ} (H : SimpleGraph (Fin (n + 2))) :
    IsTreeOn Finset.univ H ↔ H.IsTree := by
  simp only [IsTreeOn, Finset.mem_univ, and_self, implies_true, forall_true_left, true_and,
    SimpleGraph.isTree_iff]
  have hn : Finset.univ (α := Fin (n + 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have : Nonempty (Fin (n + 2)) := ⟨0⟩
  exact ⟨fun ⟨_, hreach, hacyc⟩ => ⟨⟨fun u w => hreach u w⟩, hacyc⟩,
    fun ⟨hconn, hacyc⟩ => ⟨hn, fun u w => hconn u w, hacyc⟩⟩

private theorem pruferEncodeList_congr_alive {n : ℕ}
    {adj₁ adj₂ : Fin (n + 2) → Fin (n + 2) → Bool} :
    ∀ (k : ℕ) (alive : Finset (Fin (n + 2))),
      (∀ u ∈ alive, ∀ w ∈ alive, adj₁ u w = adj₂ u w) →
      pruferEncodeList adj₁ k alive = pruferEncodeList adj₂ k alive
  | 0, _, _ => rfl
  | k + 1, alive, h => by
    have hdeg1 : (alive.filter fun v => (alive.filter fun w => adj₁ v w = true).card = 1) =
        alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1 := by
      refine Finset.filter_congr fun v hv => ?_
      have hnbr : (alive.filter fun w => adj₁ v w = true) =
          alive.filter fun w => adj₂ v w = true :=
        Finset.filter_congr fun w hw => by rw [h v hv w hw]
      rw [hnbr]
    dsimp only [pruferEncodeList]
    by_cases h1 : (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).Nonempty
    · have h1' : (alive.filter fun v =>
          (alive.filter fun w => adj₁ v w = true).card = 1).Nonempty := hdeg1 ▸ h1
      rw [dite_eq_left h1', dite_eq_left h1]
      have hleaf : (alive.filter fun v =>
          (alive.filter fun w => adj₁ v w = true).card = 1).min' h1' =
          (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).min' h1 := by
        congr 1
      set leaf₂ :=
        (alive.filter fun v => (alive.filter fun w => adj₂ v w = true).card = 1).min' h1
      have hleaf_mem : leaf₂ ∈ alive :=
        (Finset.mem_filter.mp (Finset.min'_mem _ h1)).left
      have hnbrs : (alive.filter fun w => adj₁ leaf₂ w = true) =
          alive.filter fun w => adj₂ leaf₂ w = true :=
        Finset.filter_congr fun w hw => by rw [h leaf₂ hleaf_mem w hw]
      simp only [hleaf, hnbrs]
      split_ifs with h2
      · congr 1
        exact pruferEncodeList_congr_alive k (alive.erase leaf₂) fun u hu w hw =>
          h u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
      · rfl
    · have h1' : ¬ (alive.filter fun v =>
          (alive.filter fun w => adj₁ v w = true).card = 1).Nonempty := hdeg1 ▸ h1
      rw [dite_eq_right h1', dite_eq_right h1]

private theorem isTreeOn_add_leaf {N : ℕ} {alive : Finset (Fin N)} {leaf p : Fin N}
    {H₀ : SimpleGraph (Fin N)} (hleaf : leaf ∈ alive) (hp : p ∈ alive.erase leaf)
    (hH₀ : IsTreeOn (alive.erase leaf) H₀) :
    IsTreeOn alive (H₀ ⊔ SimpleGraph.edge leaf p) := by
  have hp_ne : p ≠ leaf := (Finset.mem_erase.mp hp).left
  have hp_alive : p ∈ alive := (Finset.mem_erase.mp hp).right
  have hnadj_leaf : ∀ w : Fin N, ¬ H₀.Adj leaf w :=
    fun w hw => (Finset.mem_erase.mp (hH₀.left leaf w hw).left).left rfl
  have hnreach : ¬ H₀.Reachable leaf p := by
    rintro ⟨walk⟩
    cases walk with
    | nil => exact hp_ne rfl
    | cons hadj _ => exact hnadj_leaf _ hadj
  refine ⟨?_, ⟨leaf, hleaf⟩, ?_, hH₀.right.right.right.sup_edge_of_not_reachable hnreach⟩
  · intro u w huw
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at huw
    rcases huw with huw₀ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact ⟨Finset.mem_of_mem_erase (hH₀.left u w huw₀).left,
        Finset.mem_of_mem_erase (hH₀.left u w huw₀).right⟩
    · exact ⟨hleaf, hp_alive⟩
    · exact ⟨hp_alive, hleaf⟩
  · intro u hu w hw
    have hreach_p : ∀ x ∈ alive, (H₀ ⊔ SimpleGraph.edge leaf p).Reachable x p := by
      intro x hx
      by_cases hxl : x = leaf
      · subst hxl
        have hadj_xp : (H₀ ⊔ SimpleGraph.edge x p).Adj x p := by
          rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hp_ne.symm⟩
        exact hadj_xp.reachable
      · exact (hH₀.right.right.left x (Finset.mem_erase.mpr ⟨hxl, hx⟩) p hp).mono le_sup_left
    exact (hreach_p u hu).trans (hreach_p w hw).symm

private theorem finset_card_two_eq_pair_min_max {α : Type*} [LinearOrder α] (s : Finset α)
    (hs : s.card = 2) :
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    s.min' hne < s.max' hne ∧ s = {s.min' hne, s.max' hne} := by
  intro hne
  have hlt : s.min' hne < s.max' hne := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    rcases lt_trichotomy u v with h1 | h1 | h1
    · exact lt_of_le_of_lt (Finset.min'_le s u hu) (lt_of_lt_of_le h1 (Finset.le_max' s v hv))
    · exact absurd h1 huv
    · exact lt_of_le_of_lt (Finset.min'_le s v hv) (lt_of_lt_of_le h1 (Finset.le_max' s u hu))
  refine ⟨hlt, symm ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact Finset.min'_mem s hne
    · rw [Finset.mem_singleton.mp hxb]
      exact Finset.max'_mem s hne
  · rw [Finset.card_pair hlt.ne, hs]

private theorem decide_sup_edge_eq_on_erase {N : ℕ} {H H₀ : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] [DecidableRel H₀.Adj] {alive : Finset (Fin N)} {leaf p : Fin N}
    (hH : H = H₀ ⊔ SimpleGraph.edge leaf p) :
    ∀ u ∈ alive.erase leaf, ∀ w ∈ alive.erase leaf,
      decide (H.Adj u w) = decide (H₀.Adj u w) := by
  intro u hu w hw
  have hul : u ≠ leaf := (Finset.mem_erase.mp hu).left
  have hwl : w ≠ leaf := (Finset.mem_erase.mp hw).left
  apply Bool.decide_congr
  simp only [hH, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact ⟨fun h => h.elim id fun ⟨h1, _⟩ =>
    h1.elim (fun hx => absurd hx.left hul) (fun hx => absurd hx.right hwl), Or.inl⟩

private theorem pruferDecodeEdges_spec {n : ℕ} :
    ∀ (L : List (Fin (n + 2))) (alive : Finset (Fin (n + 2))),
      alive.card = L.length + 2 → (∀ x ∈ L, x ∈ alive) →
      let H := SimpleGraph.fromEdgeSet
        (pruferDecodeEdges alive L : Set (Sym2 (Fin (n + 2))))
      letI : DecidableRel H.Adj := Classical.decRel H.Adj
      IsTreeOn alive H ∧
        (∀ v : Fin (n + 2), H.degree v = if v ∈ alive then L.count v + 1 else 0) ∧
        pruferEncodeList (fun u w => decide (H.Adj u w)) L.length alive = L
  | [], alive, hcard, _ => by
    have hne : alive.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hab_lt, halive_pair⟩ := finset_card_two_eq_pair_min_max alive (by omega)
    set a := alive.min' hne
    set b := alive.max' hne
    have hdec_nil : pruferDecodeEdges alive [] = {s(a, b)} := by
      dsimp only [pruferDecodeEdges]
      rw [dite_eq_left hne]
    set H := SimpleGraph.fromEdgeSet
      (pruferDecodeEdges alive [] : Set (Sym2 (Fin (n + 2))))
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    have hH_eq : H = ⊥ ⊔ SimpleGraph.edge a b := by
      ext u w
      simp only [H, hdec_nil, Finset.coe_singleton, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, SimpleGraph.sup_adj, SimpleGraph.bot_adj,
        SimpleGraph.edge_adj, false_or]
    have htree : IsTreeOn alive H := by
      rw [hH_eq, halive_pair]
      have hH₀ : IsTreeOn (({a, b} : Finset (Fin (n + 2))).erase a)
          (⊥ : SimpleGraph (Fin (n + 2))) := by
        rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab_lt.ne)]
        refine ⟨fun _ _ h => False.elim h, Finset.singleton_nonempty b, ?_,
          SimpleGraph.isAcyclic_bot⟩
        intro u hu w hw
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
      exact isTreeOn_add_leaf (Finset.mem_insert_self a {b})
        (Finset.mem_erase.mpr
          ⟨hab_lt.ne.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
        hH₀
    refine ⟨htree, fun v => ?_, rfl⟩
    by_cases hv : v ∈ alive
    · rw [ite_eq_left hv, List.count_nil, zero_add]
      rw [halive_pair] at hv
      rcases Finset.mem_insert.mp hv with rfl | hvb
      · have hnb : H.neighborFinset a = {b} := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, hH_eq, SimpleGraph.sup_adj,
            SimpleGraph.bot_adj, SimpleGraph.edge_adj, false_or, Finset.mem_singleton]
          exact ⟨fun ⟨h, _⟩ => h.elim (fun h1 => h1.right)
              (fun h2 => absurd h2.left hab_lt.ne),
            fun h => by subst h; exact ⟨Or.inl ⟨trivial, rfl⟩, hab_lt.ne⟩⟩
        rw [SimpleGraph.degree, hnb, Finset.card_singleton]
      · rw [Finset.mem_singleton.mp hvb]
        have hna : H.neighborFinset b = {a} := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, hH_eq, SimpleGraph.sup_adj,
            SimpleGraph.bot_adj, SimpleGraph.edge_adj, false_or, Finset.mem_singleton]
          exact ⟨fun ⟨h, _⟩ => h.elim (fun h1 => absurd h1.left hab_lt.ne')
              (fun h2 => h2.right),
            fun h => by subst h; exact ⟨Or.inr ⟨trivial, rfl⟩, hab_lt.ne'⟩⟩
        rw [SimpleGraph.degree, hna, Finset.card_singleton]
    · rw [ite_eq_right hv]
      have hnb : H.neighborFinset v = ∅ := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact fun h => hv (htree.left v x h).left
      rw [SimpleGraph.degree, hnb, Finset.card_empty]
  | p :: rest, alive, hcard, hmem => by
    let leaves := alive.filter fun v => v ∉ p :: rest
    have hlt_card : (p :: rest).toFinset.card < alive.card := by
      have hle := List.toFinset_card_le (p :: rest)
      simp only [List.length_cons] at hcard hle
      omega
    have hleaves_ne : leaves.Nonempty := by
      obtain ⟨v, hv_alive, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      exact ⟨v, Finset.mem_filter.mpr ⟨hv_alive, List.mem_toFinset.not.mp hv_not⟩⟩
    set leaf := leaves.min' hleaves_ne
    have hleaf_mem := Finset.mem_filter.mp (Finset.min'_mem leaves hleaves_ne)
    have hleaf_not : leaf ∉ p :: rest := hleaf_mem.right
    have hp_ne : leaf ≠ p := fun heq => hleaf_not (heq ▸ List.mem_cons_self)
    have hp_alive : p ∈ alive := hmem p List.mem_cons_self
    have hcard' : (alive.erase leaf).card = rest.length + 2 := by
      rw [Finset.card_erase_of_mem hleaf_mem.left]
      simp only [List.length_cons] at hcard
      omega
    have hmem' : ∀ x ∈ rest, x ∈ alive.erase leaf := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, hmem x (List.mem_cons_of_mem p hx)⟩
      exact hleaf_not (heq.symm ▸ List.mem_cons_of_mem p hx)
    obtain ⟨htree₀, hdeg₀, henc₀⟩ := pruferDecodeEdges_spec rest (alive.erase leaf) hcard' hmem'
    set H₀ := SimpleGraph.fromEdgeSet
      (pruferDecodeEdges (alive.erase leaf) rest : Set (Sym2 (Fin (n + 2))))
    set H := SimpleGraph.fromEdgeSet
      (pruferDecodeEdges alive (p :: rest) : Set (Sym2 (Fin (n + 2))))
    let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    have hdec_step : pruferDecodeEdges alive (p :: rest) =
        insert s(leaf, p) (pruferDecodeEdges (alive.erase leaf) rest) := by
      change (if h : leaves.Nonempty then
        insert s(leaves.min' h, p) (pruferDecodeEdges (alive.erase (leaves.min' h)) rest)
        else ∅) = _
      rw [dite_eq_left hleaves_ne]
    have hH_eq : H = H₀ ⊔ SimpleGraph.edge leaf p := by
      ext u w
      simp only [H, H₀, hdec_step, Finset.coe_insert, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Finset.mem_coe, Sym2.eq_iff, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      tauto
    have htree : IsTreeOn alive H := by
      rw [hH_eq]
      exact isTreeOn_add_leaf hleaf_mem.left (Finset.mem_erase.mpr ⟨hp_ne.symm, hp_alive⟩) htree₀
    have hnadj₀_leaf : ∀ w : Fin (n + 2), ¬ H₀.Adj leaf w :=
      fun w hw => (Finset.mem_erase.mp (htree₀.left leaf w hw).left).left rfl
    have hdeg : ∀ v : Fin (n + 2),
        H.degree v = if v ∈ alive then (p :: rest).count v + 1 else 0 := by
      intro v
      by_cases hv : v ∈ alive
      · rw [ite_eq_left hv]
        by_cases hvl : v = leaf
        · subst hvl
          have hcnt0 : (p :: rest).count leaf = 0 := List.count_eq_zero.mpr hleaf_not
          rw [hcnt0, zero_add]
          have hnb : H.neighborFinset leaf = {p} := by
            ext x
            simp only [SimpleGraph.mem_neighborFinset, hH_eq, SimpleGraph.sup_adj,
              SimpleGraph.edge_adj, Finset.mem_singleton]
            constructor
            · rintro (h0 | ⟨⟨_, hxp⟩ | ⟨hxl, _⟩, _⟩)
              · exact absurd h0 (hnadj₀_leaf x)
              · exact hxp
              · exact absurd hxl hp_ne
            · rintro rfl
              exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hp_ne⟩
          rw [SimpleGraph.degree, hnb, Finset.card_singleton]
        · have hv_er : v ∈ alive.erase leaf := Finset.mem_erase.mpr ⟨hvl, hv⟩
          by_cases hvp : v = p
          · subst hvp
            have hnb : H.neighborFinset v = insert leaf (H₀.neighborFinset v) := by
              ext x
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hH_eq,
                SimpleGraph.sup_adj, SimpleGraph.edge_adj]
              constructor
              · rintro (h0 | ⟨⟨hvx, _⟩ | ⟨_, hxl⟩, _⟩)
                · exact Or.inr h0
                · exact absurd hvx hvl
                · exact Or.inl hxl
              · rintro (rfl | h0)
                · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, hvl⟩
                · exact Or.inl h0
            have hnot_nb : leaf ∉ H₀.neighborFinset v := by
              rw [SimpleGraph.mem_neighborFinset]
              exact fun h => hnadj₀_leaf v h.symm
            rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hnot_nb]
            have hd0 : H₀.degree v = rest.count v + 1 := by
              simpa only [ite_eq_left hv_er] using hdeg₀ v
            change H₀.degree v + 1 = (v :: rest).count v + 1
            rw [hd0, List.count_cons_self]
          · have hnb : H.neighborFinset v = H₀.neighborFinset v := by
              ext x
              simp only [SimpleGraph.mem_neighborFinset, hH_eq, SimpleGraph.sup_adj,
                SimpleGraph.edge_adj]
              exact ⟨fun h => h.elim id fun ⟨h1, _⟩ =>
                h1.elim (fun hx => absurd hx.left hvl) (fun hx => absurd hx.left hvp),
                Or.inl⟩
            have hd0 : H₀.degree v = rest.count v + 1 := by
              simpa only [ite_eq_left hv_er] using hdeg₀ v
            rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree, hd0,
              List.count_cons_of_ne (Ne.symm hvp)]
      · rw [ite_eq_right hv]
        have hnb : H.neighborFinset v = ∅ := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          exact fun h => hv (htree.left v x h).left
        rw [SimpleGraph.degree, hnb, Finset.card_empty]
    have hlive_deg : ∀ v ∈ alive,
        (alive.filter fun w => decide (H.Adj v w) = true).card = H.degree v := by
      intro v _
      rw [SimpleGraph.degree]
      congr 1
      ext w
      simp only [Finset.mem_filter, decide_eq_true_eq, SimpleGraph.mem_neighborFinset,
        and_iff_right_iff_imp]
      exact fun hvw => (htree.left v w hvw).right
    have hdeg1_eq_leaves :
        (alive.filter fun v => (alive.filter fun w => decide (H.Adj v w) = true).card = 1) =
          leaves := by
      ext v
      simp only [leaves, Finset.mem_filter]
      constructor
      · rintro ⟨hv_al, h1⟩
        rw [hlive_deg v hv_al, hdeg v, ite_eq_left hv_al] at h1
        have hcnt0 : (p :: rest).count v = 0 := by omega
        exact ⟨hv_al, List.count_eq_zero.mp hcnt0⟩
      · rintro ⟨hv_al, hv_not⟩
        refine ⟨hv_al, ?_⟩
        rw [hlive_deg v hv_al, hdeg v, ite_eq_left hv_al, List.count_eq_zero.mpr hv_not]
    have hnbrs_leaf : (alive.filter fun w => decide (H.Adj leaf w) = true) = {p} := by
      ext w
      simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton, hH_eq,
        SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro ⟨_, h0 | ⟨⟨_, hwp⟩ | ⟨hlp, _⟩, _⟩⟩
        · exact absurd h0 (hnadj₀_leaf w)
        · exact hwp
        · exact absurd hlp hp_ne
      · rintro rfl
        exact ⟨hp_alive, Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hp_ne⟩⟩
    have henc : pruferEncodeList (fun u w => decide (H.Adj u w)) (rest.length + 1) alive =
        p :: rest := by
      dsimp only [pruferEncodeList]
      have h1_ne : (alive.filter fun v =>
          (alive.filter fun w => decide (H.Adj v w) = true).card = 1).Nonempty :=
        hdeg1_eq_leaves.symm ▸ hleaves_ne
      rw [dite_eq_left h1_ne]
      have hmin_eq : (alive.filter fun v =>
          (alive.filter fun w => decide (H.Adj v w) = true).card = 1).min' h1_ne = leaf := by
        dsimp only [leaf]
        congr 1
      simp only [hmin_eq, hnbrs_leaf]
      rw [dite_eq_left (Finset.singleton_nonempty p), Finset.min'_singleton]
      congr 1
      rw [pruferEncodeList_congr_alive rest.length (alive.erase leaf)
        (decide_sup_edge_eq_on_erase hH_eq)]
      exact henc₀
    exact ⟨htree, hdeg, henc⟩

private theorem card_edges_of_isTreeOn {n : ℕ} {alive : Finset (Fin (n + 2))}
    {H : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj] (hH : IsTreeOn alive H) :
    H.edgeFinset.card + 1 = alive.card := by
  obtain ⟨r, hr⟩ := hH.right.left
  have hex_path : ∀ v : {v : Fin (n + 2) // v ∈ alive.erase r},
      ∃ p : H.Walk v.val r, p.IsPath :=
    fun v => (hH.right.right.left v.val (Finset.mem_of_mem_erase v.property) r hr).exists_isPath
  choose path hpath using hex_path
  have hnot_nil : ∀ v : {v : Fin (n + 2) // v ∈ alive.erase r}, ¬ (path v).Nil :=
    fun v => SimpleGraph.Walk.not_nil_of_ne (Finset.mem_erase.mp v.property).left
  have h_orient : ∀ {x y : Fin (n + 2)}, x ∈ alive → H.Adj x y →
      ∀ (px : H.Walk x r), px.IsPath → y ∈ px.support →
        ∃ vx ∈ (alive.erase r).attach, s(vx.val, (path vx).snd) = s(x, y) := by
    intro x y hx_al hxy px hpx hy_supp
    have hxr : x ≠ r := by
      rintro rfl
      have hnil : px = SimpleGraph.Walk.nil :=
        Subtype.mk.inj (hH.right.right.right.subsingleton_path x x |>.elim
          ⟨px, hpx⟩ ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩)
      rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hy_supp
      exact hxy.ne hy_supp.symm
    let vx : {v // v ∈ alive.erase r} := ⟨x, Finset.mem_erase.mpr ⟨hxr, hx_al⟩⟩
    have hpx_eq : path vx = px :=
      Subtype.mk.inj (hH.right.right.right.subsingleton_path x r |>.elim
        ⟨path vx, hpath vx⟩ ⟨px, hpx⟩)
    have hy_snd : y = (path vx).snd :=
      hH.right.right.right.eq_snd_of_adj_start (hpath vx) hxy (hpx_eq.symm ▸ hy_supp)
    exact ⟨vx, Finset.mem_attach _ vx, by rw [hy_snd]⟩
  have hbij : (alive.erase r).attach.card = H.edgeFinset.card := by
    refine Finset.card_nbij
      (fun v : {v : Fin (n + 2) // v ∈ alive.erase r} => s(v.val, (path v).snd)) ?_ ?_ ?_
    · intro v _
      exact SimpleGraph.mem_edgeFinset.mpr ((path v).adj_snd (hnot_nil v))
    · intro v₁ _ v₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have htail_eq : path v₂ = (path v₁).tail.copy h2 rfl :=
          Subtype.mk.inj (hH.right.right.right.subsingleton_path v₂.val r |>.elim
            ⟨path v₂, hpath v₂⟩
            ⟨(path v₁).tail.copy h2 rfl,
              (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath v₁).tail⟩)
        have hlen₁ := SimpleGraph.Walk.length_tail_add_one (hnot_nil v₁)
        have hlen₂ := SimpleGraph.Walk.length_tail_add_one (hnot_nil v₂)
        have hv₁_eq : (path v₁) = (path v₂).tail.copy h1.symm rfl :=
          Subtype.mk.inj (hH.right.right.right.subsingleton_path v₁.val r |>.elim
            ⟨path v₁, hpath v₁⟩
            ⟨(path v₂).tail.copy h1.symm rfl,
              (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hpath v₂).tail⟩)
        have hl1 : (path v₂).length = (path v₁).tail.length := by
          rw [htail_eq, SimpleGraph.Walk.length_copy]
        have hl2 : (path v₁).length = (path v₂).tail.length := by
          rw [hv₁_eq, SimpleGraph.Walk.length_copy]
        omega
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u w =>
        change H.Adj u w at he
        obtain ⟨hu_al, hw_al⟩ := hH.left u w he
        obtain ⟨pu, hpu⟩ := (hH.right.right.left u hu_al r hr).exists_isPath
        obtain ⟨pw, hpw⟩ := (hH.right.right.left w hw_al r hr).exists_isPath
        by_cases hw_supp : w ∈ pu.support
        · obtain ⟨vu, hvu, heq_u⟩ := h_orient hu_al he pu hpu hw_supp
          exact ⟨vu, Finset.mem_coe.mpr hvu, heq_u⟩
        · have hu_supp : u ∈ pw.support := by
            by_contra hu_not
            have hcat : (SimpleGraph.Walk.cons he pw).IsPath :=
              (SimpleGraph.Walk.cons_isPath_iff he pw).mpr ⟨hpw, hu_not⟩
            have hpu_eq : pu = SimpleGraph.Walk.cons he pw :=
              Subtype.mk.inj (hH.right.right.right.subsingleton_path u r |>.elim
                ⟨pu, hpu⟩ ⟨SimpleGraph.Walk.cons he pw, hcat⟩)
            exact hw_supp (hpu_eq ▸ List.mem_cons_of_mem u pw.start_mem_support)
          obtain ⟨vw, hvw, heq_w⟩ := h_orient hw_al he.symm pw hpw hu_supp
          exact ⟨vw, Finset.mem_coe.mpr hvw, heq_w.trans (Sym2.eq_swap)⟩
  rw [Finset.card_attach] at hbij
  rw [← hbij, Finset.card_erase_of_mem hr, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr⟩)]

private theorem isTreeOn_erase_leaf {n : ℕ} {alive : Finset (Fin (n + 2))}
    {H : SimpleGraph (Fin (n + 2))} [DecidableRel H.Adj]
    (hH : IsTreeOn alive H) {leaf p : Fin (n + 2)} (_hleaf : leaf ∈ alive) (hp : p ∈ alive)
    (hdeg1 : H.degree leaf = 1) (hadj_lp : H.Adj leaf p) :
    let H₀ := H.deleteEdges {s(leaf, p)}
    IsTreeOn (alive.erase leaf) H₀ ∧ H = H₀ ⊔ SimpleGraph.edge leaf p := by
  have hp_ne : leaf ≠ p := hadj_lp.ne
  have huniq_nbr : ∀ w : Fin (n + 2), H.Adj leaf w ↔ w = p := by
    have hcard1 : (H.neighborFinset leaf).card = 1 := hdeg1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ H.neighborFinset leaf := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj_lp
    rw [hu_eq, Finset.mem_singleton] at hp_mem
    subst hp_mem
    intro w
    rw [← SimpleGraph.mem_neighborFinset, hu_eq, Finset.mem_singleton]
  set H₀ := H.deleteEdges ({s(leaf, p)} : Set (Sym2 (Fin (n + 2))))
  have hH_decomp : H = H₀ ⊔ SimpleGraph.edge leaf p := by
    ext u w
    simp only [H₀, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj, Sym2.eq_iff]
    constructor
    · intro h
      by_cases heq : (u = leaf ∧ w = p) ∨ (u = p ∧ w = leaf)
      · exact Or.inr ⟨heq, h.ne⟩
      · exact Or.inl ⟨h, heq⟩
    · rintro (⟨h, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact h
      · exact hadj_lp
      · exact hadj_lp.symm
  refine ⟨⟨?_, ⟨p, Finset.mem_erase.mpr ⟨hp_ne.symm, hp⟩⟩, ?_,
      hH.right.right.right.anti (SimpleGraph.deleteEdges_le _)⟩,
    hH_decomp⟩
  · intro u w huw
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huw
    obtain ⟨hu_al, hw_al⟩ := hH.left u w huw.left
    have hul : u ≠ leaf := by
      rintro rfl
      exact huw.right (Or.inl ⟨rfl, (huniq_nbr w).mp huw.left⟩)
    have hwl : w ≠ leaf := by
      rintro rfl
      exact huw.right (Or.inr ⟨(huniq_nbr u).mp huw.left.symm, rfl⟩)
    exact ⟨Finset.mem_erase.mpr ⟨hul, hu_al⟩, Finset.mem_erase.mpr ⟨hwl, hw_al⟩⟩
  · intro u hu w hw
    obtain ⟨hul, hu_al⟩ := Finset.mem_erase.mp hu
    obtain ⟨hwl, hw_al⟩ := Finset.mem_erase.mp hw
    obtain ⟨q, hq_path⟩ := (hH.right.right.left u hu_al w hw_al).exists_isPath
    have hleaf_not_supp : leaf ∉ q.support := by
      -- Prove for any path `r : H.Walk a b` with `a ≠ leaf` and `b ≠ leaf` that `leaf ∉ r.support`
      have hno_int : ∀ {a b : Fin (n + 2)} (r : H.Walk a b),
          r.IsPath → a ≠ leaf → b ≠ leaf → leaf ∉ r.support := by
        intro a b r
        induction r with
        | nil =>
          intro _ ha _ hmem
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact ha hmem.symm
        | @cons x y z hxy tail ih =>
          intro hr ha hb hmem
          rw [SimpleGraph.Walk.cons_isPath_iff] at hr
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem_tail
          · exact ha rfl
          · by_cases hyl : y = leaf
            · subst hyl
              cases tail with
              | nil => exact hb rfl
              | @cons _ t _ hyt rest_w =>
                have hx_eq_p : x = p := (huniq_nbr x).mp hxy.symm
                have ht_eq_p : t = p := (huniq_nbr t).mp hyt
                have hxt : t = x := ht_eq_p.trans hx_eq_p.symm
                subst hxt
                exact hr.right (List.mem_cons_of_mem y rest_w.start_mem_support)
            · exact ih hr.left hyl hb hmem_tail
      exact hno_int q hq_path hul hwl
    have hedges_H₀ : ∀ e ∈ q.edges, e ∈ H₀.edgeSet := by
      intro e he
      have heH : e ∈ H.edgeSet := q.edges_subset_edgeSet he
      simp only [H₀, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨heH, fun heq => hleaf_not_supp ?_⟩
      exact q.fst_mem_support_of_mem_edges (heq ▸ he)
    exact (q.transfer H₀ hedges_H₀).reachable

private theorem pruferEncode_decode_tree_roundtrip {n : ℕ} :
    ∀ (k : ℕ) (alive : Finset (Fin (n + 2))) (H : SimpleGraph (Fin (n + 2)))
      [DecidableRel H.Adj],
      alive.card = k + 2 → IsTreeOn alive H →
      let L := pruferEncodeList (fun u w => decide (H.Adj u w)) k alive
      L.length = k ∧ (∀ x ∈ L, x ∈ alive) ∧
        SimpleGraph.fromEdgeSet (pruferDecodeEdges alive L : Set (Sym2 (Fin (n + 2)))) = H
  | 0, alive, H, _, hcard, hH => by
    have hne : alive.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hab_lt, halive_pair⟩ := finset_card_two_eq_pair_min_max alive (by omega)
    set a := alive.min' hne
    set b := alive.max' hne
    have hadj_ab : H.Adj a b := by
      obtain ⟨walk⟩ :=
        hH.right.right.left a (Finset.min'_mem alive hne) b (Finset.max'_mem alive hne)
      have haw : H.Adj a walk.snd := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hab_lt.ne)
      have hw_al : walk.snd ∈ alive := (hH.left a walk.snd haw).right
      rw [halive_pair] at hw_al
      rcases Finset.mem_insert.mp hw_al with hwa | hwb
      · rw [hwa] at haw
        exact absurd haw (H.loopless.irrefl a)
      · rwa [Finset.mem_singleton.mp hwb] at haw
    refine ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    dsimp only [pruferEncodeList, pruferDecodeEdges]
    rw [dite_eq_left hne]
    ext u w
    simp only [Finset.coe_singleton, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact hadj_ab
      · exact hadj_ab.symm
    · intro huw
      obtain ⟨hu_al, hw_al⟩ := hH.left u w huw
      rw [halive_pair] at hu_al hw_al
      rcases Finset.mem_insert.mp hu_al with rfl | hub <;>
        rcases Finset.mem_insert.mp hw_al with rfl | hwb
      · exact absurd huw (H.loopless.irrefl a)
      · rw [Finset.mem_singleton.mp hwb]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hab_lt.ne⟩
      · rw [Finset.mem_singleton.mp hub]
        exact ⟨Or.inr ⟨rfl, rfl⟩, hab_lt.ne'⟩
      · rw [Finset.mem_singleton.mp hub, Finset.mem_singleton.mp hwb] at huw
        exact absurd huw (H.loopless.irrefl b)
  | k + 1, alive, H, _, hcard, hH => by
    have hlive_deg : ∀ v ∈ alive,
        (alive.filter fun w => decide (H.Adj v w) = true).card = H.degree v := by
      intro v _
      rw [SimpleGraph.degree]
      congr 1
      ext w
      simp only [Finset.mem_filter, decide_eq_true_eq, SimpleGraph.mem_neighborFinset,
        and_iff_right_iff_imp]
      exact fun hvw => (hH.left v w hvw).right
    have hdeg_out : ∀ v ∉ alive, H.degree v = 0 := by
      intro v hv
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hv (hH.left v w hw).left
    have hdeg_pos : ∀ v ∈ alive, 1 ≤ H.degree v := by
      intro v hv
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < alive.card)
      obtain ⟨u, hu, huv⟩ : ∃ u ∈ alive, v ≠ u := by
        by_cases hvx : v = x
        · exact ⟨y, hy, hvx ▸ hxy⟩
        · exact ⟨x, hx, hvx⟩
      obtain ⟨walk⟩ := hH.right.right.left v hv u hu
      have hvw : H.Adj v walk.snd := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv)
      refine Finset.card_pos.mpr ⟨walk.snd, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hvw
    have hsum_deg : ∑ v ∈ alive, H.degree v = 2 * (k + 2) := by
      have htot := H.sum_degrees_eq_twice_card_edges
      have hedges := card_edges_of_isTreeOn hH
      have hsub : (∑ v ∈ alive, H.degree v) = ∑ v : Fin (n + 2), H.degree v :=
        Finset.sum_subset (Finset.subset_univ alive) fun v _ hv => hdeg_out v hv
      omega
    let deg1 := alive.filter fun v => (alive.filter fun w => decide (H.Adj v w) = true).card = 1
    have hdeg1_eq : deg1 = alive.filter fun v => H.degree v = 1 :=
      Finset.filter_congr fun v hv => by rw [hlive_deg v hv]
    have hdeg1_ne : deg1.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, hdeg1_eq, Finset.filter_eq_empty_iff] at hempty
      have hge2 : ∀ v ∈ alive, 2 ≤ H.degree v := by
        intro v hv
        have h1 := hdeg_pos v hv
        have hne1 := hempty hv
        omega
      have hsum_ge : 2 * (k + 3) ≤ ∑ v ∈ alive, H.degree v := by
        calc 2 * (k + 3) = ∑ _v ∈ alive, 2 := by
              rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ alive, H.degree v := Finset.sum_le_sum hge2
      omega
    set leaf := deg1.min' hdeg1_ne
    have hleaf_deg1_mem := Finset.mem_filter.mp (Finset.min'_mem deg1 hdeg1_ne)
    have hleaf_alive : leaf ∈ alive := hleaf_deg1_mem.left
    have hleaf_deg : H.degree leaf = 1 := by
      rw [← hlive_deg leaf hleaf_alive]
      exact hleaf_deg1_mem.right
    let nbrs := alive.filter fun w => decide (H.Adj leaf w) = true
    have hnbrs_card : nbrs.card = 1 := hleaf_deg1_mem.right
    have hnbrs_ne : nbrs.Nonempty := Finset.card_pos.mp (by omega)
    set p := nbrs.min' hnbrs_ne
    have hp_mem := Finset.mem_filter.mp (Finset.min'_mem nbrs hnbrs_ne)
    have hp_alive : p ∈ alive := hp_mem.left
    have hadj_lp : H.Adj leaf p := of_decide_eq_true hp_mem.right
    obtain ⟨hH₀_tree, hH_decomp⟩ :=
      isTreeOn_erase_leaf hH hleaf_alive hp_alive hleaf_deg hadj_lp
    set H₀ := H.deleteEdges ({s(leaf, p)} : Set (Sym2 (Fin (n + 2))))
    let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
    have hcard₀ : (alive.erase leaf).card = k + 2 := by
      rw [Finset.card_erase_of_mem hleaf_alive]
      omega
    obtain ⟨hlen₀, hmem₀, hdec₀⟩ :=
      pruferEncode_decode_tree_roundtrip k (alive.erase leaf) H₀ hcard₀ hH₀_tree
    set rest := pruferEncodeList (fun u w => decide (H₀.Adj u w)) k (alive.erase leaf)
    have henc_step : pruferEncodeList (fun u w => decide (H.Adj u w)) (k + 1) alive =
        p :: rest := by
      change (if h1 : deg1.Nonempty then
        let lf := deg1.min' h1
        let nb := alive.filter fun w => decide (H.Adj lf w) = true
        if h2 : nb.Nonempty then
          nb.min' h2 :: pruferEncodeList (fun u w => decide (H.Adj u w)) k (alive.erase lf)
        else []
      else []) = p :: rest
      rw [dite_eq_left hdeg1_ne]
      dsimp only
      change (if h2 : nbrs.Nonempty then
        nbrs.min' h2 :: pruferEncodeList (fun u w => decide (H.Adj u w)) k (alive.erase leaf)
      else []) = p :: rest
      rw [dite_eq_left hnbrs_ne]
      congr 1
      exact pruferEncodeList_congr_alive k (alive.erase leaf)
        (decide_sup_edge_eq_on_erase hH_decomp)
    rw [henc_step]
    have hlen_cons : (p :: rest).length = k + 1 := by simp only [List.length_cons, hlen₀]
    have hmem_cons : ∀ x ∈ p :: rest, x ∈ alive := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hp_alive
      · exact Finset.mem_of_mem_erase (hmem₀ x hxr)
    obtain ⟨_, hdeg_spec₀, _⟩ := pruferDecodeEdges_spec rest (alive.erase leaf)
      (by rw [hcard₀, hlen₀]) hmem₀
    have hdeg_H : ∀ v ∈ alive, H.degree v = (p :: rest).count v + 1 := by
      intro v hv
      by_cases hvl : v = leaf
      · subst hvl
        have hnot_p : leaf ≠ p := hadj_lp.ne
        have hnot_rest : leaf ∉ rest := fun hr => (Finset.mem_erase.mp (hmem₀ leaf hr)).left rfl
        have hnot_cons : leaf ∉ p :: rest := by
          simp only [List.mem_cons, not_or]
          exact ⟨hnot_p, hnot_rest⟩
        rw [hleaf_deg, List.count_eq_zero.mpr hnot_cons]
      · have hv_er : v ∈ alive.erase leaf := Finset.mem_erase.mpr ⟨hvl, hv⟩
        have hdeg_H₀_eq : H₀.degree v = rest.count v + 1 := by
          let Hdec₀ := SimpleGraph.fromEdgeSet
            (pruferDecodeEdges (alive.erase leaf) rest : Set (Sym2 (Fin (n + 2))))
          let _ : DecidableRel Hdec₀.Adj := Classical.decRel Hdec₀.Adj
          have hnb_eq : H₀.neighborFinset v = Hdec₀.neighborFinset v := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Hdec₀, hdec₀]
          have hd_spec : Hdec₀.degree v = rest.count v + 1 := by
            simpa only [ite_eq_left hv_er] using hdeg_spec₀ v
          rw [SimpleGraph.degree, hnb_eq, ← SimpleGraph.degree, hd_spec]
        have hnadj₀_leaf : ∀ w : Fin (n + 2), ¬ H₀.Adj leaf w :=
          fun w hw => (Finset.mem_erase.mp (hH₀_tree.left leaf w hw).left).left rfl
        by_cases hvp : v = p
        · subst hvp
          have hnb : H.neighborFinset p = insert leaf (H₀.neighborFinset p) := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hH_decomp,
              SimpleGraph.sup_adj, SimpleGraph.edge_adj]
            exact ⟨fun h => h.elim Or.inr fun ⟨h1, _⟩ =>
              h1.elim (fun hx => absurd hx.left hvl) (fun hx => Or.inl hx.right),
              fun h => h.elim (fun hw => by
                subst hw
                exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, hvl⟩) Or.inl⟩
          have hnot_nb : leaf ∉ H₀.neighborFinset p := by
            rw [SimpleGraph.mem_neighborFinset]
            exact fun h => hnadj₀_leaf p h.symm
          rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hnot_nb, ← SimpleGraph.degree,
            hdeg_H₀_eq, List.count_cons_self]
        · have hnb : H.neighborFinset v = H₀.neighborFinset v := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, hH_decomp, SimpleGraph.sup_adj,
              SimpleGraph.edge_adj]
            exact ⟨fun h => h.elim id fun ⟨h1, _⟩ =>
              h1.elim (fun hx => absurd hx.left hvl) (fun hx => absurd hx.left hvp), Or.inl⟩
          rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree, hdeg_H₀_eq,
            List.count_cons_of_ne (Ne.symm hvp)]
    have hleaves_eq_deg1 : (alive.filter fun v => v ∉ p :: rest) = deg1 := by
      rw [hdeg1_eq]
      refine Finset.filter_congr fun v hv => ?_
      rw [hdeg_H v hv]
      constructor
      · intro hnot
        rw [List.count_eq_zero.mpr hnot]
      · intro h1
        exact List.count_eq_zero.mp (by omega)
    have hleaves_ne : (alive.filter fun v => v ∉ p :: rest).Nonempty :=
      hleaves_eq_deg1.symm ▸ hdeg1_ne
    have hmin_eq : (alive.filter fun v => v ∉ p :: rest).min' hleaves_ne = leaf := by
      dsimp only [leaf]
      congr 1
    have hdec_cons : pruferDecodeEdges alive (p :: rest) =
        insert s(leaf, p) (pruferDecodeEdges (alive.erase leaf) rest) := by
      dsimp only [pruferDecodeEdges]
      rw [dite_eq_left hleaves_ne, hmin_eq]
    refine ⟨hlen_cons, hmem_cons, ?_⟩
    ext u w
    simp only [hdec_cons, Finset.coe_insert, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Finset.mem_coe, Sym2.eq_iff, hH_decomp, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨heq_e | hmem_e, huw_ne⟩
      · exact Or.inr ⟨heq_e, huw_ne⟩
      · left
        rw [← hdec₀, SimpleGraph.fromEdgeSet_adj]
        exact ⟨Finset.mem_coe.mpr hmem_e, huw_ne⟩
    · rintro (h0 | ⟨heq_e, huw_ne⟩)
      · rw [← hdec₀, SimpleGraph.fromEdgeSet_adj] at h0
        exact ⟨Or.inr (Finset.mem_coe.mp h0.left), h0.right⟩
      · exact ⟨Or.inl heq_e, huw_ne⟩

private theorem pruferDecode_eq_fromEdgeSet (n : ℕ) (c : Fin n → Fin (n + 2)) :
    pruferDecode n c =
      SimpleGraph.fromEdgeSet
        (pruferDecodeEdges Finset.univ (List.ofFn c) : Set (Sym2 (Fin (n + 2)))) := by
  ext u w
  simp only [pruferDecode, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_comm]

private theorem pruferEncode_congr_inst {n : ℕ} (G₁ G₂ : SimpleGraph (Fin (n + 2)))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) :
    pruferEncode n G₁ = pruferEncode n G₂ := by
  funext j
  simp only [pruferEncode]
  congr 1
  refine pruferEncodeList_congr_alive n Finset.univ fun u _ w _ => ?_
  exact Bool.decide_congr (by rw [hG])

private theorem pruferDecode_spec (n : ℕ) (c : Fin n → Fin (n + 2)) :
    (pruferDecode n c).IsTree ∧
      (∀ v : Fin (n + 2),
        (pruferDecode n c).degree v = (Finset.univ.filter fun j : Fin n => c j = v).card + 1) ∧
      pruferEncode n (pruferDecode n c) = c := by
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card = (List.ofFn c).length + 2 := by
    rw [Finset.card_univ, Fintype.card_fin, List.length_ofFn]
  obtain ⟨htreeOn, hdeg_spec, henc_spec⟩ :=
    pruferDecodeEdges_spec (List.ofFn c) Finset.univ hcard fun _ _ => Finset.mem_univ _
  let H := SimpleGraph.fromEdgeSet
    (pruferDecodeEdges Finset.univ (List.ofFn c) : Set (Sym2 (Fin (n + 2))))
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hG_eq : pruferDecode n c = H := pruferDecode_eq_fromEdgeSet n c
  have htree : (pruferDecode n c).IsTree := by
    rw [hG_eq, ← isTreeOn_univ_iff]
    exact htreeOn
  refine ⟨htree, fun v => ?_, ?_⟩
  · have hnb : (pruferDecode n c).neighborFinset v = H.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, hG_eq]
    have hdH : H.degree v = (List.ofFn c).count v + 1 := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hdeg_spec v
    have hcount_eq : (List.ofFn c).count v =
        (Finset.univ.filter fun j : Fin n => c j = v).card := by
      rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
        List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
    rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree, hdH, hcount_eq]
  · rw [pruferEncode_congr_inst (pruferDecode n c) H hG_eq]
    funext j
    simp only [pruferEncode]
    rw [List.length_ofFn] at henc_spec
    rw [henc_spec, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
      List.getElem_ofFn]

/-- Every decoded graph `pruferDecode n c` is a tree on `Fin (n + 2)`. -/
theorem isTree_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) :
    (pruferDecode n c).IsTree :=
  (pruferDecode_spec n c).left

/-- Every vertex `v` in `pruferDecode n c` has degree `#{j | c j = v} + 1`. -/
theorem degree_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) (v : Fin (n + 2)) :
    (pruferDecode n c).degree v = (Finset.univ.filter fun j : Fin n => c j = v).card + 1 :=
  (pruferDecode_spec n c).right.left v

/-- `pruferEncode n` is a left inverse to `pruferDecode n` on all codes `Fin n → Fin (n + 2)`. -/
theorem pruferEncode_pruferDecode (n : ℕ) (c : Fin n → Fin (n + 2)) :
    pruferEncode n (pruferDecode n c) = c :=
  (pruferDecode_spec n c).right.right

/-- `pruferDecode n` is a left inverse to `pruferEncode n` on all trees on `Fin (n + 2)`. -/
theorem pruferDecode_pruferEncode {n : ℕ} (T : SimpleGraph (Fin (n + 2))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    pruferDecode n (pruferEncode n T) = T := by
  have hcard : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have htreeOn : IsTreeOn Finset.univ T := (isTreeOn_univ_iff T).mpr hT
  obtain ⟨hlen, _, hdec⟩ := pruferEncode_decode_tree_roundtrip n Finset.univ T hcard htreeOn
  set L := pruferEncodeList (fun u w => decide (T.Adj u w)) n Finset.univ
  have hofFn : List.ofFn (pruferEncode n T) = L := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen]
    · intro i _ hi2
      rw [List.getElem_ofFn]
      dsimp only [pruferEncode]
      exact List.getD_eq_getElem L 0 hi2
  rw [pruferDecode_eq_fromEdgeSet, hofFn, hdec]

/-- **Prüfer's Bijection (1918):** explicit equivalence between all labelled trees on `Fin (n + 2)`
and Prüfer codes `Fin n → Fin (n + 2)`, whose inverse is the computable decoder
`pruferDecode n`. -/
@[expose] noncomputable def pruferEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2)) where
  toFun T :=
    letI : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
    pruferEncode n T.val
  invFun c := ⟨pruferDecode n c, isTree_pruferDecode n c⟩
  left_inv T := by
    let _ : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
    exact Subtype.ext (pruferDecode_pruferEncode T.val T.property)
  right_inv c := by
    dsimp only
    exact (@pruferEncode_congr_inst n (pruferDecode n c) (pruferDecode n c)
      (Classical.decRel (pruferDecode n c).Adj) (instDecidableRelPruferDecodeAdj n c) rfl).trans
      (pruferEncode_pruferDecode n c)

/-- On a tree with any decidable adjacency relation, `pruferEquiv n` agrees with the computable
encoder `pruferEncode n`. -/
theorem pruferEquiv_apply {n : ℕ} (T : {H : SimpleGraph (Fin (n + 2)) // H.IsTree})
    [DecidableRel T.val.Adj] :
    pruferEquiv n T = pruferEncode n T.val :=
  @pruferEncode_congr_inst n T.val T.val (Classical.decRel T.val.Adj) _ rfl

/-- The inverse of `pruferEquiv n` is definitionally the computable decoder `pruferDecode n`. -/
@[simp]
theorem pruferEquiv_symm_apply (n : ℕ) (c : Fin n → Fin (n + 2)) :
    ((pruferEquiv n).symm c).val = pruferDecode n c :=
  rfl

/-- **Prüfer degree-frequency law:** for every tree `T` on `Fin (n + 2)` and vertex `v`,
`deg_T(v) = #{j : Fin n | pruferEquiv n T j = v} + 1`. -/
theorem degree_eq_count_pruferEquiv_add_one {n : ℕ}
    (T : {H : SimpleGraph (Fin (n + 2)) // H.IsTree}) [DecidableRel T.val.Adj]
    (v : Fin (n + 2)) :
    T.val.degree v = (Finset.univ.filter fun j : Fin n => pruferEquiv n T j = v).card + 1 := by
  set c := pruferEquiv n T
  have hdec_eq : pruferDecode n c = T.val := by
    rw [← pruferEquiv_symm_apply n c, (pruferEquiv n).symm_apply_apply T]
  have hnb : T.val.neighborFinset v = (pruferDecode n c).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, hdec_eq]
  rw [SimpleGraph.degree, hnb, ← SimpleGraph.degree]
  exact degree_pruferDecode n c v

private theorem card_words_with_fiber_counts {N : ℕ} (m : Fin N → ℕ) :
    ∀ (s : Finset (Fin N)) (k : ℕ), (∑ a ∈ s, m a) = k →
      (Finset.univ.filter fun c : Fin k → Fin N =>
        (∀ j : Fin k, c j ∈ s) ∧
          ∀ a ∈ s, (Finset.univ.filter fun j : Fin k => c j = a).card = m a).card =
        Nat.multinomial s m := by
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    intro k hk
    rw [Finset.sum_empty] at hk
    subst hk
    rw [Nat.multinomial_empty]
    have huniv : (Finset.univ.filter fun c : Fin 0 → Fin N =>
        (∀ j : Fin 0, c j ∈ (∅ : Finset (Fin N))) ∧
          ∀ a ∈ (∅ : Finset (Fin N)),
            (Finset.univ.filter fun j : Fin 0 => c j = a).card = m a) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, IsEmpty.forall_iff, Finset.notMem_empty,
        implies_true, and_self]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  | cons a s ha ih =>
    intro k hk
    rw [Finset.sum_cons] at hk
    set k₀ := ∑ x ∈ s, m x
    have hk_eq : m a + k₀ = k := hk
    rw [Nat.multinomial_cons ha m, ← ih k₀ rfl]
    let ValidS := Finset.univ.filter fun c' : Fin k₀ → Fin N =>
      (∀ j : Fin k₀, c' j ∈ s) ∧
        ∀ x ∈ s, (Finset.univ.filter fun j : Fin k₀ => c' j = x).card = m x
    let PowA := (Finset.univ : Finset (Fin k)).powersetCard (m a)
    have hcard_prod : (PowA ×ˢ ValidS).card = (m a + k₀).choose (m a) * ValidS.card := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hk_eq]
    rw [← hcard_prod]
    have hAc_card : ∀ A : Finset (Fin k), A.card = m a → Aᶜ.card = k₀ := by
      intro A hA
      rw [Finset.card_compl, Fintype.card_fin, hA]
      omega
    refine Finset.card_nbij
      (fun c : Fin k → Fin N =>
        let A := Finset.univ.filter fun j : Fin k => c j = a
        (A, fun idx : Fin k₀ =>
          if hA : A.card = m a then c (Aᶜ.orderEmbOfFin (hAc_card A hA) idx) else a))
      ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      set A := Finset.univ.filter fun j : Fin k => c j = a with hA_def
      have hA : A.card = m a := hc.right a (Finset.mem_cons_self a s)
      dsimp only
      simp only [Finset.mem_coe, Finset.mem_product, PowA, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, ValidS, Finset.mem_filter, Finset.mem_univ]
      let emb := Aᶜ.orderEmbOfFin (hAc_card A hA)
      refine ⟨hA, fun idx => ?_, fun x hx => ?_⟩
      · rw [← hA_def, dite_eq_left hA]
        have hnotA : emb idx ∉ A :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ (hAc_card A hA) idx)
        have hne_a : c (emb idx) ≠ a := by
          simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hnotA
        exact (Finset.mem_cons.mp (hc.left (emb idx))).resolve_left hne_a
      · simp only [← hA_def, dite_eq_left hA]
        have hx_ne_a : x ≠ a := fun heq => ha (heq ▸ hx)
        have hbij_fib : (Finset.univ.filter fun idx : Fin k₀ => c (emb idx) = x).card =
            (Finset.univ.filter fun j : Fin k => c j = x).card := by
          refine Finset.card_nbij (fun idx : Fin k₀ => emb idx) ?_ ?_ ?_
          · intro idx hidx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            exact hidx
          · intro i₁ _ i₂ _ heq
            exact emb.injective heq
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_Ac : j ∈ Aᶜ := by
              simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun hja => hx_ne_a (hj.symm.trans hja)
            let idx := (Aᶜ.orderIsoOfFin (hAc_card A hA)).symm ⟨j, hj_Ac⟩
            have hemb_idx : emb idx = j := by
              change ((Aᶜ.orderIsoOfFin (hAc_card A hA)) idx).val = j
              rw [(Aᶜ.orderIsoOfFin (hAc_card A hA)).apply_symm_apply]
            refine ⟨idx, ?_, hemb_idx⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hemb_idx, hj]
        rw [hbij_fib]
        exact hc.right x (Finset.mem_cons.mpr (Or.inr hx))
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      rw [Prod.mk.injEq] at heq
      obtain ⟨hA_eq, hc'_eq⟩ := heq
      set A₁ := Finset.univ.filter fun j : Fin k => c₁ j = a
      have hA₁ : A₁.card = m a := hc₁.right a (Finset.mem_cons_self a s)
      have hA₂ : (Finset.univ.filter fun j : Fin k => c₂ j = a).card = m a :=
        hc₂.right a (Finset.mem_cons_self a s)
      funext j
      by_cases hj : j ∈ A₁
      · have hj₁ : c₁ j = a := (Finset.mem_filter.mp hj).right
        have hj₂ : c₂ j = a := (Finset.mem_filter.mp ((Finset.ext_iff.mp hA_eq j).mp hj)).right
        rw [hj₁, hj₂]
      · have hj_Ac₁ : j ∈ A₁ᶜ := Finset.mem_compl.mpr hj
        let idx := (A₁ᶜ.orderIsoOfFin (hAc_card A₁ hA₁)).symm ⟨j, hj_Ac₁⟩
        have hval := congrFun hc'_eq idx
        simp only [dite_eq_left hA₁, dite_eq_left hA₂] at hval
        have hemb₁ : A₁ᶜ.orderEmbOfFin (hAc_card A₁ hA₁) idx = j := by
          change ((A₁ᶜ.orderIsoOfFin (hAc_card A₁ hA₁)) idx).val = j
          rw [(A₁ᶜ.orderIsoOfFin (hAc_card A₁ hA₁)).apply_symm_apply]
        have hemb₂ : (Finset.univ.filter fun j' => c₂ j' = a)ᶜ.orderEmbOfFin
            (hAc_card _ hA₂) idx = j := by
          have hcomp_eq : (A₁ᶜ.orderEmbOfFin (hAc_card A₁ hA₁) : Fin k₀ → Fin k) =
              (Finset.univ.filter fun j' => c₂ j' = a)ᶜ.orderEmbOfFin (hAc_card _ hA₂) := by
            congr!
          exact (congrFun hcomp_eq idx).symm.trans hemb₁
        rwa [hemb₁, hemb₂] at hval
    · rintro ⟨A, c'⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, PowA, Finset.mem_powersetCard, ValidS,
        Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨_, hA⟩, hc'_mem, hc'_cnt⟩ := hp
      let iso := Aᶜ.orderIsoOfFin (hAc_card A hA)
      let c (j : Fin k) : Fin N :=
        if hj : j ∈ A then a else c' (iso.symm ⟨j, Finset.mem_compl.mpr hj⟩)
      have hfilter_a : (Finset.univ.filter fun j : Fin k => c j = a) = A := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        by_cases hj : j ∈ A
        · simp only [hj, ↓reduceDIte]
        · simp only [hj, ↓reduceDIte, iff_false]
          exact fun heq => ha (heq ▸ hc'_mem _)
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j => ?_, fun x hx => ?_⟩
        · dsimp only [c]
          split_ifs
          · exact Finset.mem_cons_self a s
          · exact Finset.mem_cons.mpr (Or.inr (hc'_mem _))
        · rcases Finset.mem_cons.mp hx with rfl | hxs
          · rw [hfilter_a, hA]
          · have hx_ne_a : x ≠ a := fun heq => ha (heq ▸ hxs)
            rw [← hc'_cnt x hxs]
            symm
            refine Finset.card_nbij (fun idx : Fin k₀ => (iso idx).val) ?_ ?_ ?_
            · intro idx hidx
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              have hj_notA : (iso idx).val ∉ A := Finset.mem_compl.mp (iso idx).property
              have hiso_symm : iso.symm ⟨(iso idx).val, Finset.mem_compl.mpr hj_notA⟩ = idx :=
                iso.symm_apply_apply idx
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, c,
                dite_eq_right hj_notA, hiso_symm, hidx]
            · intro i₁ _ i₂ _ heq
              exact iso.injective (Subtype.ext heq)
            · intro j hj_f
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, c] at hj_f
              have hjA : j ∉ A := fun h => hx_ne_a (hj_f.symm.trans (dite_eq_left h))
              rw [dite_eq_right hjA] at hj_f
              let idx := iso.symm ⟨j, Finset.mem_compl.mpr hjA⟩
              have hj_eq : (iso idx).val = j := by
                change (iso (iso.symm ⟨j, Finset.mem_compl.mpr hjA⟩)).val = j
                rw [iso.apply_symm_apply]
              refine ⟨idx, ?_, hj_eq⟩
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, idx, hj_f]
      · rw [Prod.mk.injEq]
        refine ⟨hfilter_a, ?_⟩
        funext idx
        have hj_notA : Aᶜ.orderEmbOfFin (hAc_card A hA) idx ∉ A :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ (hAc_card A hA) idx)
        dsimp only [c]
        rw [dite_eq_left (by rw [hfilter_a]; exact hA)]
        have hemb_eq : (Finset.univ.filter fun j : Fin k => c j = a)ᶜ.orderEmbOfFin
            (hAc_card _ (by rw [hfilter_a]; exact hA)) idx =
            Aᶜ.orderEmbOfFin (hAc_card A hA) idx := by
          congr!
        rw [hemb_eq, dite_eq_right hj_notA]
        exact congrArg c' (iso.symm_apply_apply idx)

/-- **Cayley's Multinomial Degree-Sequence Theorem (1889)** [Cayley1889]: for any
`d : Fin (n + 2) → ℕ` with `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`, the number of labelled
trees on `Fin (n + 2)` with degree sequence `d` equals
`Nat.multinomial Finset.univ (fun v => d v - 1)` (satisfying
`(∏ v, (d v - 1)!) * cnt = n!` by `Nat.multinomial_spec`). -/
theorem cayley_card_trees_with_degreeSeq {n : ℕ} (d : Fin (n + 2) → ℕ)
    (hd : ∀ v : Fin (n + 2), 1 ≤ d v) (hsum : ∑ v : Fin (n + 2), d v = 2 * n + 2) :
    Nat.card {T : SimpleGraph (Fin (n + 2)) //
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} =
      Nat.multinomial Finset.univ (fun v => d v - 1) := by
  have hsum_sub : (∑ v : Fin (n + 2), (d v - 1)) = n := by
    have hadd : (∑ v : Fin (n + 2), ((d v - 1) + 1)) = 2 * n + 2 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hd v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hadd
    omega
  have hcnt_eq : Nat.card {T : SimpleGraph (Fin (n + 2)) //
      T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} =
      (Finset.univ.filter fun c : Fin n → Fin (n + 2) =>
        (∀ j : Fin n, c j ∈ (Finset.univ : Finset (Fin (n + 2)))) ∧
          ∀ v ∈ (Finset.univ : Finset (Fin (n + 2))),
            (Finset.univ.filter fun j : Fin n => c j = v).card = d v - 1).card := by
    set S := Finset.univ.filter fun c : Fin n → Fin (n + 2) =>
      (∀ j : Fin n, c j ∈ (Finset.univ : Finset (Fin (n + 2)))) ∧
        ∀ v ∈ (Finset.univ : Finset (Fin (n + 2))),
          (Finset.univ.filter fun j : Fin n => c j = v).card = d v - 1
    have hcardS : S.card = Nat.card {c : Fin n → Fin (n + 2) // c ∈ S} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcardS]
    refine Nat.card_congr
      { toFun := fun T => ⟨pruferEquiv n ⟨T.val, T.property.left⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, implies_true, true_and]
          intro v
          let _ : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
          have hdeg_v := degree_eq_count_pruferEquiv_add_one ⟨T.val, T.property.left⟩ v
          have hnc : T.val.degree v = d v :=
            (T.val.ncard_neighborSet (v := v)).symm.trans (T.property.right v)
          have hdv := hd v
          rw [hnc] at hdeg_v
          omega⟩
        invFun := fun c => ⟨((pruferEquiv n).symm c.val).val,
          ((pruferEquiv n).symm c.val).property, fun v => by
            rw [pruferEquiv_symm_apply, SimpleGraph.ncard_neighborSet,
              degree_pruferDecode n c.val v]
            have hc_mem := (Finset.mem_filter.mp c.property).right.right v (Finset.mem_univ v)
            rw [hc_mem]
            exact Nat.sub_add_cancel (hd v)⟩
        left_inv := fun T => Subtype.ext (by
          change ((pruferEquiv n).symm (pruferEquiv n ⟨T.val, T.property.left⟩)).val = T.val
          rw [(pruferEquiv n).symm_apply_apply])
        right_inv := fun c => Subtype.ext ((pruferEquiv n).apply_symm_apply c.val) }
  exact hcnt_eq.trans
    (card_words_with_fiber_counts (fun v : Fin (n + 2) => d v - 1) Finset.univ n hsum_sub)

/-- **Exact tree degree-sequence realizability `iff`:** `d : Fin (n + 2) → ℕ` is the degree
sequence of a tree on `Fin (n + 2)` if and only if `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`. -/
theorem exists_tree_with_degreeSeq_iff {n : ℕ} (d : Fin (n + 2) → ℕ) :
    (∃ T : SimpleGraph (Fin (n + 2)),
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v) ↔
      (∀ v : Fin (n + 2), 1 ≤ d v) ∧ ∑ v : Fin (n + 2), d v = 2 * n + 2 := by
  constructor
  · rintro ⟨T, hT, hd_eq⟩
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    have hdeg_eq : ∀ v : Fin (n + 2), T.degree v = d v :=
      fun v => (T.ncard_neighborSet (v := v)).symm.trans (hd_eq v)
    refine ⟨fun v => ?_, ?_⟩
    · rw [← hdeg_eq v]
      let w : Fin (n + 2) := if v = 0 then 1 else 0
      have hvw : v ≠ w := by
        dsimp only [w]
        split_ifs with hv0
        · rw [hv0]
          exact Fin.ne_of_val_ne (by simp only [Fin.val_zero, Fin.val_one]; omega)
        · exact hv0
      obtain ⟨walk⟩ := hT.connected v w
      have hvu : T.Adj v walk.snd := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hvw)
      refine Finset.card_pos.mpr ⟨walk.snd, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hvu
    · have hsum_deg := T.sum_degrees_eq_twice_card_edges
      have hedges := hT.card_edgeFinset
      rw [Fintype.card_fin] at hedges
      have hcongr : (∑ v : Fin (n + 2), d v) = ∑ v : Fin (n + 2), T.degree v :=
        Finset.sum_congr rfl fun v _ => (hdeg_eq v).symm
      omega
  · rintro ⟨hd, hsum⟩
    have hcnt := cayley_card_trees_with_degreeSeq d hd hsum
    have hpos : 0 < Nat.card {T : SimpleGraph (Fin (n + 2)) //
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} := by
      rw [hcnt]
      exact Nat.multinomial_pos Finset.univ (fun v => d v - 1)
    obtain ⟨⟨T, hT⟩⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨T, hT⟩

/-- **Cayley's multivariate vertex-weight generating polynomial** over *every* `[CommRing R]`:
summing over Prüfer codes `c : Fin n → Fin (n + 2)` (which biject with labelled trees on
`Fin (n + 2)` via `pruferEquiv n`),
`∑ c, ∏ v, x v ^ ((pruferDecode n c).degree v - 1) = (∑ v, x v) ^ n`. -/
theorem cayley_sum_prod_vertexWeight_trees {R : Type u} [CommRing R] (n : ℕ)
    (x : Fin (n + 2) → R) :
    (∑ c : Fin n → Fin (n + 2),
      ∏ v : Fin (n + 2), x v ^ ((pruferDecode n c).degree v - 1)) =
      (∑ v : Fin (n + 2), x v) ^ n := by
  have hterm : ∀ c : Fin n → Fin (n + 2),
      (∏ v : Fin (n + 2), x v ^ ((pruferDecode n c).degree v - 1)) =
        ∏ j : Fin n, x (c j) := by
    intro c
    have hdeg : ∀ v : Fin (n + 2),
        (pruferDecode n c).degree v - 1 = (Finset.univ.filter fun j : Fin n => c j = v).card := by
      intro v
      rw [degree_pruferDecode n c v, Nat.add_sub_cancel]
    have hpow : ∀ v ∈ (Finset.univ : Finset (Fin (n + 2))),
        x v ^ ((pruferDecode n c).degree v - 1) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => c j = v), x (c j) := by
      intro v _
      rw [hdeg v, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).right]
    rw [Finset.prod_congr rfl hpow,
      Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  have hsum_eq : (∑ c : Fin n → Fin (n + 2), ∏ v : Fin (n + 2),
      x v ^ ((pruferDecode n c).degree v - 1)) =
      ∑ c : Fin n → Fin (n + 2), ∏ j : Fin n, x (c j) :=
    Finset.sum_congr rfl fun c _ => hterm c
  rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin n) (v : Fin (n + 2)) => x v),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Cslib.Combinatorics.ChaikenAndPrufer
