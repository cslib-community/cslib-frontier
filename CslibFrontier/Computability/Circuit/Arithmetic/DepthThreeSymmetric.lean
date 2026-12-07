/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-three circuits for elementary symmetric polynomials

This module establishes an unconditional exponential separation between depth-three (`ΣΠΣ`)
arithmetic circuits with product fan-in at most `2 * k` (in particular covering homogeneous ones)
and non-homogeneous depth-three circuits over every sufficiently large field, using the elementary
symmetric polynomials `MvPolynomial.esymm (Fin n) K d`:

1. **All-characteristic polytabloid partial-derivative lower bound
   (`MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm`):**
   Over arbitrary fields, the disjointness matrix of `k`-th order derivatives of `esymm (Fin n) K
   (2 * k)` can drop rank below `choose n k` in positive characteristic (e.g. over `ZMod 2`).
   Nevertheless, for any finite variable set `A` and distinct `a, b ∈ A`,
   `(pderiv a - pderiv b) e_{A, r + 2} = (X b - X a) * e_{A \ {a, b}, r}`.
   Iterating this identity over `k` disjoint pairs `(a_j, b_j)` places the polytabloid
   `∏ j, (X (b_j) - X (a_j))` inside `MvPolynomial.partialDerivatives k (esymm σ R (2 * k))` over
   every commutative ring (`MvPolynomial.esymm_polytabloid_mem_partialDerivatives`). Pairing each
   ballot `k`-subset `S` (counted as `choose n k - choose n (k - 1)` by André's reflection
   principle) with the first `k` elements of `Sᶜ` yields polytabloids whose leading monomial `x^S`
   strictly maximizes the coordinate-index sum, proving linear independence over every field `K` and
   `choose n k - choose n (k - 1) ≤ (partialDerivatives k (esymm (Fin n) K (2 * k))).rank`.
2. **Exponential homogeneous depth-three lower bound
   (`Cslib.Circuits.DepthThree.choose_sub_le_mul_cost_esymm`,
   `Cslib.Circuits.DepthThree.two_pow_pred_le_cost_esymm`):**
   Composing with `Cslib.Circuits.DepthThree.rank_partialDerivatives_le_mul_cost`
   [NisanWigderson1996; Saptharishi2026Survey] proves that every depth-three circuit of product
   fan-in at most `2 * k` computing `esymm (Fin (4 * k)) K (2 * k)` over any field `K` uses at
   least `2 ^ (k - 1)` product gates for every `k ≥ 1`.
3. **Ben-Or's `(n + 1)`-product-gate non-homogeneous upper bound and separation
   (`Cslib.Circuits.DepthThree.exists_cost_le_succ_esymm_benOr`,
   `Cslib.Circuits.DepthThree.esymm_depthThree_separation`):**
   Over any field `K` with at least `n + 1` distinct elements `α : Fin (n + 1) ↪ K`, Lagrange
   interpolation applied to Vieta's identity `∏ i, (t + X i) = ∑ r, esymm r * t ^ (n - r)` yields
   a non-homogeneous depth-three circuit of product fan-in `n` computing `esymm (Fin n) K d` with
   at most `n + 1` product gates (an unpublished observation of Michael Ben-Or; see
   [ShpilkaWigderson2001] and [Saptharishi2026Survey]). Paired with the `2 ^ (k - 1)` lower bound,
   this gives an unconditional exponential separation between depth-three circuits with product
   fan-in at most `2 * k` (in particular covering homogeneous ones) and non-homogeneous depth-three
   circuits.

## Main results

* `MvPolynomial.esymm_polytabloid_mem_partialDerivatives`: every `k`-pair polytabloid lies in the
  `k`-th order partial-derivative span of `esymm σ R (2 * k)` over any commutative ring `R`.
* `MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm`: all-characteristic lower bound
  `n.choose k - n.choose (k - 1) ≤ (partialDerivatives k (esymm (Fin n) K (2 * k))).rank`.
* `Cslib.Circuits.DepthThree.choose_sub_le_mul_cost_esymm`,
  `Cslib.Circuits.DepthThree.two_pow_pred_le_cost_esymm`: all-characteristic exponential lower
  bounds on bounded-fan-in depth-three circuits for `esymm`.
* `Cslib.Circuits.DepthThree.exists_cost_le_succ_esymm_benOr`: Ben-Or's `(n + 1)`-product-gate
  non-homogeneous depth-three upper bound for `esymm (Fin n) K d`.
* `Cslib.Circuits.DepthThree.esymm_depthThree_separation`: unconditional `2 ^ (k - 1)` vs.
  `4 * k + 1` exponential separation between depth-three circuits with product fan-in at most
  `2 * k` (in particular covering homogeneous ones) and non-homogeneous depth-three circuits on
  `esymm (Fin (4 * k)) K (2 * k)`.

## References

* [N. Nisan, A. Wigderson, *Lower bounds on arithmetic circuits via partial
  derivatives*][NisanWigderson1996], §2.2 and §3
* [A. Shpilka, A. Wigderson, *Depth-3 arithmetic circuits over fields of characteristic
  zero*][ShpilkaWigderson2001] (citing Michael Ben-Or's unpublished interpolation construction for
  elementary symmetric polynomials)
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey] (covering partial-derivative depth-3 bounds and Ben-Or's
  construction)
-/

public section

namespace MvPolynomial

open Finset

/-! ### Subset elementary symmetric polynomials and polytabloid derivatives -/

section Polytabloids

variable {R σ : Type*} [CommRing R]

/-- Elementary symmetric polynomial of degree `r` on a variable subset `A ⊆ σ`. -/
private noncomputable def esymmOn (A : Finset σ) (r : ℕ) : MvPolynomial σ R :=
  ∑ T ∈ A.powersetCard r, ∏ i ∈ T, X i

private theorem esymmOn_univ [Fintype σ] (r : ℕ) :
    esymmOn (R := R) (Finset.univ : Finset σ) r = esymm σ R r := rfl

private theorem esymmOn_zero (A : Finset σ) : esymmOn (R := R) A 0 = 1 := by
  simp [esymmOn]

private theorem esymmOn_insert [DecidableEq σ] {a : σ} {B : Finset σ} (ha : a ∉ B) (r : ℕ) :
    esymmOn (R := R) (insert a B) (r + 1) =
      X a * esymmOn (R := R) B r + esymmOn (R := R) B (r + 1) := by
  unfold esymmOn
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, add_comm]
  · rw [Finset.sum_image]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
      have h2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT1).1 h)
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
    exact haT (Finset.mem_insert_self a U)

private theorem pderiv_prod_X [DecidableEq σ] (a : σ) (T : Finset σ) :
    pderiv a (∏ i ∈ T, (X i : MvPolynomial σ R)) =
      if a ∈ T then ∏ i ∈ T.erase a, X i else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.prod_insert hb, Derivation.leibniz, ih, pderiv_X]
    by_cases hab : a = b
    · subst hab
      simp [hb, Finset.erase_insert hb]
    · rw [Pi.single_eq_of_ne (Ne.symm hab), smul_zero, add_zero]
      by_cases haT : a ∈ T
      · rw [ite_eq_left haT, ite_eq_left (Finset.mem_insert_of_mem haT),
          Finset.erase_insert_of_ne (Ne.symm hab),
          Finset.prod_insert fun h => hb (Finset.mem_of_mem_erase h), smul_eq_mul]
      · simp [hab, haT]

private theorem pderiv_esymmOn_of_mem [DecidableEq σ] {a : σ} {A : Finset σ} (ha : a ∈ A) (r : ℕ) :
    pderiv a (esymmOn (R := R) A (r + 1)) = esymmOn (R := R) (A.erase a) r := by
  unfold esymmOn
  rw [map_sum]
  simp_rw [pderiv_prod_X]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ => T.erase a) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase a hT.1.1, by
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]; omega⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_filter] at hT₁ hT₂
    rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    have haU : a ∉ U := fun h => (Finset.notMem_erase a A) (hU.1 h)
    refine ⟨insert a U, ?_, Finset.erase_insert haU⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset ha (hU.1.trans (Finset.erase_subset a A)), ?_⟩,
      Finset.mem_insert_self a U⟩
    rw [Finset.card_insert_of_notMem haU, hU.2]
  · intro _ _; rfl

/-- Two-variable difference-derivative identity on subset elementary symmetric polynomials:
`(∂_a - ∂_b) e_{A, r + 2} = (X b - X a) * e_{A \ {a, b}, r}` over any commutative ring. -/
private theorem pderiv_sub_pderiv_esymmOn [DecidableEq σ] {a b : σ} {A : Finset σ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (r : ℕ) :
    pderiv a (esymmOn (R := R) A (r + 2)) - pderiv b (esymmOn (R := R) A (r + 2)) =
      (X b - X a) * esymmOn (R := R) ((A.erase a).erase b) r := by
  rw [pderiv_esymmOn_of_mem ha (r + 1), pderiv_esymmOn_of_mem hb (r + 1)]
  set B := (A.erase a).erase b
  have hbB : b ∉ B := Finset.notMem_erase b _
  have haB : a ∉ B := fun h => (Finset.notMem_erase a A) (Finset.mem_of_mem_erase h)
  have hAa : A.erase a = insert b B :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).symm
  have hAb : A.erase b = insert a B := by
    rw [show B = (A.erase b).erase a from Finset.erase_right_comm]
    exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, ha⟩)).symm
  rw [hAa, hAb, esymmOn_insert hbB r, esymmOn_insert haB r]
  ring

/-- Iterated difference-derivative operator `∏ j, (∂_{a j} - ∂_{b j})`. -/
private noncomputable def diffPDeriv :
    {k : ℕ} → (Fin k → σ) → (Fin k → σ) → MvPolynomial σ R →ₗ[R] MvPolynomial σ R
  | 0, _, _ => LinearMap.id
  | _ + 1, a, b =>
    LinearMap.comp
      ((pderiv (a 0) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).toLinearMap -
        (pderiv (b 0) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)).toLinearMap)
      (diffPDeriv (Fin.tail a) (Fin.tail b))

private theorem diffPDeriv_mem_range_partialDerivatives [Fintype σ] :
    ∀ {k : ℕ} (a b : Fin k → σ) (p : MvPolynomial σ R),
      diffPDeriv a b p ∈ LinearMap.range (partialDerivatives k p)
  | 0, _, _, p => by
    rw [range_partialDerivatives]
    exact Submodule.subset_span ⟨Fin.elim0, rfl⟩
  | k + 1, a, b, p => by
    have ih := diffPDeriv_mem_range_partialDerivatives (Fin.tail a) (Fin.tail b) p
    rw [range_partialDerivatives] at ih ⊢
    have hstep : ∀ x : σ,
        (pderiv x).toLinearMap (diffPDeriv (Fin.tail a) (Fin.tail b) p) ∈
          Submodule.span R (Set.range fun α : Fin (k + 1) → σ => iteratedPDeriv α p) := fun x => by
      have hmap := Submodule.mem_map_of_mem (f := (pderiv x).toLinearMap) ih
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨Fin.cons x β, rfl⟩
    simp only [diffPDeriv, LinearMap.comp_apply, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hstep (a 0)) (hstep (b 0))

private theorem pderiv_prod_sub_eq_zero {ι : Type*} (s : Finset ι)
    (u v : ι → σ) (x : σ) (hu : ∀ j ∈ s, u j ≠ x) (hv : ∀ j ∈ s, v j ≠ x) :
    pderiv x (∏ j ∈ s, (X (u j) - X (v j) : MvPolynomial σ R)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Derivation.leibniz,
      ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
        (fun i hi => hv i (Finset.mem_insert_of_mem hi)),
      smul_zero, zero_add, map_sub, pderiv_X, pderiv_X,
      Pi.single_eq_of_ne (hu j (Finset.mem_insert_self j s)),
      Pi.single_eq_of_ne (hv j (Finset.mem_insert_self j s)), sub_self, smul_zero]

private theorem diffPDeriv_esymmOn [DecidableEq σ] :
    ∀ {k : ℕ} (pair : Fin k ⊕ Fin k ↪ σ) (A : Finset σ),
      (∀ z, pair z ∈ A) → ∀ r : ℕ,
      diffPDeriv (fun j => pair (.inl j)) (fun j => pair (.inr j))
          (esymmOn (R := R) A (r + 2 * k)) =
        (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)))) *
          esymmOn (R := R) (A \ Finset.univ.image pair) r
  | 0, pair, A, _, r => by
    have himg : (Finset.univ : Finset (Fin 0 ⊕ Fin 0)).image pair = ∅ := by
      ext x; simp
    rw [himg, Finset.sdiff_empty]
    simp [diffPDeriv]
  | k + 1, pair, A, hA, r => by
    let pair' : Fin k ⊕ Fin k ↪ σ :=
      ⟨fun z => pair (Sum.map Fin.succ Fin.succ z),
        pair.injective.comp (Sum.map_injective.mpr ⟨Fin.succ_injective k, Fin.succ_injective k⟩)⟩
    have hA' : ∀ z, pair' z ∈ A := fun z => hA _
    have hdeg : r + 2 * (k + 1) = (r + 2) + 2 * k := by omega
    simp only [diffPDeriv, LinearMap.comp_apply, LinearMap.sub_apply, Derivation.coeFn_coe]
    have htail : Fin.tail (fun j : Fin (k + 1) => pair (.inl j)) =
        fun j => pair' (.inl j) := rfl
    have htail' : Fin.tail (fun j : Fin (k + 1) => pair (.inr j)) =
        fun j => pair' (.inr j) := rfl
    rw [htail, htail', hdeg, diffPDeriv_esymmOn pair' A hA' (r + 2)]
    set Q : MvPolynomial σ R := ∏ j : Fin k, (X (pair' (.inr j)) - X (pair' (.inl j)))
    set B : Finset σ := A \ Finset.univ.image pair'
    have hpQ_l : pderiv (pair (.inl 0)) Q = 0 :=
      pderiv_prod_sub_eq_zero Finset.univ _ _ _
        (fun j _ h => by cases pair.injective h)
        (fun j _ h => by have := Sum.inl.inj (pair.injective h); exact Fin.succ_ne_zero j this)
    have hpQ_r : pderiv (pair (.inr 0)) Q = 0 :=
      pderiv_prod_sub_eq_zero Finset.univ _ _ _
        (fun j _ h => by have := Sum.inr.inj (pair.injective h); exact Fin.succ_ne_zero j this)
        (fun j _ h => by cases pair.injective h)
    have haB : pair (.inl 0) ∈ B := by
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨hA _, ?_⟩
      rintro ⟨z, _, hz⟩
      cases z with
      | inl j => exact Fin.succ_ne_zero j (Sum.inl.inj (pair.injective hz))
      | inr j => cases pair.injective hz
    have hbB : pair (.inr 0) ∈ B := by
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨hA _, ?_⟩
      rintro ⟨z, _, hz⟩
      cases z with
      | inl j => cases pair.injective hz
      | inr j => exact Fin.succ_ne_zero j (Sum.inr.inj (pair.injective hz))
    have hab : pair (.inl 0) ≠ pair (.inr 0) := fun h => by cases pair.injective h
    have hleib : pderiv (pair (.inl 0)) (Q * esymmOn (R := R) B (r + 2)) -
        pderiv (pair (.inr 0)) (Q * esymmOn (R := R) B (r + 2)) =
        Q * (pderiv (pair (.inl 0)) (esymmOn (R := R) B (r + 2)) -
          pderiv (pair (.inr 0)) (esymmOn (R := R) B (r + 2))) := by
      rw [Derivation.leibniz, Derivation.leibniz, hpQ_l, hpQ_r]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [hleib, pderiv_sub_pderiv_esymmOn haB hbB hab r]
    have hset : (B.erase (pair (.inl 0))).erase (pair (.inr 0)) = A \ Finset.univ.image pair := by
      ext x
      simp only [B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and, not_exists, pair']
      constructor
      · rintro ⟨hxr, hxl, hxA, hnot⟩
        refine ⟨hxA, fun z hz => ?_⟩
        cases z with
        | inl j =>
          cases j using Fin.cases with
          | zero => exact hxl hz.symm
          | succ j' => exact hnot (.inl j') hz
        | inr j =>
          cases j using Fin.cases with
          | zero => exact hxr hz.symm
          | succ j' => exact hnot (.inr j') hz
      · rintro ⟨hxA, hnot⟩
        exact ⟨fun h => hnot (.inr 0) h.symm, fun h => hnot (.inl 0) h.symm, hxA,
          fun z hz => hnot (Sum.map Fin.succ Fin.succ z) hz⟩
    rw [hset, Fin.prod_univ_succ]
    simp only [Q, pair', Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr]
    ring

/-- **Polytabloid membership in `partialDerivatives` (all characteristics):** for any `k` pairwise
disjoint pairs of variables encoded as `pair : Fin k ⊕ Fin k ↪ σ`, the polytabloid
`∏ j, (X (pair (.inr j)) - X (pair (.inl j)))` lies in the `k`-th order partial-derivative span of
`esymm σ R (2 * k)` over every commutative ring `R`. -/
theorem esymm_polytabloid_mem_partialDerivatives [Fintype σ] {k : ℕ}
    (pair : Fin k ⊕ Fin k ↪ σ) :
    (∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)) : MvPolynomial σ R)) ∈
      LinearMap.range (partialDerivatives k (esymm σ R (2 * k))) := by
  classical
  have h := diffPDeriv_esymmOn (R := R) pair Finset.univ (fun _ => Finset.mem_univ _) 0
  rw [zero_add, esymmOn_univ, esymmOn_zero, mul_one] at h
  rw [← h]
  exact diffPDeriv_mem_range_partialDerivatives _ _ _

end Polytabloids

/-! ### Ballot subsets, André's reflection principle, and all-characteristic rank bound -/

section BallotRank

/-- A subset `S ⊆ Fin n` is a ballot subset if every prefix `{0, ..., m}` contains at most half
its elements in `S`: `2 * #(S.filter (· ≤ m)) ≤ m.val + 1`. -/
private def IsBallotSubset {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ m : Fin n, 2 * #(S.filter (· ≤ m)) ≤ m.val + 1

private instance {n : ℕ} : DecidablePred (IsBallotSubset (n := n)) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin n, _))

private def ballotSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter IsBallotSubset

private theorem card_filter_le_symmDiff_Iic {n : ℕ} (S : Finset (Fin n)) (m₀ m : Fin n)
    (hm : m ≤ m₀) :
    #((symmDiff S (Finset.Iic m₀)).filter (· ≤ m)) + #(S.filter (· ≤ m)) = m.val + 1 := by
  have hdisj : Disjoint ((symmDiff S (Finset.Iic m₀)).filter (· ≤ m)) (S.filter (· ≤ m)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_Iic] at h1
    rw [Finset.mem_filter] at h2
    rcases h1.1 with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot (le_trans h2.2 hm)
    · exact hnot h2.1
  have hunion : (symmDiff S (Finset.Iic m₀)).filter (· ≤ m) ∪ S.filter (· ≤ m) = Finset.Iic m := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_Iic]
    constructor
    · rintro (⟨_, hxm⟩ | ⟨_, hxm⟩) <;> exact hxm
    · intro hxm
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxm⟩
      · exact Or.inl ⟨Or.inr ⟨le_trans hxm hm, hxS⟩, hxm⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Fin.card_Iic]

private theorem card_symmDiff_Iic {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n) :
    #(symmDiff S (Finset.Iic m₀)) + 2 * #(S.filter (· ≤ m₀)) = #S + (m₀.val + 1) := by
  have hsplit : #(symmDiff S (Finset.Iic m₀)) =
      #((symmDiff S (Finset.Iic m₀)).filter (· ≤ m₀)) +
      #((symmDiff S (Finset.Iic m₀)).filter (fun x => ¬ x ≤ m₀)) :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hSsplit : #S = #(S.filter (· ≤ m₀)) + #(S.filter (fun x => ¬ x ≤ m₀)) :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hgt : (symmDiff S (Finset.Iic m₀)).filter (fun x => ¬ x ≤ m₀) =
      S.filter (fun x => ¬ x ≤ m₀) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_Iic]
    tauto
  have hle := card_filter_le_symmDiff_Iic S m₀ m₀ le_rfl
  rw [hgt] at hsplit
  omega

private theorem card_filter_le_step {n : ℕ} (S : Finset (Fin n)) (m : Fin n) :
    #(S.filter (· ≤ m)) ≤
      (if h : 0 < m.val then #(S.filter (· ≤ ⟨m.val - 1, by omega⟩)) else 0) + 1 := by
  split_ifs with hpos
  · let m' : Fin n := ⟨m.val - 1, by omega⟩
    have hsub : S.filter (· ≤ m) ⊆ insert m (S.filter (· ≤ m')) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_cases hxm : x = m
      · subst hxm; exact Finset.mem_insert_self x _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx.1, ?_⟩)
        have hlt : x.val < m.val := lt_of_le_of_ne hx.2 (fun h => hxm (Fin.ext h))
        change x.val ≤ m.val - 1
        omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · have hm0 : m.val = 0 := by omega
    have hsub : S.filter (· ≤ m) ⊆ {m} := by
      intro x hx
      rw [Finset.mem_singleton]
      have hxle : x.val ≤ m.val := (Finset.mem_filter.mp hx).2
      exact Fin.ext (by omega)
    exact (Finset.card_le_card hsub).trans (by simp)

/-- André's reflection principle: for `1 ≤ k` and `2 * k ≤ n`, there are exactly
`n.choose k - n.choose (k - 1)` ballot `k`-subsets of `Fin n`. -/
private theorem card_ballotSubsets {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    #(ballotSubsets n k) = n.choose k - n.choose (k - 1) := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard k
  let bad := U.filter fun S => ¬ IsBallotSubset S
  have hpart : #(ballotSubsets n k) + #bad = n.choose k := by
    have h := Finset.card_filter_add_card_filter_not (s := U) (p := IsBallotSubset)
    simpa [ballotSubsets, bad, U] using h
  suffices hbad : #bad = n.choose (k - 1) by omega
  let V := (Finset.univ : Finset (Fin n)).powersetCard (k - 1)
  have hVcard : #V = n.choose (k - 1) := by simp [V]
  rw [← hVcard]
  -- Forward reflection: flip the minimal prefix where `2 * #(S ∩ [0..m]) > m + 1`.
  have hbad_ne : ∀ S ∈ bad, (Finset.univ.filter fun m : Fin n =>
      m.val + 1 < 2 * #(S.filter (· ≤ m))).Nonempty := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hnot : ¬ ∀ m : Fin n, 2 * #(S.filter (· ≤ m)) ≤ m.val + 1 := hS.2
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let firstBad (S : Finset (Fin n)) : Fin n :=
    if h : (Finset.univ.filter fun m : Fin n => m.val + 1 < 2 * #(S.filter (· ≤ m))).Nonempty
    then (Finset.univ.filter fun m : Fin n => m.val + 1 < 2 * #(S.filter (· ≤ m))).min' h
    else ⟨0, by omega⟩
  -- Backward reflection: flip the minimal prefix where `2 * #(T ∩ [0..m]) < m + 1`.
  have hV_ne : ∀ T ∈ V, (Finset.univ.filter fun m : Fin n =>
      2 * #(T.filter (· ≤ m)) < m.val + 1).Nonempty := by
    intro T hT
    have hTcard : #T = k - 1 := (Finset.mem_powersetCard.mp hT).2
    let mlast : Fin n := ⟨n - 1, by omega⟩
    refine ⟨mlast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hle : #(T.filter (· ≤ mlast)) ≤ #T := Finset.card_filter_le _ _
    have hval : mlast.val = n - 1 := rfl
    omega
  let firstLow (T : Finset (Fin n)) : Fin n :=
    if h : (Finset.univ.filter fun m : Fin n => 2 * #(T.filter (· ≤ m)) < m.val + 1).Nonempty
    then (Finset.univ.filter fun m : Fin n => 2 * #(T.filter (· ≤ m)) < m.val + 1).min' h
    else ⟨0, by omega⟩
  have hfirstBad_spec : ∀ S ∈ bad,
      (firstBad S).val + 1 < 2 * #(S.filter (· ≤ firstBad S)) ∧
        ∀ m : Fin n, m < firstBad S → 2 * #(S.filter (· ≤ m)) ≤ m.val + 1 := by
    intro S hS
    have hne := hbad_ne S hS
    set m₀ := firstBad S
    have hm₀_mem : m₀ ∈ Finset.univ.filter fun m : Fin n =>
        m.val + 1 < 2 * #(S.filter (· ≤ m)) := by
      simp only [m₀, firstBad, hne, ↓reduceDIte]
      exact Finset.min'_mem _ hne
    refine ⟨(Finset.mem_filter.mp hm₀_mem).2, fun m hlt => ?_⟩
    by_contra hgt
    push Not at hgt
    have hle : m₀ ≤ m := by
      simp only [m₀, firstBad, hne, ↓reduceDIte]
      exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩)
    exact not_le_of_gt hlt hle
  refine Finset.card_bij (fun S _ => symmDiff S (Finset.Iic (firstBad S))) ?_ ?_ ?_
  · -- Maps `bad` into `V` (`card = k - 1`).
    intro S hS
    have hScard : #S = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    obtain ⟨hm₀_gt, hm₀_min⟩ := hfirstBad_spec S hS
    set m₀ := firstBad S
    have hstep := card_filter_le_step S m₀
    have hexact : 2 * #(S.filter (· ≤ m₀)) = m₀.val + 2 := by
      split_ifs at hstep with hpos
      · have hprev := hm₀_min ⟨m₀.val - 1, by omega⟩ (show (⟨m₀.val - 1, by omega⟩ : Fin n) < m₀
          from by simp [Fin.lt_def]; omega)
        dsimp only at hprev
        omega
      · omega
    have hcard := card_symmDiff_Iic S m₀
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by omega⟩
  · -- Injectivity via recovery `firstLow (symmDiff S (Iic m₀)) = m₀`.
    intro S₁ hS₁ S₂ hS₂ heq
    have hrec : ∀ S ∈ bad, firstLow (symmDiff S (Finset.Iic (firstBad S))) = firstBad S := by
      intro S hS
      obtain ⟨hm₀_gt, hm₀_min⟩ := hfirstBad_spec S hS
      set m₀ := firstBad S
      have hTm₀ : 2 * #((symmDiff S (Finset.Iic m₀)).filter (· ≤ m₀)) < m₀.val + 1 := by
        have hsum := card_filter_le_symmDiff_Iic S m₀ m₀ le_rfl
        omega
      have hTne : (Finset.univ.filter fun m : Fin n =>
          2 * #((symmDiff S (Finset.Iic m₀)).filter (· ≤ m)) < m.val + 1).Nonempty :=
        ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hTm₀⟩⟩
      simp only [firstLow, hTne, ↓reduceDIte]
      apply le_antisymm
      · exact Finset.min'_le _ m₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hTm₀⟩)
      · rw [Finset.le_min'_iff]
        intro m hm
        have hmlt := (Finset.mem_filter.mp hm).2
        by_contra hlt
        push Not at hlt
        have hsum := card_filter_le_symmDiff_Iic S m₀ m (le_of_lt hlt)
        have hprev := hm₀_min m hlt
        omega
    have hm_eq : firstBad S₁ = firstBad S₂ := by
      rw [← hrec S₁ hS₁, heq, hrec S₂ hS₂]
    have := congrArg (fun X => symmDiff X (Finset.Iic (firstBad S₁))) heq
    simpa [hm_eq, symmDiff_symmDiff_cancel_right] using this
  · -- Surjectivity onto `V`: for `T ∈ V`, `S := symmDiff T (Iic (firstLow T)) ∈ bad`.
    intro T hT
    have hTne := hV_ne T hT
    have hTcard : #T = k - 1 := (Finset.mem_powersetCard.mp hT).2
    set m₀ := firstLow T
    have hm₀_mem : m₀ ∈ Finset.univ.filter fun m : Fin n =>
        2 * #(T.filter (· ≤ m)) < m.val + 1 := by
      simp only [m₀, firstLow, hTne, ↓reduceDIte]
      exact Finset.min'_mem _ hTne
    have hm₀_lt : 2 * #(T.filter (· ≤ m₀)) < m₀.val + 1 := (Finset.mem_filter.mp hm₀_mem).2
    have hm₀_min : ∀ m : Fin n, m < m₀ → m.val + 1 ≤ 2 * #(T.filter (· ≤ m)) := by
      intro m hlt
      by_contra hlt'
      push Not at hlt'
      have hle : m₀ ≤ m := by
        simp only [m₀, firstLow, hTne, ↓reduceDIte]
        exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt'⟩)
      exact not_le_of_gt hlt hle
    have hprev_ge : m₀.val ≤ 2 * #(T.filter (· ≤ m₀)) := by
      by_cases hpos : 0 < m₀.val
      · let m' : Fin n := ⟨m₀.val - 1, by omega⟩
        have hlt : m' < m₀ := by simp [m', Fin.lt_def]; omega
        have hge := hm₀_min m' hlt
        have hmono : #(T.filter (· ≤ m')) ≤ #(T.filter (· ≤ m₀)) :=
          Finset.card_le_card fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2 (le_of_lt hlt)⟩
        dsimp only [m'] at hge hmono
        omega
      · omega
    have hexact : 2 * #(T.filter (· ≤ m₀)) = m₀.val := by omega
    have hScard : #(symmDiff T (Finset.Iic m₀)) = k := by
      have hcard := card_symmDiff_Iic T m₀
      omega
    have hSm₀ : m₀.val + 1 < 2 * #((symmDiff T (Finset.Iic m₀)).filter (· ≤ m₀)) := by
      have hsum := card_filter_le_symmDiff_Iic T m₀ m₀ le_rfl
      omega
    have hSbad : symmDiff T (Finset.Iic m₀) ∈ bad := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hScard⟩, fun hbal => ?_⟩
      exact not_le_of_gt hSm₀ (hbal m₀)
    have hSne : (Finset.univ.filter fun m : Fin n =>
        m.val + 1 < 2 * #((symmDiff T (Finset.Iic m₀)).filter (· ≤ m))).Nonempty :=
      ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hSm₀⟩⟩
    have hfirst : firstBad (symmDiff T (Finset.Iic m₀)) = m₀ := by
      simp only [firstBad, hSne, ↓reduceDIte]
      apply le_antisymm
      · exact Finset.min'_le _ m₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hSm₀⟩)
      · rw [Finset.le_min'_iff]
        intro m hm
        have hmgt := (Finset.mem_filter.mp hm).2
        by_contra hlt
        push Not at hlt
        have hsum := card_filter_le_symmDiff_Iic T m₀ m (le_of_lt hlt)
        have hge := hm₀_min m hlt
        omega
    refine ⟨symmDiff T (Finset.Iic m₀), hSbad, ?_⟩
    rw [hfirst]
    exact symmDiff_symmDiff_cancel_right (Finset.Iic m₀) T

/-- Every ballot `k`-subset `S ⊆ Fin n` (`2 * k ≤ n`) admits an explicit left-matching
`pair : Fin k ⊕ Fin k ↪ Fin n` whose right image is `S` and `pair (.inl j) < pair (.inr j)`
for all `j`, constructed simply by pairing the `j`-th element of `Sᶜ` with the `j`-th element
of `S`. -/
private theorem exists_leftMatching_of_ballot {n k : ℕ} (hn : 2 * k ≤ n)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n k) :
    ∃ pair : Fin k ⊕ Fin k ↪ Fin n,
      Finset.univ.image (fun j => pair (.inr j)) = S ∧
      ∀ j : Fin k, pair (.inl j) < pair (.inr j) := by
  have hScard : #S = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hbal : IsBallotSubset S := (Finset.mem_filter.mp hS).2
  have hCcard : #Sᶜ = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  let b : Fin k ↪o Fin n := S.orderEmbOfFin hScard
  let c : Fin (n - k) ↪o Fin n := Sᶜ.orderEmbOfFin hCcard
  let a : Fin k → Fin n := fun j => c ⟨j.val, by omega⟩
  have ha_mem : ∀ j, a j ∈ Sᶜ := fun j => Finset.orderEmbOfFin_mem Sᶜ hCcard ⟨j.val, by omega⟩
  have hb_mem : ∀ j, b j ∈ S := fun j => Finset.orderEmbOfFin_mem S hScard j
  have ha_inj : Function.Injective a := fun i j h => by
    have h' := c.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h')
  have hinj : Function.Injective (Sum.elim a b) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (ha_inj h)
    · dsimp only [Sum.elim] at h
      exact absurd (h ▸ ha_mem i) (by simpa using hb_mem j)
    · dsimp only [Sum.elim] at h
      exact absurd (h.symm ▸ ha_mem j) (by simpa using hb_mem i)
    · exact congrArg Sum.inr (b.injective h)
  refine ⟨⟨Sum.elim a b, hinj⟩, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact hb_mem j
    · intro hx
      have hx' : x ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact hx'
  · intro j
    change a j < b j
    -- Count `S.filter (· ≤ b j)` = `j + 1` and `Sᶜ.filter (· < b j)` ≥ `j + 1`.
    have hSfilt : S.filter (· ≤ b j) = (Finset.univ.filter (· ≤ j)).image b := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxS, hxle⟩
        have hx' : x ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hxS
        obtain ⟨i, rfl⟩ := hx'
        exact ⟨i, b.le_iff_le.mp hxle, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hb_mem i, b.le_iff_le.mpr hi⟩
    have hScard_le : #(S.filter (· ≤ b j)) = j.val + 1 := by
      rw [hSfilt, Finset.card_image_of_injective _ b.injective]
      have : (Finset.univ.filter (· ≤ j) : Finset (Fin k)) = Finset.Iic j := by ext; simp
      rw [this, Fin.card_Iic]
    have hbalj := hbal (b j)
    rw [hScard_le] at hbalj
    -- Every `x ∈ Sᶜ` with `x ≤ b j` satisfies `x < b j`, giving at least `j + 1` elements.
    have hCge : j.val + 1 ≤ #(Sᶜ.filter (· < b j)) := by
      have hdisj : Disjoint (S.filter (· ≤ b j)) (Sᶜ.filter (· < b j)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
      have hunion : S.filter (· ≤ b j) ∪ Sᶜ.filter (· < b j) = Finset.Iic (b j) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iic]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact h
          · exact le_of_lt h
        · intro hxle
          by_cases hxS : x ∈ S
          · exact Or.inl ⟨hxS, hxle⟩
          · refine Or.inr ⟨hxS, lt_of_le_of_ne hxle ?_⟩
            intro h; exact hxS (h ▸ hb_mem j)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Fin.card_Iic, hScard_le] at htot
      omega
    -- If `b j ≤ a j`, every `x ∈ Sᶜ.filter (· < b j)` has `x < c ⟨j, _⟩`, giving at most `j` items.
    by_contra hle
    push Not at hle
    have hsub : Sᶜ.filter (· < b j) ⊆
        (Finset.univ.filter (fun i : Fin (n - k) => i.val < j.val)).image c := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx' : x ∈ Set.range c := by rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨i, rfl⟩ := hx'
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      have hlt : c i < c ⟨j.val, by omega⟩ := lt_of_lt_of_le hx.2 hle
      exact c.lt_iff_lt.mp hlt
    have hCle : #(Sᶜ.filter (· < b j)) ≤ j.val := by
      calc #(Sᶜ.filter (· < b j))
          ≤ #((Finset.univ.filter (fun i : Fin (n - k) => i.val < j.val)).image c) :=
            Finset.card_le_card hsub
        _ ≤ #(Finset.univ.filter (fun i : Fin (n - k) => i.val < j.val)) := Finset.card_image_le
        _ ≤ j.val := by
            have hinj' : Set.InjOn (fun i : Fin (n - k) => i.val)
                (Finset.univ.filter (fun i : Fin (n - k) => i.val < j.val) : Set (Fin (n - k))) :=
              fun _ _ _ _ h => Fin.ext h
            have himg : (Finset.univ.filter (fun i : Fin (n - k) => i.val < j.val)).image
                Fin.val ⊆ Finset.range j.val := by
              intro m hm
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            rw [← Finset.card_image_of_injOn hinj']
            exact (Finset.card_le_card himg).trans (by simp)
    omega

private noncomputable def indicatorMonom {n : ℕ} (T : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ T, Finsupp.single i 1

private theorem indicatorMonom_injective {n : ℕ} :
    Function.Injective (indicatorMonom (n := n)) := by
  intro T₁ T₂ heq
  ext i
  have h := congrArg (fun f : Fin n →₀ ℕ => (Finsupp.applyAddHom i) f) heq
  simp only [indicatorMonom, map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply,
    Finset.sum_boole, Nat.cast_id, Finset.filter_eq'] at h
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp_all

private def indexSum {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  ∑ i ∈ T, i.val

private theorem polytabloid_coeff_leading {K : Type*} [Field K] {n k : ℕ}
    (pair : Fin k ⊕ Fin k ↪ Fin n) (S : Finset (Fin n))
    (hS : Finset.univ.image (fun j => pair (.inr j)) = S)
    (hlt : ∀ j : Fin k, pair (.inl j) < pair (.inr j)) :
    let v : MvPolynomial (Fin n) K :=
      ∏ j : Fin k, (X (pair (.inr j)) - X (pair (.inl j)))
    v.coeff (indicatorMonom S) = 1 ∧
      ∀ T : Finset (Fin n), indexSum S ≤ indexSum T → T ≠ S →
        v.coeff (indicatorMonom T) = 0 := by
  intro v
  have hexpand : v = ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset,
      ((-1 : K) ^ #(Finset.univ \ U)) •
        monomial (indicatorMonom (U.image (fun j => pair (.inr j)) ∪
          (Finset.univ \ U).image (fun j => pair (.inl j)))) (1 : K) := by
    have h1 : v = ∏ j ∈ (Finset.univ : Finset (Fin k)),
        (X (pair (.inr j)) + (-X (pair (.inl j)) : MvPolynomial (Fin n) K)) := by
      refine Finset.prod_congr rfl fun j _ => by rw [sub_eq_add_neg]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hneg : ∀ (W : Finset (Fin k)),
        (∏ j ∈ W, (-X (pair (.inl j)) : MvPolynomial (Fin n) K)) =
          ((-1 : K) ^ #W) • ∏ j ∈ W, X (pair (.inl j)) := fun W => by
      induction W using Finset.induction_on with
      | empty => simp
      | insert j W hj ih =>
        rw [Finset.prod_insert hj, ih, Finset.card_insert_of_notMem hj, pow_succ',
          Finset.prod_insert hj, neg_mul, mul_smul_comm, ← neg_smul, neg_one_mul]
    rw [hneg, mul_smul_comm]
    congr 1
    have hdisj : Disjoint (U.image (fun j => pair (.inr j)))
        ((Finset.univ \ U).image (fun j => pair (.inl j))) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, h2'⟩ := Finset.mem_image.mp h2
      cases pair.injective h2'
    have hprod : ∀ (W : Finset (Fin k)) (f : Fin k → Fin n), Function.Injective f →
        (∏ j ∈ W, (X (f j) : MvPolynomial (Fin n) K)) =
          monomial (indicatorMonom (W.image f)) 1 := fun W f hf => by
      rw [indicatorMonom, Finset.sum_image (fun _ _ _ _ h => hf h), monomial_sum_one]
      refine Finset.prod_congr rfl fun j _ => by simp [X]
    rw [hprod U (fun j => pair (.inr j)) (fun _ _ h => Sum.inr.inj (pair.injective h)),
      hprod (Finset.univ \ U) (fun j => pair (.inl j))
        (fun _ _ h => Sum.inl.inj (pair.injective h)),
      monomial_mul_monomial, mul_one, indicatorMonom, indicatorMonom, ← Finset.sum_union hdisj]
    rfl
  have hwt_lt : ∀ U ∈ (Finset.univ : Finset (Fin k)).powerset, U ≠ Finset.univ →
      indexSum (U.image (fun j => pair (.inr j)) ∪
        (Finset.univ \ U).image (fun j => pair (.inl j))) < indexSum S := by
    intro U hU hne
    have hdisj : Disjoint (U.image (fun j => pair (.inr j)))
        ((Finset.univ \ U).image (fun j => pair (.inl j))) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, h2'⟩ := Finset.mem_image.mp h2
      cases pair.injective h2'
    have hR : indexSum (U.image (fun j => pair (.inr j)) ∪
        (Finset.univ \ U).image (fun j => pair (.inl j))) =
        (∑ j ∈ U, (pair (.inr j)).val) + ∑ j ∈ Finset.univ \ U, (pair (.inl j)).val := by
      simp only [indexSum, Finset.sum_union hdisj]
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (pair.injective h)),
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (pair.injective h))]
    have hSsum : indexSum S =
        (∑ j ∈ U, (pair (.inr j)).val) + ∑ j ∈ Finset.univ \ U, (pair (.inr j)).val := by
      rw [← hS, indexSum,
        Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (pair.injective h)),
        ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hU)]
    have hdiff_ne : (Finset.univ \ U).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) hsub)
    rw [hR, hSsum]
    have hstrict : ∑ j ∈ Finset.univ \ U, (pair (.inl j)).val <
        ∑ j ∈ Finset.univ \ U, (pair (.inr j)).val :=
      Finset.sum_lt_sum_of_nonempty hdiff_ne fun j _ => hlt j
    omega
  constructor
  · rw [hexpand, coeff_sum, Finset.sum_eq_single Finset.univ]
    · simp [hS]
    · intro U hU hne
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
      have hne_mon : indicatorMonom (U.image (fun j => pair (.inr j)) ∪
          (Finset.univ \ U).image (fun j => pair (.inl j))) ≠ indicatorMonom S := fun h => by
        have hEq := indicatorMonom_injective h
        exact lt_irrefl (indexSum S) (hEq ▸ hwt_lt U hU hne)
      simp [hne_mon]
    · intro hmem; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) hmem
  · intro T hle hTne
    rw [hexpand, coeff_sum]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
    by_cases hUuniv : U = Finset.univ
    · subst hUuniv
      have hne_mon : indicatorMonom S ≠ indicatorMonom T := fun h =>
        hTne (indicatorMonom_injective h).symm
      simp [hS, hne_mon]
    · have hne_mon : indicatorMonom (U.image (fun j => pair (.inr j)) ∪
          (Finset.univ \ U).image (fun j => pair (.inl j))) ≠ indicatorMonom T := fun h => by
        have hEq := indicatorMonom_injective h
        have hltU := hwt_lt U hU hUuniv
        rw [hEq] at hltU
        omega
      simp [hne_mon]

/-- **All-characteristic partial-derivative lower bound for `esymm`:** for every field `K` (of
arbitrary characteristic, including `ZMod 2`) and all `1 ≤ k`, `2 * k ≤ n`, the `k`-th order
partial derivatives of `esymm (Fin n) K (2 * k)` span at least `n.choose k - n.choose (k - 1)`
dimensions. -/
theorem choose_sub_le_rank_partialDerivatives_esymm {K : Type*} [Field K] {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((n.choose k - n.choose (k - 1) : ℕ) : Cardinal) ≤
      (partialDerivatives k (esymm (Fin n) K (2 * k))).rank := by
  classical
  let B := ballotSubsets n k
  choose pair hpair_img hpair_lt using fun S : B => exists_leftMatching_of_ballot hn S.property
  let v : B → LinearMap.range (partialDerivatives k (esymm (Fin n) K (2 * k))) := fun S =>
    ⟨∏ j : Fin k, (X (pair S (.inr j)) - X (pair S (.inl j))),
      esymm_polytabloid_mem_partialDerivatives (pair S)⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let supp := Finset.univ.filter fun S : B => c S ≠ 0
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨S, hS⟩ := hne
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image supp (fun S : B => indexSum S.val)
      hsupp_ne
    have hzero : (∑ S : B, c S • (v S).val).coeff (indicatorMonom S₀.val) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa using congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (indicatorMonom S₀.val)) hval
    rw [coeff_sum] at hzero
    have hsingle : (∑ S : B, (c S • (v S).val).coeff (indicatorMonom S₀.val)) = c S₀ := by
      rw [Finset.sum_eq_single S₀]
      · have hlead := (polytabloid_coeff_leading (K := K) (pair S₀) S₀.val (hpair_img S₀)
          (hpair_lt S₀)).1
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hlead, mul_one]
      · intro S _ hSne
        by_cases hcS : c S = 0
        · simp [hcS]
        · have hSsupp : S ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩
          have hle := hS₀_max S hSsupp
          have hSval_ne : S₀.val ≠ S.val := fun h => hSne (Subtype.ext h.symm)
          have h0 := (polytabloid_coeff_leading (K := K) (pair S) S.val (hpair_img S)
            (hpair_lt S)).2 S₀.val hle hSval_ne
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, h0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ S₀) hmem
    rw [hsingle] at hzero
    exact (Finset.mem_filter.mp hS₀_mem).2 hzero
  have hcard := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_coe, card_ballotSubsets hk hn, Cardinal.lift_natCast,
    Cardinal.lift_uzero] at hcard
  exact hcard

end BallotRank

end MvPolynomial

/-! ### Exponential `DepthThree` lower bound vs. Ben-Or `(n + 1)`-gate upper bound -/

namespace Cslib.Circuits.DepthThree

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- **All-characteristic product-gate lower bound for `esymm`:** any depth-three circuit with
product fan-in at most `d` computing `esymm (Fin n) K (2 * k)` (`1 ≤ k`, `2 * k ≤ n`) over any
field `K` satisfies `n.choose k - n.choose (k - 1) ≤ d.choose k * cost`. -/
theorem choose_sub_le_mul_cost_esymm {n k d m : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (c : Circuit (SumOfTerms.signature (Term K (Fin n) d)) 0 m) (j : Fin m)
    (hcompute : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
      esymm (Fin n) K (2 * k)) :
    n.choose k - n.choose (k - 1) ≤ d.choose k * c.program.cost SumOfTerms.termCost := by
  have h := rank_partialDerivatives_le_mul_cost c k j
  rw [hcompute] at h
  exact_mod_cast (MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm hk hn).trans h

private theorem two_pow_mul_choose_le_choose_four :
    ∀ k : ℕ, 2 ^ k * (2 * k).choose k ≤ (4 * k).choose k
  | 0 => by simp
  | k + 1 => by
    have ih := two_pow_mul_choose_le_choose_four k
    have hfac4 : (4 * (k + 1)).choose (k + 1) * (k + 1).factorial * (3 * (k + 1)).factorial =
        (4 * (k + 1)).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 4 * (k + 1) by omega)
      simpa only [show 4 * (k + 1) - (k + 1) = 3 * (k + 1) by omega] using h
    have hfac4' : (4 * k).choose k * k.factorial * (3 * k).factorial = (4 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 4 * k by omega)
      simpa only [show 4 * k - k = 3 * k by omega] using h
    have h4 : (k + 1) * (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (4 * (k + 1)).choose (k + 1) =
        (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).choose k := by
      apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (3 * k)))
      have h3f : (3 * (k + 1)).factorial =
          (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
        rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      have h4f : (4 * (k + 1)).factorial =
          (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).factorial := by
        rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 3 = (4 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 2 = (4 * k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      have hkf : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      calc (k + 1) * (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (4 * (k + 1)).choose (k + 1) *
              (k.factorial * (3 * k).factorial)
          = (4 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) *
              ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial) := by ring
        _ = (4 * (k + 1)).factorial := by rw [← hkf, ← h3f, hfac4]
        _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).factorial := h4f
        _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
              ((4 * k).choose k * k.factorial * (3 * k).factorial) := by rw [hfac4']
        _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).choose k *
              (k.factorial * (3 * k).factorial) := by ring
    have h2 : (k + 1) * (k + 1) * (2 * (k + 1)).choose (k + 1) =
        (2 * k + 2) * (2 * k + 1) * (2 * k).choose k := by
      apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k))
      have hfac2 : (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial =
          (2 * (k + 1)).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
        simpa only [show 2 * (k + 1) - (k + 1) = k + 1 by omega] using h
      have hfac2' : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        simpa only [show 2 * k - k = k by omega] using h
      have h2f : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hkf : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      calc (k + 1) * (k + 1) * (2 * (k + 1)).choose (k + 1) * (k.factorial * k.factorial)
          = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by
            ring
        _ = (2 * (k + 1)).factorial := by rw [← hkf, hfac2]
        _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := h2f
        _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by
            rw [hfac2']
        _ = (2 * k + 2) * (2 * k + 1) * (2 * k).choose k * (k.factorial * k.factorial) := by ring
    let D := (k + 1) * (k + 1) * (3 * k + 1) * (3 * k + 2) * (3 * k + 3)
    have hD : 0 < D := by positivity
    apply Nat.le_of_mul_le_mul_left _ hD
    have hcoeff : 2 * (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (2 * k + 2) * (2 * k + 1) ≤
        (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) := by
      have hcore : 3 * (3 * k + 1) * (3 * k + 2) ≤ 2 * (4 * k + 3) * (4 * k + 1) := by nlinarith
      have hmul := Nat.mul_le_mul_left (4 * (k + 1) * (k + 1) * (2 * k + 1)) hcore
      calc 2 * (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (2 * k + 2) * (2 * k + 1)
          = 4 * (k + 1) * (k + 1) * (2 * k + 1) * (3 * (3 * k + 1) * (3 * k + 2)) := by ring
        _ ≤ 4 * (k + 1) * (k + 1) * (2 * k + 1) * (2 * (4 * k + 3) * (4 * k + 1)) := hmul
        _ = (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) := by ring
    calc D * (2 ^ (k + 1) * (2 * (k + 1)).choose (k + 1))
        = (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * 2 * 2 ^ k *
            ((k + 1) * (k + 1) * (2 * (k + 1)).choose (k + 1)) := by
          dsimp only [D]; rw [pow_succ']; ring
      _ = 2 * (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (2 * k + 2) * (2 * k + 1) *
            (2 ^ k * (2 * k).choose k) := by rw [h2]; ring
      _ ≤ (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).choose k :=
            Nat.mul_le_mul hcoeff ih
      _ = (k + 1) * ((4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).choose k) := by
            ring
      _ = D * (4 * (k + 1)).choose (k + 1) := by rw [← h4]; dsimp only [D]; ring

/-- **Exponential homogeneous depth-three lower bound on `esymm` (all characteristics):** for every
`k ≥ 1` and every field `K`, any depth-three circuit of product fan-in at most `2 * k` (including
every homogeneous depth-three circuit) computing `esymm (Fin (4 * k)) K (2 * k)` needs at least
`2 ^ (k - 1)` product gates. -/
theorem two_pow_pred_le_cost_esymm {k m : ℕ} (hk : 1 ≤ k)
    (c : Circuit (SumOfTerms.signature (Term K (Fin (4 * k)) (2 * k))) 0 m) (j : Fin m)
    (hcompute : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
      esymm (Fin (4 * k)) K (2 * k)) :
    2 ^ (k - 1) ≤ c.program.cost SumOfTerms.termCost := by
  have hlb := choose_sub_le_mul_cost_esymm hk (by omega) c j hcompute
  have hbinom := two_pow_mul_choose_le_choose_four k
  -- `(3 * k + 1) * C(4k, k - 1) = k * C(4k, k)`, so `C(4k, k) ≤ 2 * (C(4k, k) - C(4k, k - 1))`.
  have hrel : (3 * k + 1) * (4 * k).choose (k - 1) = k * (4 * k).choose k := by
    have h := Nat.choose_succ_right_eq (4 * k) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have h4k : 4 * k - (k - 1) = 3 * k + 1 := by omega
    rw [hk1, h4k] at h
    linarith
  have hhalf : (4 * k).choose k ≤ 2 * ((4 * k).choose k - (4 * k).choose (k - 1)) := by
    have hle : (4 * k).choose (k - 1) ≤ (4 * k).choose k := by nlinarith
    have hadd : ((4 * k).choose k - (4 * k).choose (k - 1)) + (4 * k).choose (k - 1) =
        (4 * k).choose k := Nat.sub_add_cancel hle
    nlinarith
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpos : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  have hmul : (2 * k).choose k * 2 ^ (k - 1) ≤
      (2 * k).choose k * c.program.cost SumOfTerms.termCost := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-! ### Ben-Or's `(n + 1)`-product-gate non-homogeneous depth-three upper bound and separation -/

/-- Recursive `SumOfTerms` circuit summing `m + 1` dictionary terms using `m + 1` term gates. -/
private def sumTermsCircuit {T : Type*} :
    ∀ (m : ℕ), (Fin (m + 1) → T) → Circuit (SumOfTerms.signature T) 0 1
  | 0, f => Circuit.oneGate (.term (f 0)) Fin.elim0
  | m + 1, f =>
    let prev := sumTermsCircuit m (fun i => f i.castSucc)
    let p1 := prev.program.gate ⟨.term (f (Fin.last (m + 1))), Fin.elim0⟩
    let p2 := p1.gate ⟨.add, ![Wire.Renaming.castSucc (prev.outputs 0), .gate (Fin.last prev.size)]⟩
    { size := prev.size + 2, program := p2, outputs := ![.gate (Fin.last (prev.size + 1))] }

private theorem eval_sumTermsCircuit {T V : Type*} [AddCommMonoid V] (value : T → V) :
    ∀ (m : ℕ) (f : Fin (m + 1) → T),
      (sumTermsCircuit m f).eval (SumOfTerms.interpretation value) Fin.elim0 0 =
        ∑ i : Fin (m + 1), value (f i)
  | 0, f => by
    simp [sumTermsCircuit, Circuit.eval_oneGate]
  | m + 1, f => by
    let prev := sumTermsCircuit m (fun i => f i.castSucc)
    have ih := eval_sumTermsCircuit value m (fun i => f i.castSucc)
    change ((prev.program.gate ⟨.term (f (Fin.last (m + 1))), Fin.elim0⟩).gate
        ⟨.add, ![Wire.Renaming.castSucc (prev.outputs 0), .gate (Fin.last prev.size)]⟩).trace
        (SumOfTerms.interpretation value) Fin.elim0 (.gate (Fin.last (prev.size + 1))) = _
    rw [Program.trace_gate_last]
    simp only [SumOfTerms.interpretation_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Program.trace_gate_last, SumOfTerms.interpretation_term, Wire.Renaming.castSucc_apply]
    rw [Program.trace_gate_castSucc]
    change prev.eval (SumOfTerms.interpretation value) Fin.elim0 0 +
      value (f (Fin.last (m + 1))) = _
    rw [ih]
    exact (Fin.sum_univ_castSucc (fun i => value (f i))).symm

private theorem cost_sumTermsCircuit {T : Type*} :
    ∀ (m : ℕ) (f : Fin (m + 1) → T),
      (sumTermsCircuit m f).program.cost SumOfTerms.termCost = m + 1
  | 0, f => by
    simp [sumTermsCircuit, Circuit.oneGate, Program.cost_gate]
  | m + 1, f => by
    have ih := cost_sumTermsCircuit m (fun i => f i.castSucc)
    simp only [sumTermsCircuit, Program.cost_gate, SumOfTerms.dictionaryCost_add,
      SumOfTerms.dictionaryCost_term]
    omega

/-- **Ben-Or's `(n + 1)`-product-gate non-homogeneous depth-three upper bound:** over any field `K`
with at least `n + 1` distinct elements `α : Fin (n + 1) ↪ K`, every elementary symmetric polynomial
`esymm (Fin n) K d` (`d ≤ n`) is computed by a depth-three circuit of product fan-in `n` with at
most `n + 1` product gates (an unpublished observation of Michael Ben-Or; see
[ShpilkaWigderson2001] and [Saptharishi2026Survey]). -/
theorem exists_cost_le_succ_esymm_benOr {n d : ℕ} (hd : d ≤ n) (α : Fin (n + 1) ↪ K) :
    ∃ c : Circuit (SumOfTerms.signature (Term K (Fin n) n)) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 = esymm (Fin n) K d ∧
      c.program.cost SumOfTerms.termCost ≤ n + 1 := by
  classical
  cases n with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨Circuit.oneGate (.term ⟨Fin.elim0, Fin.elim0⟩) Fin.elim0, ?_, ?_⟩
    · simp [Circuit.eval_oneGate, Term.polynomial, MvPolynomial.esymm_zero]
    · simp [Circuit.oneGate, Program.cost_gate]
  | succ n' =>
    let N := n' + 1
    let c : Fin (N + 1) → K := fun j => (Lagrange.basis Finset.univ α j).coeff (N - d)
    have hlag : ∀ r ≤ N,
        ∑ j : Fin (N + 1), c j * (α j) ^ (N - r) = if r = d then 1 else 0 := by
      intro r hr
      have hdeg : ((Polynomial.X : Polynomial K) ^ (N - r)).degree <
          #(Finset.univ : Finset (Fin (N + 1))) := by
        rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast (show N - r < N + 1 by omega)
      have hint := Lagrange.eq_interpolate (s := Finset.univ) (v := α)
        (f := (Polynomial.X : Polynomial K) ^ (N - r))
        (Set.injOn_of_injective α.injective) hdeg
      have hcoeff := congrArg (fun p : Polynomial K => p.coeff (N - d)) hint
      simp only [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul] at hcoeff
      have hsum : ∑ j : Fin (N + 1), c j * (α j) ^ (N - r) =
          ∑ j : Fin (N + 1), (α j) ^ (N - r) * c j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hsum, ← hcoeff]
      have hiff : N - d = N - r ↔ r = d := by omega
      simp [hiff]
    -- Encode `C (c j) * ∏ i : Fin N, (X i + C (α j))` as a single `DepthThree.Term K (Fin N) N`.
    let benOrTerm (j : Fin (N + 1)) : Term K (Fin N) N :=
      { coefficients := fun i => if i = 0 then Pi.single 0 (c j) else Pi.single i 1
        constants := fun i => if i = 0 then c j * α j else α j }
    have hterm_poly : ∀ j : Fin (N + 1),
        (benOrTerm j).polynomial = C (c j) * ∏ i : Fin N, (X i + C (α j)) := fun j => by
      simp only [Term.polynomial, benOrTerm]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : (∑ v : Fin N, (if (0 : Fin N) = 0 then (Pi.single (0 : Fin N) (c j) : Fin N → K)
          else Pi.single 0 1) v • X v + C (if (0 : Fin N) = 0 then c j * α j else α j)) =
          C (c j) * (X 0 + C (α j)) := by
        simp [Pi.single_apply, Finset.sum_ite_eq', smul_eq_C_mul, mul_add]
      have hrest : ∀ i : Fin n',
          (∑ v : Fin N, (if i.succ = 0 then (Pi.single (0 : Fin N) (c j) : Fin N → K)
            else Pi.single i.succ 1) v • X v +
            C (if i.succ = 0 then c j * α j else α j)) = X i.succ + C (α j) := fun i => by
        simp [Fin.succ_ne_zero i, Pi.single_apply, Finset.sum_ite_eq']
      rw [h0, Finset.prod_congr rfl (fun i _ => hrest i), mul_assoc]
    have hvieta : ∀ j : Fin (N + 1),
        (∏ i : Fin N, (X i + C (α j))) =
          ∑ r ∈ Finset.range (N + 1), esymm (Fin N) K r * C ((α j) ^ (N - r)) := fun j => by
      have hv := congrArg (Polynomial.eval (C (α j)))
        (MvPolynomial.prod_C_add_X_eq_sum_esymm K (Fin N))
      simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Fintype.card_fin] at hv
      have hcomm : (∏ i : Fin N, (X i + C (α j))) = ∏ i : Fin N, (C (α j) + X i) :=
        Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, hv]
      refine Finset.sum_congr rfl fun r _ => by rw [map_pow]
    refine ⟨sumTermsCircuit N benOrTerm, ?_, ?_⟩
    · rw [eval_sumTermsCircuit]
      simp_rw [hterm_poly, hvieta, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r ∈ Finset.range (N + 1),
          (∑ j : Fin (N + 1), C (c j) * (esymm (Fin N) K r * C ((α j) ^ (N - r)))) =
            if r = d then esymm (Fin N) K d else 0 := fun r hr => by
        have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hfac : (∑ j : Fin (N + 1), C (c j) * (esymm (Fin N) K r * C ((α j) ^ (N - r)))) =
            esymm (Fin N) K r * C (∑ j : Fin (N + 1), c j * (α j) ^ (N - r)) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        rw [hfac, hlag r hrle]
        split_ifs with h
        · subst h; simp
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp [hd, N]
    · rw [cost_sumTermsCircuit]

/-- **Unconditional exponential homogeneous vs. non-homogeneous depth-three separation:** for every
`k ≥ 1`, every field `K`, and any `4 * k + 1` distinct field elements `α : Fin (4 * k + 1) ↪ K`,
computing `esymm (Fin (4 * k)) K (2 * k)` requires at least `2 ^ (k - 1)` product gates at product
fan-in `2 * k` (covering all homogeneous depth-three circuits), yet admits a non-homogeneous
depth-three circuit of product fan-in `4 * k` using at most `4 * k + 1` product gates. -/
theorem esymm_depthThree_separation {k : ℕ} (hk : 1 ≤ k) (α : Fin (4 * k + 1) ↪ K) :
    (∀ {m : ℕ} (c : Circuit (SumOfTerms.signature (Term K (Fin (4 * k)) (2 * k))) 0 m) (j : Fin m),
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
        esymm (Fin (4 * k)) K (2 * k) →
      2 ^ (k - 1) ≤ c.program.cost SumOfTerms.termCost) ∧
    (∃ c : Circuit (SumOfTerms.signature (Term K (Fin (4 * k)) (4 * k))) 0 1,
      c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 0 =
        esymm (Fin (4 * k)) K (2 * k) ∧
      c.program.cost SumOfTerms.termCost ≤ 4 * k + 1) :=
  ⟨fun c j h => two_pow_pred_le_cost_esymm hk c j h,
    exists_cost_le_succ_esymm_benOr (by omega) α⟩

end Cslib.Circuits.DepthThree
