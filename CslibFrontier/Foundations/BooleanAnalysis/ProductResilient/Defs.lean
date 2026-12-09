/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.ProductResilient.Expansion
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Product resilience, NPN equivalence, and canonical predicates

This module defines product `r`-resilience on `BitString k` under heterogeneous product-Bernoulli
distributions `⨂_{i : Fin k} Ber(p_i)`, NPN equivalence (input permutations, input negations,
and output negation), the canonical predicates (`parity k`, `paddedParity k`, `goldreichPred2 k`,
and the `4`-variable predicate `tt0x19e1`), and the exact solution manifolds of product
`(k - 2)`-resilience for the three canonical classes.

## Main definitions

* `Cslib.BitString.IsProductResilient`: product `r`-resilience of `f : BooleanFunction k` at
  `p : Fin k → I` (`E_{μ_p}[signVal (f x) * chi ℝ T x] = 0` for all `|T| ≤ r`).
* `Cslib.BitString.NpnEquiv`: equivalence of `k`-variable Boolean functions up to input
  permutations, input negations, and output negation, with bias transport
  `Cslib.BitString.npnPushBias`.
* `Cslib.BitString.paddedParity`, `Cslib.BitString.goldreichPred2`, `Cslib.BitString.tt0x19e1`:
  padded `(k - 1)`-parity, the Goldreich `P_{k - 2, 2}` predicate, and the `4`-variable function
  `0x19e1`.

## Main results

* `Cslib.BitString.isProductResilient_npn`: NPN invariance of product `r`-resilience with explicit
  parameter transport `Cslib.BitString.npnPushBias`.
* `Cslib.BitString.isProductResilient_parity_iff`,
  `Cslib.BitString.isProductResilient_paddedParity_iff`,
  `Cslib.BitString.isProductResilient_goldreichPred2_iff`: exact solution manifolds on `[0, 1]^k`
  for `parity k`, `paddedParity k`, and `goldreichPred2 k`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability.PMF
open scoped BigOperators unitInterval

section CoreDefs

/-- A `k`-variable Boolean function `f : BooleanFunction k` is **product `r`-resilient** at
`p : Fin k → I` if under the product distribution `PMF.pi (fun i => coin (p i))`, its sign
representation has zero correlation with every character `chi ℝ T` of cardinality `|T| ≤ r`. -/
@[expose] def IsProductResilient {k : ℕ} (p : Fin k → I) (r : ℕ)
    (f : BooleanFunction k) : Prop :=
  ∀ T : Finset (Fin k), T.card ≤ r →
    ∑ x : BitString k, ((pi fun i => coin (p i)) x).toReal * (signVal (f x) * chi ℝ T x) = 0

/-- Rewrite `IsProductResilient` in terms of `prodBernoulliAvg`. -/
theorem isProductResilient_iff_prodBernoulliAvg {k : ℕ} (p : Fin k → I) (r : ℕ)
    (f : BooleanFunction k) :
    IsProductResilient p r f ↔
      ∀ T : Finset (Fin k), T.card ≤ r →
        prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (f x) * chi ℝ T x) = 0 := by
  simp only [IsProductResilient, sum_pi_coin_mul]

/-- Two `k`-variable Boolean functions are **NPN-equivalent** if one is obtained from the other
by permuting input coordinates, negating a subset of input coordinates, and optionally negating
the output bit. -/
@[expose] def NpnEquiv {k : ℕ} (f g : BooleanFunction k) : Prop :=
  ∃ (π : Equiv.Perm (Fin k)) (a : BitString k) (b : Bool),
    ∀ x : BitString k, f x = (b ^^ g (fun i => a i ^^ x (π i)))

/-- Reflexivity of `NpnEquiv`. -/
theorem npnEquiv_refl {k : ℕ} (f : BooleanFunction k) : NpnEquiv f f :=
  ⟨Equiv.refl _, fun _ => false, false, fun x => by simp⟩

/-- Symmetry of `NpnEquiv`. -/
theorem npnEquiv_symm {k : ℕ} {f g : BooleanFunction k} (h : NpnEquiv f g) : NpnEquiv g f := by
  obtain ⟨π, a, b, hfg⟩ := h
  refine ⟨π.symm, fun i => a (π.symm i), b, fun y => ?_⟩
  have hx := hfg (fun j => a (π.symm j) ^^ y (π.symm j))
  have hid : (fun i => a i ^^ (a (π.symm (π i)) ^^ y (π.symm (π i)))) = y := by
    funext i
    simp
  rw [hid] at hx
  rw [hx]
  cases b <;> cases g y <;> rfl

/-- Transitivity of `NpnEquiv`. -/
theorem npnEquiv_trans {k : ℕ} {f g h : BooleanFunction k}
    (hfg : NpnEquiv f g) (hgh : NpnEquiv g h) : NpnEquiv f h := by
  obtain ⟨π₁, a₁, b₁, hf⟩ := hfg
  obtain ⟨π₂, a₂, b₂, hg⟩ := hgh
  refine ⟨π₂.trans π₁, fun i => a₂ i ^^ a₁ (π₂ i), b₁ ^^ b₂, fun x => ?_⟩
  rw [hf x, hg (fun j => a₁ j ^^ x (π₁ j))]
  simp only [Equiv.trans_apply, Bool.xor_assoc]

/-- `NpnEquiv` is an equivalence relation on `BooleanFunction k`. -/
theorem equivalence_npnEquiv (k : ℕ) : Equivalence (NpnEquiv (k := k)) :=
  ⟨npnEquiv_refl, npnEquiv_symm, npnEquiv_trans⟩

/-- Transport of coordinate biases `p : Fin k → I` under an input permutation `π` and input
negation mask `a : BitString k`: `y j = a j ^^ x (π j)` has bias `1 - p (π j)` when `a j` is
`true`, and `p (π j)` when `a j` is `false`. -/
def npnPushBias {k : ℕ} (π : Equiv.Perm (Fin k)) (a : BitString k)
    (p : Fin k → I) : Fin k → I :=
  fun j => if a j then unitInterval.symm (p (π j)) else p (π j)

@[simp] theorem npnPushBias_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (a : BitString k)
    (p : Fin k → I) (j : Fin k) :
    (npnPushBias π a p j : ℝ) = if a j then 1 - (p (π j) : ℝ) else (p (π j) : ℝ) := by
  dsimp only [npnPushBias]
  split_ifs <;> simp

/-- `npnPushBias` preserves membership in the open unit cube `(0, 1)^k`. -/
theorem npnPushBias_mem_Ioo_iff {k : ℕ} (π : Equiv.Perm (Fin k)) (a : BitString k)
    (p : Fin k → I) :
    (∀ j, (npnPushBias π a p j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ↔
      ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h i
    have hj := h (π.symm i)
    rw [npnPushBias_apply, π.apply_symm_apply] at hj
    split_ifs at hj
    · exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
    · exact hj
  · intro h j
    rw [npnPushBias_apply]
    split_ifs
    · exact ⟨by linarith [(h (π j)).2], by linarith [(h (π j)).1]⟩
    · exact h (π j)

/-- NPN transformation preserves product `r`-resilience while transporting `p` via
`npnPushBias π a p`. -/
theorem isProductResilient_npn {k r : ℕ} {f g : BooleanFunction k}
    {π : Equiv.Perm (Fin k)} {a : BitString k} {b : Bool}
    (hfg : ∀ x : BitString k, f x = (b ^^ g (fun i => a i ^^ x (π i))))
    (p : Fin k → I) :
    IsProductResilient p r f ↔ IsProductResilient (npnPushBias π a p) r g := by
  rw [isProductResilient_iff_prodBernoulliAvg, isProductResilient_iff_prodBernoulliAvg]
  let e : BitString k ≃ BitString k :=
    { toFun := fun x j => a j ^^ x (π j)
      invFun := fun y i => a (π.symm i) ^^ y (π.symm i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun y => funext fun j => by simp }
  have hw (x : BitString k) :
      prodBernoulliWeight (fun j => (npnPushBias π a p j : ℝ)) (e x) =
        prodBernoulliWeight (fun i => (p i : ℝ)) x := by
    dsimp only [prodBernoulliWeight]
    calc (∏ j, if e x j then (npnPushBias π a p j : ℝ) else 1 - (npnPushBias π a p j : ℝ))
        = ∏ j, if x (π j) then (p (π j) : ℝ) else 1 - (p (π j) : ℝ) := by
          refine prod_congr rfl fun j _ => ?_
          dsimp only [e]
          rw [npnPushBias_apply]
          cases ha : a j <;> cases hx : x (π j) <;> simp [ha, hx, sub_sub_cancel]
      _ = ∏ i, if x i then (p i : ℝ) else 1 - (p i : ℝ) :=
          Equiv.prod_comp π (fun i => if x i then (p i : ℝ) else 1 - (p i : ℝ))
  have hchi (T : Finset (Fin k)) (x : BitString k) :
      chi ℝ T x =
        (∏ i ∈ T, signVal (a (π.symm i))) * chi ℝ (T.map (π.symm).toEmbedding) (e x) := by
    simp only [chi_eq_prod_signVal, prod_map, Equiv.coe_toEmbedding, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    change signVal (x i) = signVal (a (π.symm i)) * signVal (a (π.symm i) ^^ x (π (π.symm i)))
    rw [π.apply_symm_apply, ← signVal_xor]
    simp
  have havg (T : Finset (Fin k)) :
      prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (f x) * chi ℝ T x) =
        signVal b * (∏ i ∈ T, signVal (a (π.symm i))) *
          prodBernoulliAvg (fun j => (npnPushBias π a p j : ℝ))
            (fun y => signVal (g y) * chi ℝ (T.map (π.symm).toEmbedding) y) := by
    dsimp only [prodBernoulliAvg]
    have hterm (x : BitString k) :
        prodBernoulliWeight (fun i => (p i : ℝ)) x * (signVal (f x) * chi ℝ T x) =
          signVal b * (∏ i ∈ T, signVal (a (π.symm i))) *
            (prodBernoulliWeight (fun j => (npnPushBias π a p j : ℝ)) (e x) *
              (signVal (g (e x)) * chi ℝ (T.map (π.symm).toEmbedding) (e x))) := by
      have hex : (fun i => a i ^^ x (π i)) = e x := rfl
      rw [hfg x, hex, signVal_xor, hchi T x, ← hw x]
      ring
    simp_rw [hterm, ← mul_sum]
    congr 1
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hc_ne (T : Finset (Fin k)) :
      signVal b * (∏ i ∈ T, signVal (a (π.symm i))) ≠ 0 := by
    refine mul_ne_zero (by cases b <;> norm_num) (prod_ne_zero_iff.mpr fun i _ => ?_)
    cases a (π.symm i) <;> norm_num
  constructor
  · intro hf T hT
    have hmap : (T.map π.toEmbedding).card ≤ r := by simpa [card_map] using hT
    have h1 := hf (T.map π.toEmbedding) hmap
    rw [havg] at h1
    have h2 := mul_eq_zero.mp h1 |>.resolve_left (hc_ne _)
    have heq : (T.map π.toEmbedding).map (π.symm).toEmbedding = T := by
      ext j
      simp
    rwa [heq] at h2
  · intro hg T hT
    rw [havg, hg (T.map (π.symm).toEmbedding) (by simpa [card_map] using hT), mul_zero]

/-- Padded `(k - 1)`-variable parity on `BitString k`: parity of all coordinates `i` with
`i.val + 1 < k` (for `k ≥ 1`, all coordinates except `Fin.last (k - 1)`). -/
@[expose] def paddedParity (k : ℕ) : BooleanFunction k :=
  fun x => parityOn (Finset.univ.filter fun i : Fin k => i.val + 1 < k) x

/-- Goldreich's predicate `P_{k - 2, 2}` on `BitString k`: parity of the first `k - 2`
coordinates XOR the conjunction of the last two coordinates `i` with `k ≤ i.val + 2`. -/
@[expose] def goldreichPred2 (k : ℕ) : BooleanFunction k :=
  fun x =>
    parityOn (Finset.univ.filter fun i : Fin k => i.val + 2 < k) x ^^
      decide (∀ i : Fin k, k ≤ i.val + 2 → x i = true)

/-- The `4`-variable Boolean function `0x19e1` with bit `m = 8 x₀ + 4 x₁ + 2 x₂ + x₃` equal to
`(0x19e1 >>> m) % 2`. -/
@[expose] def tt0x19e1 : BooleanFunction 4 :=
  fun x =>
    Nat.testBit 0x19e1
      (8 * (x 0).toNat + 4 * (x 1).toNat + 2 * (x 2).toNat + (x 3).toNat)

end CoreDefs

section CanonicalManifolds

/-- Exact solution manifold for `parity k` (`k ≥ 2`): `parity k` is product `(k - 2)`-resilient
at `p : Fin k → I` if and only if at least `k - 1` coordinates satisfy `(p i : ℝ) = 1 / 2`. -/
theorem isProductResilient_parity_iff {k : ℕ} (hk : 2 ≤ k) (p : Fin k → I) :
    IsProductResilient p (k - 2) (parity k) ↔
      k - 1 ≤ (Finset.univ.filter fun i : Fin k => (p i : ℝ) = 1 / 2).card := by
  rw [isProductResilient_iff_prodBernoulliAvg]
  have havg (T : Finset (Fin k)) :
      prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (parity k x) * chi ℝ T x) =
        ∏ i ∈ univ \ T, (1 - 2 * (p i : ℝ)) := by
    have hfun : (fun x => signVal (parity k x) * chi ℝ T x) = chi ℝ (univ \ T) := by
      funext x
      have hsymm : symmDiff univ T = univ \ T := by ext i; simp [mem_symmDiff]
      rw [parity, ← chi_eq_signVal_parityOn, chi_mul_chi, hsymm]
    rw [hfun, prodBernoulliAvg_chi]
  simp_rw [havg]
  set Z : Finset (Fin k) := univ.filter fun i => (p i : ℝ) = 1 / 2
  constructor
  · intro h
    by_contra hlt
    have hcompl_gt : 1 < (univ \ Z).card := by
      rw [card_sdiff_of_subset (subset_univ Z), card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hcompl_gt
    let T : Finset (Fin k) := (univ.erase i).erase j
    have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have hTcard : T.card ≤ k - 2 := by
      dsimp only [T]
      rw [card_erase_of_mem hj_mem, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have hdiff : univ \ T = {i, j} := by
      ext r
      by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [T, hri, hrj]
    have hzero := h T hTcard
    rw [hdiff, prod_pair hij] at hzero
    have hiZ : (p i : ℝ) ≠ 1 / 2 := fun hpi =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hpi⟩)
    have hjZ : (p j : ℝ) ≠ 1 / 2 := fun hpj =>
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j, hpj⟩)
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact hiZ (by linarith)
    · exact hjZ (by linarith)
  · intro h T hT
    have hT_le : T.card ≤ k := by simpa [Fintype.card_fin] using card_le_univ T
    have hne : ((univ \ T) ∩ Z).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (univ \ T) Z := disjoint_iff_inter_eq_empty.mpr hempty
      have hsum := card_union_of_disjoint hdisj
      have hle_univ : ((univ \ T) ∪ Z).card ≤ k := by
        simpa [Fintype.card_fin] using card_le_univ ((univ \ T) ∪ Z)
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin] at hsum
      omega
    obtain ⟨i, hi⟩ := hne
    refine prod_eq_zero (mem_inter.mp hi).1 ?_
    have hiZ : (p i : ℝ) = 1 / 2 := (mem_filter.mp (mem_inter.mp hi).2).2
    linarith

/-- Exact solution manifold for `paddedParity k` (`k ≥ 3`): `paddedParity k` is product
`(k - 2)`-resilient at `p : Fin k → I` if and only if `(p i : ℝ) = 1 / 2` for every coordinate `i`
with `i.val + 1 < k`. -/
theorem isProductResilient_paddedParity_iff {k : ℕ} (hk : 3 ≤ k) (p : Fin k → I) :
    IsProductResilient p (k - 2) (paddedParity k) ↔
      ∀ i : Fin k, i.val + 1 < k → (p i : ℝ) = 1 / 2 := by
  rw [isProductResilient_iff_prodBernoulliAvg]
  let L : Finset (Fin k) := univ.filter fun i : Fin k => i.val + 1 < k
  have hLcard : L.card = k - 1 := by
    have heq : L = univ.erase ⟨k - 1, by omega⟩ := by
      ext i
      have hi := i.isLt
      simp only [L, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]
      omega
    rw [heq, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have havg (T : Finset (Fin k)) :
      prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (paddedParity k x) * chi ℝ T x) =
        ∏ i ∈ symmDiff L T, (1 - 2 * (p i : ℝ)) := by
    have hfun : (fun x => signVal (paddedParity k x) * chi ℝ T x) = chi ℝ (symmDiff L T) := by
      funext x
      rw [paddedParity, ← chi_eq_signVal_parityOn, chi_mul_chi]
    rw [hfun, prodBernoulliAvg_chi]
  simp_rw [havg]
  constructor
  · intro h i hiL
    let T : Finset (Fin k) := L.erase i
    have hi_mem : i ∈ L := mem_filter.mpr ⟨mem_univ i, hiL⟩
    have hTcard : T.card ≤ k - 2 := by
      dsimp only [T]
      rw [card_erase_of_mem hi_mem, hLcard]
      omega
    have hsymm : symmDiff L T = {i} := by
      ext r
      by_cases hri : r = i <;> simp [T, mem_symmDiff, hri, hi_mem]
    have hzero := h T hTcard
    rw [hsymm, prod_singleton] at hzero
    linarith
  · intro h T hT
    have hnot : ¬ L ⊆ T := fun hsub => by
      have hle := (card_le_card hsub).trans hT
      omega
    obtain ⟨i, hiL, hiT⟩ := not_subset.mp hnot
    refine prod_eq_zero (mem_symmDiff.mpr (Or.inl ⟨hiL, hiT⟩)) ?_
    rw [h i (mem_filter.mp hiL).2]
    ring

private noncomputable def goldreichTailVal {k : ℕ} (i₁ i₂ : Fin k) (T : Finset (Fin k))
    (b₁ b₂ : Bool) : ℝ :=
  signVal (b₁ && b₂) * (if i₁ ∈ T then signVal b₁ else 1) * (if i₂ ∈ T then signVal b₂ else 1)

private noncomputable def goldreichTailAvg {k : ℕ} (p : Fin k → I) (i₁ i₂ : Fin k)
    (T : Finset (Fin k)) : ℝ :=
  (1 - (p i₁ : ℝ)) * (1 - (p i₂ : ℝ)) * goldreichTailVal i₁ i₂ T false false +
    (1 - (p i₁ : ℝ)) * (p i₂ : ℝ) * goldreichTailVal i₁ i₂ T false true +
    (p i₁ : ℝ) * (1 - (p i₂ : ℝ)) * goldreichTailVal i₁ i₂ T true false +
    (p i₁ : ℝ) * (p i₂ : ℝ) * goldreichTailVal i₁ i₂ T true true

private lemma prodBernoulliAvg_goldreichPred2_mul_chi {k : ℕ} (hk : 3 ≤ k) (p : Fin k → I)
    (T : Finset (Fin k)) :
    let L : Finset (Fin k) := univ.filter fun i : Fin k => i.val + 2 < k
    let i₁ : Fin k := ⟨k - 2, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (goldreichPred2 k x) * chi ℝ T x) =
      (∏ i ∈ symmDiff L ((T.erase i₁).erase i₂), (1 - 2 * (p i : ℝ))) *
        goldreichTailAvg p i₁ i₂ T := by
  intro L i₁ i₂
  have hi12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
  have hi1L : i₁ ∉ L := by simp only [L, i₁, mem_filter, mem_univ, true_and]; omega
  have hi2L : i₂ ∉ L := by simp only [L, i₂, mem_filter, mem_univ, true_and]; omega
  let S := symmDiff L ((T.erase i₁).erase i₂)
  have hpt (x : BitString k) (b₁ b₂ : Bool) :
      let x' := Function.update (Function.update x i₂ b₂) i₁ b₁
      signVal (goldreichPred2 k x') * chi ℝ T x' =
        goldreichTailVal i₁ i₂ T b₁ b₂ * chi ℝ S x := by
    intro x'
    have hx'eq : x' = Function.update (Function.update x i₁ b₁) i₂ b₂ :=
      Function.update_comm hi12.symm _ _ _
    have hgold : goldreichPred2 k x' = (parityOn L x ^^ (b₁ && b₂)) := by
      dsimp only [goldreichPred2]
      have hpar : parityOn L x' = parityOn L x := by
        refine parityOn_congr fun j hj => ?_
        have hj1 : j ≠ i₁ := fun h => hi1L (h ▸ hj)
        have hj2 : j ≠ i₂ := fun h => hi2L (h ▸ hj)
        simp [x', Function.update_of_ne hj2, Function.update_of_ne hj1]
      have hdec : decide (∀ i : Fin k, k ≤ i.val + 2 → x' i = true) = (b₁ && b₂) := by
        have h1 : x' i₁ = b₁ := by simp [x', Function.update_self]
        have h2 : x' i₂ = b₂ := by simp [hx'eq, Function.update_self]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · intro h
          exact ⟨h1 ▸ h i₁ (by simp [i₁]; omega), h2 ▸ h i₂ (by simp [i₂]; omega)⟩
        · rintro ⟨hb1, hb2⟩ i hi
          have hidx : i = i₁ ∨ i = i₂ := by
            simp only [Fin.ext_iff, i₁, i₂]
            omega
          rcases hidx with rfl | rfl <;> simp_all
      rw [hpar, hdec]
    have hchiT :
        chi ℝ T x' =
          chi ℝ ((T.erase i₁).erase i₂) x *
            (if i₁ ∈ T then signVal b₁ else 1) * (if i₂ ∈ T then signVal b₂ else 1) := by
      have hsplit :
          chi ℝ T x' =
            chi ℝ ((T.erase i₁).erase i₂) x' *
              (if i₁ ∈ T then signVal (x' i₁) else 1) *
              (if i₂ ∈ T then signVal (x' i₂) else 1) := by
        simp only [chi_eq_prod_signVal]
        have h1 : ∏ j ∈ T, signVal (x' j) =
            (if i₁ ∈ T then signVal (x' i₁) else 1) * ∏ j ∈ T.erase i₁, signVal (x' j) := by
          by_cases h : i₁ ∈ T
          · rw [ite_eq_left h, ← mul_prod_erase T (fun j => signVal (x' j)) h]
          · rw [ite_eq_right h, erase_eq_of_notMem h, one_mul]
        have h2 : ∏ j ∈ T.erase i₁, signVal (x' j) =
            (if i₂ ∈ T then signVal (x' i₂) else 1) *
              ∏ j ∈ (T.erase i₁).erase i₂, signVal (x' j) := by
          have hiff : i₂ ∈ T.erase i₁ ↔ i₂ ∈ T := by simp [mem_erase, hi12.symm]
          by_cases h : i₂ ∈ T
          · rw [ite_eq_left h, ← mul_prod_erase (T.erase i₁) (fun j => signVal (x' j)) (hiff.mpr h)]
          · rw [ite_eq_right h, erase_eq_of_notMem (mt hiff.mp h), one_mul]
        rw [h1, h2]
        ring
      have h1' : x' i₁ = b₁ := by simp [x', Function.update_self]
      have h2' : x' i₂ = b₂ := by simp [hx'eq, Function.update_self]
      have hsub : chi ℝ ((T.erase i₁).erase i₂) x' = chi ℝ ((T.erase i₁).erase i₂) x := by
        rw [chi_update_of_notMem (by simp), chi_update_of_notMem (by simp)]
      rw [hsplit, h1', h2', hsub]
    rw [hgold, signVal_xor, hchiT, ← chi_eq_signVal_parityOn]
    have hmul : chi ℝ L x * chi ℝ ((T.erase i₁).erase i₂) x = chi ℝ S x := chi_mul_chi _ _ x
    calc
      chi ℝ L x * signVal (b₁ && b₂) *
          (chi ℝ ((T.erase i₁).erase i₂) x *
            (if i₁ ∈ T then signVal b₁ else 1) * (if i₂ ∈ T then signVal b₂ else 1))
        = goldreichTailVal i₁ i₂ T b₁ b₂ * (chi ℝ L x * chi ℝ ((T.erase i₁).erase i₂) x) := by
            dsimp only [goldreichTailVal]; ring
      _ = goldreichTailVal i₁ i₂ T b₁ b₂ * chi ℝ S x := by rw [hmul]
  have h1 := prodBernoulliAvg_eq_update (fun i => (p i : ℝ)) i₁
    (fun x => signVal (goldreichPred2 k x) * chi ℝ T x)
  have h2 := prodBernoulliAvg_eq_update (fun i => (p i : ℝ)) i₂
    (fun x => signVal (goldreichPred2 k (Function.update x i₁ false)) *
      chi ℝ T (Function.update x i₁ false))
  have h3 := prodBernoulliAvg_eq_update (fun i => (p i : ℝ)) i₂
    (fun x => signVal (goldreichPred2 k (Function.update x i₁ true)) *
      chi ℝ T (Function.update x i₁ true))
  simp only [hpt, prodBernoulliAvg_const_mul, prodBernoulliAvg_chi] at h2 h3
  rw [h1, h2, h3]
  dsimp only [goldreichTailAvg, S]
  ring

/-- Exact solution manifold for `goldreichPred2 k` (`k ≥ 3`): `goldreichPred2 k` is product
`(k - 2)`-resilient at `p : Fin k → I` if and only if `(p i : ℝ) = 1 / 2` for every coordinate
`i.val + 2 < k` and `(p ⟨k - 2, _⟩ : ℝ) * (p ⟨k - 1, _⟩ : ℝ) = 1 / 2`. -/
theorem isProductResilient_goldreichPred2_iff {k : ℕ} (hk : 3 ≤ k) (p : Fin k → I) :
    IsProductResilient p (k - 2) (goldreichPred2 k) ↔
      (∀ i : Fin k, i.val + 2 < k → (p i : ℝ) = 1 / 2) ∧
        (p ⟨k - 2, by omega⟩ : ℝ) * (p ⟨k - 1, by omega⟩ : ℝ) = 1 / 2 := by
  rw [isProductResilient_iff_prodBernoulliAvg]
  let L : Finset (Fin k) := univ.filter fun i : Fin k => i.val + 2 < k
  let i₁ : Fin k := ⟨k - 2, by omega⟩
  let i₂ : Fin k := ⟨k - 1, by omega⟩
  have hi12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]; omega
  have hi1L : i₁ ∉ L := by simp only [L, i₁, mem_filter, mem_univ, true_and]; omega
  have hi2L : i₂ ∉ L := by simp only [L, i₂, mem_filter, mem_univ, true_and]; omega
  have hLcard : L.card = k - 2 := by
    have heq : L = (univ.erase i₁).erase i₂ := by
      ext i
      have hi := i.isLt
      have hi1v : i₁.val = k - 2 := rfl
      have hi2v : i₂.val = k - 1 := rfl
      simp only [L, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]
      rw [hi1v, hi2v]
      omega
    rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hi12.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  simp_rw [prodBernoulliAvg_goldreichPred2_mul_chi hk p]
  constructor
  · intro h
    have hL0 := h L (by rw [hLcard])
    have hsymm_empty : symmDiff L ((L.erase i₁).erase i₂) = ∅ := by
      ext j
      simp [hi1L, hi2L]
    have htailL : goldreichTailAvg p i₁ i₂ L = 1 - 2 * (p i₁ : ℝ) * (p i₂ : ℝ) := by
      dsimp only [goldreichTailAvg, goldreichTailVal]
      simp only [hi1L, hi2L, ↓reduceIte, Bool.and_false, Bool.and_true, signVal_false, signVal_true]
      ring
    rw [hsymm_empty, prod_empty, one_mul, htailL] at hL0
    have hp12 : (p i₁ : ℝ) * (p i₂ : ℝ) = 1 / 2 := by linarith
    refine ⟨fun i hiL => ?_, hp12⟩
    have hi_mem : i ∈ L := mem_filter.mpr ⟨mem_univ i, hiL⟩
    let T₁ : Finset (Fin k) := insert i₁ (L.erase i)
    let T₂ : Finset (Fin k) := insert i₂ (L.erase i)
    have hT₁_card : T₁.card ≤ k - 2 := by
      dsimp only [T₁]
      rw [card_insert_of_notMem (by simp [hi1L]), card_erase_of_mem hi_mem, hLcard]
      omega
    have hT₂_card : T₂.card ≤ k - 2 := by
      dsimp only [T₂]
      rw [card_insert_of_notMem (by simp [hi2L]), card_erase_of_mem hi_mem, hLcard]
      omega
    have hsymm1 : symmDiff L ((T₁.erase i₁).erase i₂) = {i} := by
      clear h hL0 htailL hT₁_card hT₂_card
      ext j
      simp only [T₁, mem_symmDiff, mem_erase, mem_insert, mem_singleton, ne_eq]
      by_cases hji : j = i <;> by_cases hj1 : j = i₁ <;> by_cases hj2 : j = i₂ <;> simp_all
    have hsymm2 : symmDiff L ((T₂.erase i₁).erase i₂) = {i} := by
      clear h hL0 htailL hT₁_card hT₂_card
      ext j
      simp only [T₂, mem_symmDiff, mem_erase, mem_insert, mem_singleton, ne_eq]
      by_cases hji : j = i <;> by_cases hj1 : j = i₁ <;> by_cases hj2 : j = i₂ <;> simp_all
    have h1 := h T₁ hT₁_card
    have h2 := h T₂ hT₂_card
    rw [hsymm1, prod_singleton] at h1
    rw [hsymm2, prod_singleton] at h2
    have htail1 : goldreichTailAvg p i₁ i₂ T₁ = 2 * (1 - (p i₁ : ℝ)) := by
      dsimp only [goldreichTailAvg, goldreichTailVal]
      have h1in : i₁ ∈ T₁ := mem_insert_self _ _
      have h2not : i₂ ∉ T₁ := by simp [T₁, hi12.symm, hi2L]
      simp only [h1in, h2not, ↓reduceIte, Bool.and_false, Bool.and_true, signVal_false,
        signVal_true]
      linarith
    have htail2 : goldreichTailAvg p i₁ i₂ T₂ = 2 * (1 - (p i₂ : ℝ)) := by
      dsimp only [goldreichTailAvg, goldreichTailVal]
      have h1not : i₁ ∉ T₂ := by simp [T₂, hi12, hi1L]
      have h2in : i₂ ∈ T₂ := mem_insert_self _ _
      simp only [h1not, h2in, ↓reduceIte, Bool.and_false, Bool.and_true, signVal_false,
        signVal_true]
      linarith
    rw [htail1] at h1
    rw [htail2] at h2
    by_cases hp1 : (p i₁ : ℝ) = 1
    · rw [hp1, one_mul] at hp12
      have h2_ne : 2 * (1 - (p i₂ : ℝ)) ≠ 0 := by linarith
      have hpi := mul_eq_zero.mp h2 |>.resolve_right h2_ne
      linarith
    · have h1_ne : 2 * (1 - (p i₁ : ℝ)) ≠ 0 := fun hz => hp1 (by linarith)
      have hpi := mul_eq_zero.mp h1 |>.resolve_right h1_ne
      linarith
  · rintro ⟨hL_eq, hp12⟩ T hT
    by_cases hTL : T = L
    · rw [hTL]
      have htailL : goldreichTailAvg p i₁ i₂ L = 1 - 2 * (p i₁ : ℝ) * (p i₂ : ℝ) := by
        dsimp only [goldreichTailAvg, goldreichTailVal]
        simp only [hi1L, hi2L, ↓reduceIte, Bool.and_false, Bool.and_true, signVal_false,
          signVal_true]
        ring
      rw [htailL, show 1 - 2 * (p i₁ : ℝ) * (p i₂ : ℝ) = 0 by linarith, mul_zero]
    · have hnot : ¬ L ⊆ T := fun hsub => hTL (eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨i, hiL, hiT⟩ := not_subset.mp hnot
      have hi_mem : i ∈ symmDiff L ((T.erase i₁).erase i₂) :=
        mem_symmDiff.mpr (Or.inl ⟨hiL, fun hm => hiT (erase_subset _ _ (erase_subset _ _ hm))⟩)
      rw [prod_eq_zero hi_mem (by rw [hL_eq i (mem_filter.mp hiL).2]; ring), zero_mul]

end CanonicalManifolds

end Cslib.BitString
