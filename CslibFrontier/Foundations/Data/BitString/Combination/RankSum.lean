/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Combination
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import Mathlib.Algebra.BigOperators.Fin

/-!
# Combinatorial Number System Sum Identity for `subsetEquiv`

Expresses `Cslib.BitString.rankCombination` and `Cslib.BitString.subsetEquiv` as explicit sums of
binomial coefficients indexed by active positions in order, matching persistent Pascal tables on
the Word RAM.

## Main results

* `Cslib.BitString.rankCombination_eq_sum`: sum formula for `rankCombination` on `List Bool`.
* `Cslib.BitString.subsetEquiv_val_eq_sum`: combinatorial number system sum identity for
  `Cslib.BitString.subsetEquiv`.
-/

public section

namespace Cslib.BitString

/-- Every Boolean indicator list's `rankCombination` equals the sum over `true` positions `i` of
`C(bs.length - 1 - i, (bs.drop i).count true)`. -/
theorem rankCombination_eq_sum :
    ∀ bs : List Bool,
      rankCombination bs =
        ∑ i : Fin bs.length,
          if bs[i] then (bs.length - 1 - i.val).choose ((bs.drop i.val).count true) else 0
  | [] => by
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, rankCombination]
  | b :: xs => by
    change _ = ∑ i : Fin (xs.length + 1),
      if (b :: xs)[i] then ((b :: xs).length - 1 - i.val).choose
        (((b :: xs).drop i.val).count true) else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Nat.sub_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.length_cons, List.drop_succ_cons, Nat.add_sub_cancel]
    have hsum : (∑ x : Fin xs.length,
        if xs[x.val] = true then (xs.length - (x.val + 1)).choose
          ((xs.drop x.val).count true) else 0) = rankCombination xs := by
      rw [rankCombination_eq_sum xs]
      simp only [Fin.getElem_fin, Nat.sub_sub, Nat.add_comm 1]
    rw [hsum]
    cases b
    · simp only [rankCombination, Bool.false_eq_true, ↓reduceIte, zero_add]
    · simp only [rankCombination, ↓reduceIte, List.drop_zero, List.count_cons_self]

/-- Combinatorial number system identity for `Cslib.BitString.subsetEquiv`. -/
theorem subsetEquiv_val_eq_sum {U' n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n') :
    (subsetEquiv U' n' ⟨S, hS⟩).val =
      ∑ r : Fin n', (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val) := by
  let bs := List.ofFn fun u : Fin U' => decide (u ∈ S)
  have hlen : bs.length = U' := List.length_ofFn
  have hcnt : bs.count true = n' := count_true_ofFn_decide_mem hS
  have hmem : ∀ i : Fin U', bs.getD i.val false = true ↔ i ∈ S := fun i => by
    simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, decide_eq_true_eq]
  rw [val_subsetEquiv, rankCombination_eq_sum bs]
  have hre : (∑ i : Fin bs.length,
        if bs[i] then (bs.length - 1 - i.val).choose ((bs.drop i.val).count true) else 0) =
      ∑ u : Fin U',
        if u ∈ S then (U' - 1 - u.val).choose (n' - (S.filter fun x => x.val < u.val).card)
        else 0 := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    have hdrop : (bs.drop i.val).count true =
        n' - (S.filter fun x : Fin U' => x.val < i.val).card := by
      have htake := count_true_take_of_iff S bs hlen hmem (i.isLt.trans_eq hlen).le
      have hadd : (bs.take i.val).count true + (bs.drop i.val).count true = n' := by
        rw [← List.count_append, List.take_append_drop, hcnt]
      omega
    have hbi : bs[i] = decide (finCongr hlen i ∈ S) := by
      change (List.ofFn fun u : Fin U' => decide (u ∈ S))[i.val] = _
      rw [List.getElem_ofFn]
      rfl
    have hlen_sub : bs.length - 1 - i.val = U' - 1 - (finCongr hlen i).val :=
      congrArg (· - 1 - i.val) hlen
    rw [hbi, hlen_sub, hdrop, show i.val = (finCongr hlen i).val from rfl]
    by_cases hu : finCongr hlen i ∈ S <;>
      simp only [hu, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hre, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_attach (s := S)]
  refine (Fintype.sum_equiv (S.orderIsoOfFin hS)
    (fun r : Fin n' => (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val))
    (fun x : S =>
      (U' - 1 - x.val.val).choose (n' - (S.filter fun y => y.val < x.val.val).card))
    fun r => ?_).symm
  have hcoe : (((S.orderIsoOfFin hS : Fin n' ≃ S) r : S) : Fin U') =
      S.orderEmbOfFin hS r :=
    Finset.coe_orderIsoOfFin_apply S hS r
  have hcard : (S.filter fun y : Fin U' => y.val < (S.orderEmbOfFin hS r).val).card = r.val := by
    rw [show (S.filter fun y : Fin U' => y.val < (S.orderEmbOfFin hS r).val) =
        S.filter fun y => y < S.orderEmbOfFin hS r from rfl]
    exact Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin S hS r
  rw [hcoe, hcard]

end Cslib.BitString

end
