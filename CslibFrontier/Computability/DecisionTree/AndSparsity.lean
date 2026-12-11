/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.And
public import CslibFrontier.Computability.QueryComplexity.FMBSFromSparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.QueryComplexity.ShortDifferenceSmoothness
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-free AND-decision tree depth from sparsity

This module formalizes Section 4 and Section 1 of Sam McGuire's paper [McGuire2026]:

* **Theorem 2** (`AndDecisionTree.complexity_le_of_fmbs_sparsity`): for every Boolean function
  `f : BooleanFunction n`,
  `DT_∧(f) ≤ 300 · FMBS(f)² · (log₂(spar(f) + 2))³` (dimension-free: `O(b² log³(s + 2))`).
* **Theorem 1** (`AndDecisionTree.complexity_le_log_pow_seven_sparsity`, resolving
  [KnopLovettMcGuireYuan2021b, Conjecture 6.1]): combining Theorem 2 with Theorem 3
  (`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`, `FMBSFromSparsity`) yields for any finite domain `ι` and
  `f : (ι → Bool) → Bool`:
  `DT_∧(f) ≤ 43200 · (log₂(spar(f) + 2))⁷` (and in natural-number `Nat.log` form,
  `DT_∧(f) ≤ 5529600 · (⌊log₂ spar(f)⌋ + 1)⁷`), with no dependence on `|ι|`.
* **Quasipolynomial monomial `ℓ₁`-norm bound** ([McGuire2026], Section 2): combining Theorem 1 with
  `‖f‖₁ ≤ 3 ^ DT_∧(f)` (`AndDecisionTree.monomialL1Norm_le_three_pow_complexity`) gives
  `‖f‖₁ ≤ 3 ^ (5529600 · (⌊log₂ spar(f)⌋ + 1)⁷)` and
  `‖f‖₁ ≤ 3 ^ (43200 · (log₂(spar(f) + 2))⁷)`.

## Proof overview

At each state `(Y, ℱ)` — a set `Y` of coordinates known to be `1` and a family `ℱ` of blocks known
not to be all-`1` — let `liveMonomials f Y ℱ` be the monomials `S ∈ 𝓜(f_Y)` such that no `F ∈ ℱ`
lies in `Y ∪ S`. If no monomials remain live, Claim 1 (`apply_indicator_eq_const_add_sum_induced`)
fixes `f(x) = f(1_Y)`. Otherwise, repeated applications of the popular difference lemma
(`QueryComplexity.exists_popular_diff`, [McGuire2026], Lemma 2) build a nonempty list of blocks
`B₁, …, B_N` (`Y_j = Y ∪ B₁ ∪ ⋯ ∪ B_j`) until no live monomials remain at `Y_N`. Each `B_j` arises
as `K_j \ Y_{j-1}` for pairwise distinct `K_j ∈ 𝒟_{≤ t}(𝓜(f))`, bounding `N ≤ s (s + 1)^t`. The
tree queries `Y_N`; on `1` it outputs `f(1_{Y_N})`, and on `0` it binary-searches (`≤ ⌈log₂ N⌉`
queries) for the first failing block `B_j` and transitions to `(Y_{j-1}, insert B_j ℱ)`, reducing
the live-monomial count by a `(1 - 1 / (2b))` factor.

## Main results

* `Cslib.AndDecisionTree.complexity_le_of_fmbs_sparsity`: [McGuire2026], Theorem 2.
* `Cslib.AndDecisionTree.complexity_le_log_pow_seven_sparsity`: [McGuire2026], Theorem 1
  (real `log₂` form, for arbitrary finite domains).
* `Cslib.AndDecisionTree.complexity_le_natLog_pow_seven_sparsity`: [McGuire2026], Theorem 1
  (`Nat.log` form, for arbitrary finite domains).
* `Cslib.AndDecisionTree.monomialL1Norm_le_three_pow_natLog_pow_seven_sparsity`,
  `Cslib.AndDecisionTree.monomialL1Norm_le_three_rpow_log_pow_seven_sparsity`:
  quasipolynomial monomial `ℓ₁`-norm bounds ([McGuire2026], Section 2).
* `Cslib.AndDecisionTree.fractionalMonotoneBlockSensitivity_le_andDecisionTree_sq`:
  converse quadratic bound `FMBS(f) ≤ 32 · DT_∧(f)² + 4`.

## References

* [S. McGuire, *Dimension-free log-rank for lifting AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
-/

public section

namespace Cslib.AndDecisionTree

open BitString Finset QueryComplexity

section BinarySearch

variable {n : ℕ}

/-- Union of a list of blocks. -/
private def listUnion : List (Block n) → Block n :=
  List.foldr (· ∪ ·) ∅

private theorem listUnion_nil : listUnion ([] : List (Block n)) = ∅ := rfl

private theorem listUnion_cons (B : Block n) (Bs : List (Block n)) :
    listUnion (B :: Bs) = B ∪ listUnion Bs := rfl

private theorem listUnion_append (L R : List (Block n)) :
    listUnion (L ++ R) = listUnion L ∪ listUnion R := by
  induction L with
  | nil => simp [listUnion]
  | cons B L ih => rw [listUnion_cons, List.cons_append, listUnion_cons, ih, Finset.union_assoc]

private theorem andOn_eq_true_iff_subset_supportEquiv (S : Block n) (x : BitString n) :
    andOn S x = true ↔ S ⊆ supportEquiv x := by
  rw [andOn_eq_true_iff, Finset.subset_iff]
  refine forall₂_congr fun i _ => ?_
  rw [mem_supportEquiv]

private theorem clog_half_le {N : ℕ} (hN : 2 ≤ N) :
    Nat.clog 2 (N / 2) + 1 ≤ Nat.clog 2 N := by
  have hd : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hpow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hhalf : N / 2 ≤ 2 ^ (Nat.clog 2 N - 1) := by
    have hsplit : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    omega
  have hle := Nat.clog_le_of_le_pow hhalf
  omega

private theorem clog_sub_half_le {N : ℕ} (hN : 2 ≤ N) :
    Nat.clog 2 (N - N / 2) + 1 ≤ Nat.clog 2 N := by
  have hd : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hpow : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hhalf : N - N / 2 ≤ 2 ^ (Nat.clog 2 N - 1) := by
    have hsplit : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    omega
  have hle := Nat.clog_le_of_le_pow hhalf
  omega

private theorem take_append_drop_take {α : Type*} (Bs : List α) (mid j : ℕ) :
    Bs.take mid ++ (Bs.drop mid).take j = Bs.take (mid + j) := by
  induction Bs generalizing mid j with
  | nil => simp
  | cons a Bs ih =>
    cases mid with
    | zero => simp
    | succ mid =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add, ih]

/-- Binary-search AND-decision tree locating the first block in `Bs` not contained in `x`, given
that `acc ⊆ supp(x)` and `¬ (acc ∪ listUnion Bs) ⊆ supp(x)` ([McGuire2026], Section 4). -/
private def binarySearchPrefix (acc : Block n) (Bs : List (Block n))
    (onFail : Block n → Block n → AndDecisionTree (Fin n) Bool) :
    AndDecisionTree (Fin n) Bool :=
  match h : Bs with
  | [] => .leaf false
  | [B] => onFail acc B
  | _ :: _ :: _ =>
    let mid := Bs.length / 2
    let L := Bs.take mid
    let R := Bs.drop mid
    .node (acc ∪ listUnion L)
      (binarySearchPrefix acc L onFail)
      (binarySearchPrefix (acc ∪ listUnion L) R onFail)
termination_by Bs.length
decreasing_by
  all_goals (simp [h]; omega)

private theorem depth_binarySearchPrefix_le (D : ℕ)
    (onFail : Block n → Block n → AndDecisionTree (Fin n) Bool) :
    ∀ (Bs : List (Block n)) (acc : Block n), Bs ≠ [] →
      (∀ (j : ℕ) (hj : j < Bs.length),
        (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).depth ≤ D) →
      (binarySearchPrefix acc Bs onFail).depth ≤ Nat.clog 2 Bs.length + D := by
  suffices aux : ∀ (N : ℕ) (Bs : List (Block n)), Bs.length = N →
      ∀ (acc : Block n), Bs ≠ [] →
        (∀ (j : ℕ) (hj : j < Bs.length),
          (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).depth ≤ D) →
        (binarySearchPrefix acc Bs onFail).depth ≤ Nat.clog 2 Bs.length + D from
    fun Bs => aux Bs.length Bs rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Bs hlen acc hne hD
    rcases Bs with _ | ⟨B, _ | ⟨B₂, rest⟩⟩
    · exact (hne rfl).elim
    · unfold binarySearchPrefix
      simpa [listUnion_nil] using hD 0 (by simp)
    · set Bs' : List (Block n) := B :: B₂ :: rest
      have hN2 : 2 ≤ Bs'.length := by simp [Bs']
      let mid := Bs'.length / 2
      let L := Bs'.take mid
      let R := Bs'.drop mid
      have hLlen : L.length = mid := by simp [L, mid]; omega
      have hRlen : R.length = Bs'.length - mid := by simp [R]
      have hLlt : L.length < N := by omega
      have hRlt : R.length < N := by omega
      have hLne : L ≠ [] := by
        intro h0
        have : L.length = 0 := by rw [h0]; rfl
        omega
      have hRne : R ≠ [] := by
        intro h0
        have : R.length = 0 := by rw [h0]; rfl
        omega
      have hDL : ∀ (j : ℕ) (hj : j < L.length),
          (onFail (acc ∪ listUnion (L.take j)) L[j]).depth ≤ D := by
        intro j hj
        have hjlt : j < Bs'.length := by omega
        have htake : L.take j = Bs'.take j := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hget : L[j] = Bs'[j] := List.getElem_take
        rw [htake, hget]
        exact hD j hjlt
      have hDR : ∀ (j : ℕ) (hj : j < R.length),
          (onFail (acc ∪ listUnion L ∪ listUnion (R.take j)) R[j]).depth ≤ D := by
        intro j hj
        have hjlt : mid + j < Bs'.length := by omega
        have hunion : acc ∪ listUnion L ∪ listUnion (R.take j) =
            acc ∪ listUnion (Bs'.take (mid + j)) := by
          rw [Finset.union_assoc, ← listUnion_append, take_append_drop_take]
        have hget : R[j] = Bs'[mid + j] := List.getElem_drop
        rw [hunion, hget]
        exact hD (mid + j) hjlt
      have hleft := ih L.length hLlt L rfl acc hLne hDL
      have hright := ih R.length hRlt R rfl (acc ∪ listUnion L) hRne hDR
      have hnode : binarySearchPrefix acc Bs' onFail =
          .node (acc ∪ listUnion L)
            (binarySearchPrefix acc L onFail)
            (binarySearchPrefix (acc ∪ listUnion L) R onFail) := by
        rw [binarySearchPrefix]
      rw [hnode, depth_node]
      have hcL : Nat.clog 2 L.length + 1 ≤ Nat.clog 2 Bs'.length := by
        rw [hLlen]
        exact clog_half_le hN2
      have hcR : Nat.clog 2 R.length + 1 ≤ Nat.clog 2 Bs'.length := by
        rw [hRlen]
        exact clog_sub_half_le hN2
      omega

private theorem eval_binarySearchPrefix (val : Bool) (x : BitString n)
    (onFail : Block n → Block n → AndDecisionTree (Fin n) Bool) :
    ∀ (Bs : List (Block n)) (acc : Block n), Bs ≠ [] →
      acc ⊆ supportEquiv x →
      ¬ acc ∪ listUnion Bs ⊆ supportEquiv x →
      (∀ (j : ℕ) (hj : j < Bs.length),
        acc ∪ listUnion (Bs.take j) ⊆ supportEquiv x →
        ¬ Bs[j] ⊆ supportEquiv x →
        (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).eval x = val) →
      (binarySearchPrefix acc Bs onFail).eval x = val := by
  suffices aux : ∀ (N : ℕ) (Bs : List (Block n)), Bs.length = N →
      ∀ (acc : Block n), Bs ≠ [] →
        acc ⊆ supportEquiv x →
        ¬ acc ∪ listUnion Bs ⊆ supportEquiv x →
        (∀ (j : ℕ) (hj : j < Bs.length),
          acc ∪ listUnion (Bs.take j) ⊆ supportEquiv x →
          ¬ Bs[j] ⊆ supportEquiv x →
          (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).eval x = val) →
        (binarySearchPrefix acc Bs onFail).eval x = val from
    fun Bs => aux Bs.length Bs rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Bs hlen acc hne hacc hnot heval
    rcases Bs with _ | ⟨B, _ | ⟨B₂, rest⟩⟩
    · exact (hne rfl).elim
    · unfold binarySearchPrefix
      have hnotB : ¬ B ⊆ supportEquiv x := by
        intro hB
        apply hnot
        simpa [listUnion] using Finset.union_subset hacc hB
      simpa [listUnion_nil] using heval 0 (by simp) (by simpa [listUnion_nil] using hacc) hnotB
    · set Bs' : List (Block n) := B :: B₂ :: rest
      have hN2 : 2 ≤ Bs'.length := by simp [Bs']
      let mid := Bs'.length / 2
      let L := Bs'.take mid
      let R := Bs'.drop mid
      have hLlen : L.length = mid := by simp [L, mid]; omega
      have hRlen : R.length = Bs'.length - mid := by simp [R]
      have hLlt : L.length < N := by omega
      have hRlt : R.length < N := by omega
      have hLne : L ≠ [] := by
        intro h0
        have : L.length = 0 := by rw [h0]; rfl
        omega
      have hRne : R ≠ [] := by
        intro h0
        have : R.length = 0 := by rw [h0]; rfl
        omega
      have hnode : binarySearchPrefix acc Bs' onFail =
          .node (acc ∪ listUnion L)
            (binarySearchPrefix acc L onFail)
            (binarySearchPrefix (acc ∪ listUnion L) R onFail) := by
        rw [binarySearchPrefix]
      rw [hnode, eval_node]
      cases hq : andOn (acc ∪ listUnion L) x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotL : ¬ acc ∪ listUnion L ⊆ supportEquiv x := by
          rw [← andOn_eq_true_iff_subset_supportEquiv, hq]
          decide
        refine ih L.length hLlt L rfl acc hLne hacc hnotL fun j hj hpre hfail => ?_
        have hjlt : j < Bs'.length := by omega
        have htake : L.take j = Bs'.take j := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hget : L[j] = Bs'[j] := List.getElem_take
        rw [htake] at hpre ⊢
        rw [hget] at hfail ⊢
        exact heval j hjlt hpre hfail
      · simp only [↓reduceIte]
        have haccL : acc ∪ listUnion L ⊆ supportEquiv x :=
          (andOn_eq_true_iff_subset_supportEquiv _ _).mp hq
        have hnotR : ¬ acc ∪ listUnion L ∪ listUnion R ⊆ supportEquiv x := by
          rw [Finset.union_assoc, ← listUnion_append, List.take_append_drop]
          exact hnot
        refine ih R.length hRlt R rfl (acc ∪ listUnion L) hRne haccL hnotR fun j hj hpre hfail => ?_
        have hjlt : mid + j < Bs'.length := by omega
        have hunion : acc ∪ listUnion L ∪ listUnion (R.take j) =
            acc ∪ listUnion (Bs'.take (mid + j)) := by
          rw [Finset.union_assoc, ← listUnion_append, take_append_drop_take]
        have hget : R[j] = Bs'[mid + j] := List.getElem_drop
        rw [hunion] at hpre ⊢
        rw [hget] at hfail ⊢
        exact heval (mid + j) hjlt hpre hfail

end BinarySearch

section RoundConstruction

variable {n : ℕ}

/-- Monomials of `restrictOnes Y f` not yet ruled out by any failed block `F ∈ ℱ`
([McGuire2026], Section 4). -/
private noncomputable def liveMonomials (f : BooleanFunction n) (Y : Block n)
    (ℱ : Finset (Block n)) : Finset (Block n) :=
  (nonemptyMonomialSupport fun x => bitVal ℝ (restrictOnes Y f x)).filter
    fun S => ∀ F ∈ ℱ, ¬ F ⊆ Y ∪ S

private theorem liveMonomials_empty_empty (f : BooleanFunction n) :
    liveMonomials f ∅ ∅ = nonemptyMonomialSupport fun x => bitVal ℝ (f x) := by
  have hr : restrictOnes (∅ : Block n) f = f := by
    funext x
    simp [restrictOnes]
  simp [liveMonomials, hr]

private theorem restrictOnes_eq_of_subset_supportEquiv (f : BooleanFunction n) {Y : Block n}
    {x : BitString n} (hY : Y ⊆ supportEquiv x) : restrictOnes Y f x = f x := by
  rw [restrictOnes]
  congr 1
  funext i
  by_cases hi : i ∈ Y
  · have hxi : x i = true := (mem_supportEquiv x i).mp (hY hi)
    simp [hi, hxi]
  · simp [hi]

private theorem restrictOnes_restrictOnes_of_subset (f : BooleanFunction n) {Y Y' : Block n}
    (hYY' : Y ⊆ Y') : restrictOnes Y' (restrictOnes Y f) = restrictOnes Y' f := by
  funext x
  rw [restrictOnes, restrictOnes, restrictOnes]
  congr 1
  funext i
  by_cases hi : i ∈ Y
  · simp [hi, hYY' hi]
  · simp [hi]

/-- Claim 1 termination ([McGuire2026], Section 4): if no monomials remain live at `(Y, ℱ)`, then
every input `x` consistent with `(Y, ℱ)` has `f x = f (1_Y)`. -/
private theorem eval_of_liveMonomials_eq_empty (f : BooleanFunction n) {Y : Block n}
    {ℱ : Finset (Block n)} {x : BitString n} (hY : Y ⊆ supportEquiv x)
    (hℱ : ∀ F ∈ ℱ, ¬ F ⊆ supportEquiv x) (hempty : liveMonomials f Y ℱ = ∅) :
    f x = f fun i => decide (i ∈ Y) := by
  have hind : inducedFamily (nonemptyMonomialSupport fun z => bitVal ℝ (restrictOnes Y f z))
      (supportEquiv x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hSsupp, hSsub⟩ := mem_inducedFamily.mp hS
    have hSlive : S ∈ liveMonomials f Y ℱ := by
      refine Finset.mem_filter.mpr ⟨hSsupp, fun F hF hFsub => hℱ F hF ?_⟩
      exact hFsub.trans (Finset.union_subset hY hSsub)
    rw [hempty] at hSlive
    exact Finset.notMem_empty S hSlive
  have h1 := apply_indicator_eq_const_add_sum_induced
    (fun z => bitVal ℝ (restrictOnes Y f z)) (supportEquiv x)
  rw [hind, Finset.sum_empty, add_zero] at h1
  have hre : (fun i => decide (i ∈ supportEquiv x)) = x := supportEquiv.left_inv x
  rw [hre, restrictOnes_eq_of_subset_supportEquiv f hY] at h1
  have h0 : restrictOnes Y f (fun _ => false) = f fun i => decide (i ∈ Y) := by
    simp [restrictOnes]
  rw [h0] at h1
  cases hf1 : f x <;> cases hf2 : f (fun i => decide (i ∈ Y)) <;> simp_all [bitVal]

/-- Increasing `Y` does not increase the number of live monomials ([McGuire2026], Section 4). -/
private theorem card_liveMonomials_mono_Y (f : BooleanFunction n) {Y Y' : Block n}
    (hYY' : Y ⊆ Y') (ℱ : Finset (Block n)) :
    #(liveMonomials f Y' ℱ) ≤ #(liveMonomials f Y ℱ) := by
  have hsub : liveMonomials f Y' ℱ ⊆ (liveMonomials f Y ℱ).image (· \ Y') := by
    intro T hT
    obtain ⟨hTsupp, hTℱ⟩ := Finset.mem_filter.mp hT
    have hcomp : (fun z => bitVal ℝ (restrictOnes Y' f z)) =
        restrictOnes Y' (fun z => bitVal ℝ (restrictOnes Y f z)) := by
      funext z
      exact congrArg (bitVal ℝ) (congrFun (restrictOnes_restrictOnes_of_subset f hYY').symm z)
    rw [hcomp] at hTsupp
    obtain ⟨S, hSsupp, hST⟩ := Finset.mem_image.mp
      (nonemptyMonomialSupport_restrictOnes_subset_image Y' _ hTsupp)
    refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSsupp, fun F hF hFsub => ?_⟩, hST⟩
    apply hTℱ F hF
    refine hFsub.trans (Finset.union_subset (hYY'.trans Finset.subset_union_left) ?_)
    intro i hi
    by_cases hiY' : i ∈ Y'
    · exact Finset.mem_union_left _ hiY'
    · exact Finset.mem_union_right _ (hST ▸ Finset.mem_sdiff.mpr ⟨hi, hiY'⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- One step inside a round ([McGuire2026], Section 4): if `liveMonomials f Y ℱ` is nonempty,
Lemma 2 produces a nonempty block `B` disjoint from `Y`, witnessed as `B = K \ Y` for some
`K ∈ 𝒟_{≤ t}(𝓜(f))`, that kills at least a `1 / (2b)` fraction of live monomials. -/
private theorem exists_round_step (f : BooleanFunction n) (Y : Block n) (ℱ : Finset (Block n))
    (hL : (liveMonomials f Y ℱ).Nonempty) :
    let b := fractionalMonotoneBlockSensitivity f
    let t := Nat.ceil (24 * b * Real.log (16 * (sparsity f : ℝ)))
    ∃ (B K : Block n),
      B.Nonempty ∧
      Disjoint B Y ∧
      K ∈ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) ∧
      B = K \ Y ∧
      (#(liveMonomials f Y (insert B ℱ)) : ℝ) ≤ (1 - (2 * b)⁻¹) * (#(liveMonomials f Y ℱ) : ℝ) ∧
      #(liveMonomials f Y (insert B ℱ)) < #(liveMonomials f Y ℱ) := by
  classical
  intro b t
  set fY := restrictOnes Y f
  set L := liveMonomials f Y ℱ
  have hfY_nc : ∃ x y, fY x ≠ fY y := by
    by_contra hconst
    push Not at hconst
    have h0 := (sparsity_eq_zero_iff fY).mpr hconst
    obtain ⟨S, hS⟩ := hL
    have hSsupp := (Finset.mem_filter.mp hS).1
    have hpos : 0 < sparsity fY := Finset.card_pos.mpr ⟨S, hSsupp⟩
    omega
  have hb'_ge : 1 ≤ fractionalMonotoneBlockSensitivity fY :=
    one_le_fractionalMonotoneBlockSensitivity_of_nonconst hfY_nc
  have hb'_le : fractionalMonotoneBlockSensitivity fY ≤ b :=
    fractionalMonotoneBlockSensitivity_restrictOnes_le Y f
  have hb1 : 1 ≤ b := hb'_ge.trans hb'_le
  have hs'_pos : 0 < sparsity fY := by
    obtain ⟨S, hS⟩ := hL
    exact Finset.card_pos.mpr ⟨S, (Finset.mem_filter.mp hS).1⟩
  have hs'_le : sparsity fY ≤ sparsity f :=
    monomialSparsity_restrictOnes_le Y fun x => bitVal ℝ (f x)
  have ht'_le : Nat.ceil (24 * fractionalMonotoneBlockSensitivity fY *
      Real.log (16 * (sparsity fY : ℝ))) ≤ t := by
    refine Nat.ceil_mono ?_
    have hs'_r : (0 : ℝ) < 16 * (sparsity fY : ℝ) := by positivity
    have hlog_le : Real.log (16 * (sparsity fY : ℝ)) ≤ Real.log (16 * (sparsity f : ℝ)) :=
      Real.log_le_log hs'_r (by
        have : (sparsity fY : ℝ) ≤ (sparsity f : ℝ) := by exact_mod_cast hs'_le
        linarith)
    have hlog_nn : 0 ≤ Real.log (16 * (sparsity fY : ℝ)) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ (sparsity fY : ℝ) := by exact_mod_cast hs'_pos
        linarith)
    nlinarith
  let μ : PMF (Block n) := Probability.PMF.uniformOfFinset L hL
  have hμsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (fY x) := by
    intro S hS
    rw [Probability.PMF.mem_support_uniformOfFinset_iff] at hS
    exact (Finset.mem_filter.mp hS).1
  obtain ⟨B, hBdiff', hBprob⟩ := exists_popular_diff hfY_nc hμsupp
  have hBdiff : B ∈ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (fY x)) :=
    diffFamilyLe_mono ht'_le _ hBdiff'
  have hBne : B.Nonempty := nonempty_of_mem_diffFamilyLe hBdiff
  have hBdisj : Disjoint B Y := by
    obtain ⟨i, -, hBi⟩ := mem_diffFamilyLe_iff.mp hBdiff
    obtain ⟨-, T₀, T, hT₀, -, rfl⟩ := mem_diffFamily_iff.mp hBi
    have hT₀' : T₀ ∈ nonemptyMonomialSupport (restrictOnes Y fun x => bitVal ℝ (f x)) := hT₀
    exact (disjoint_of_mem_nonemptyMonomialSupport_restrictOnes hT₀').mono_left Finset.sdiff_subset
  have hsupp_sub :
      nonemptyMonomialSupport (fun x => bitVal ℝ (fY x)) ⊆
        (nonemptyMonomialSupport fun x => bitVal ℝ (f x)).image (· \ Y) :=
    nonemptyMonomialSupport_restrictOnes_subset_image Y fun x => bitVal ℝ (f x)
  obtain ⟨K, hKmem, hBK⟩ := exists_mem_diffFamilyLe_sdiff_eq hsupp_sub hBdiff
  have hLpos : (0 : ℝ) < (#L : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL
  have hprob_eq : (μ.toOuterMeasure {S : Block n | B ⊆ S}).toReal =
      (#(L.filter fun S => B ⊆ S) : ℝ) / (#L : ℝ) := by
    simpa only [Set.mem_ofPred_eq] using
      Probability.PMF.toOuterMeasure_uniformOfFinset_toReal L hL {S : Block n | B ⊆ S}
  have hhit_ge : (2 * b)⁻¹ * (#L : ℝ) ≤ (#(L.filter fun S => B ⊆ S) : ℝ) := by
    have hinv : (2 * b)⁻¹ ≤ (2 * fractionalMonotoneBlockSensitivity fY)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have hdiv := hinv.trans (hBprob.trans_eq hprob_eq)
    rwa [le_div_iff₀ hLpos] at hdiv
  have hsub_ins : liveMonomials f Y (insert B ℱ) ⊆ L.filter (fun S => ¬ B ⊆ S) := by
    intro S hS
    obtain ⟨hSsupp, hSℱ⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSsupp, fun F hF =>
      hSℱ F (Finset.mem_insert_of_mem hF)⟩, fun hBS => ?_⟩
    exact hSℱ B (Finset.mem_insert_self B ℱ) (hBS.trans Finset.subset_union_right)
  have hcompl :
      (#(L.filter fun S => B ⊆ S) : ℝ) + (#(L.filter fun S => ¬ B ⊆ S) : ℝ) = (#L : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := L) (fun S => B ⊆ S)
  have hle_real : (#(liveMonomials f Y (insert B ℱ)) : ℝ) ≤ (1 - (2 * b)⁻¹) * (#L : ℝ) := by
    have hle_filt : (#(liveMonomials f Y (insert B ℱ)) : ℝ) ≤
        (#(L.filter fun S => ¬ B ⊆ S) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_ins
    linarith
  have hlt_nat : #(liveMonomials f Y (insert B ℱ)) < #L := by
    have hpinv : (0 : ℝ) < (2 * b)⁻¹ := by positivity
    have hlt_r : (#(liveMonomials f Y (insert B ℱ)) : ℝ) < (#L : ℝ) := by nlinarith
    exact_mod_cast hlt_r
  exact ⟨B, K, hBne, hBdisj, hKmem, hBK, hle_real, hlt_nat⟩

/-- Full round block-list construction ([McGuire2026], Section 4): builds `Bs = [B₁, …, B_N]` with
pairwise distinct witnesses `Ks` in `𝒟_{≤ t}(𝓜(f))` (so `N ≤ s (s + 1)^t`) until no live
monomials remain at `Y ∪ listUnion Bs`, and every prefix failure shrinks the live count by
`(1 - 1 / (2b))`. -/
private theorem exists_round_blocks (f : BooleanFunction n) (ℱ : Finset (Block n)) :
    let b := fractionalMonotoneBlockSensitivity f
    let t := Nat.ceil (24 * b * Real.log (16 * (sparsity f : ℝ)))
    ∀ (Y : Block n), (liveMonomials f Y ℱ).Nonempty →
      ∃ (Bs Ks : List (Block n)),
        Bs ≠ [] ∧
        Ks.length = Bs.length ∧
        Ks.Nodup ∧
        (∀ K ∈ Ks, K ∈ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) ∧ ¬ K ⊆ Y) ∧
        liveMonomials f (Y ∪ listUnion Bs) ℱ = ∅ ∧
        ∀ (j : ℕ) (hj : j < Bs.length),
          let Yj := Y ∪ listUnion (Bs.take j)
          (#(liveMonomials f Yj (insert Bs[j] ℱ)) : ℝ) ≤
            (1 - (2 * b)⁻¹) * (#(liveMonomials f Y ℱ) : ℝ) ∧
          #(liveMonomials f Yj (insert Bs[j] ℱ)) < #(liveMonomials f Y ℱ) := by
  intro b t Y
  induction hrem : n - #Y using Nat.strong_induction_on generalizing Y with
  | _ rem ih =>
    intro hL
    obtain ⟨B, K, hBne, hBdisj, hKmem, hBK, hdrop_r, hdrop_lt⟩ := exists_round_step f Y ℱ hL
    have hK_not_sub : ¬ K ⊆ Y := by
      intro hsub
      have h0 : B = ∅ := by rw [hBK, Finset.sdiff_eq_empty_iff_subset]; exact hsub
      exact hBne.ne_empty h0
    set Y' := Y ∪ B
    have hKY' : K ⊆ Y' := by
      intro i hi
      by_cases hiY : i ∈ Y
      · exact Finset.mem_union_left _ hiY
      · exact Finset.mem_union_right _ (hBK ▸ Finset.mem_sdiff.mpr ⟨hi, hiY⟩)
    by_cases hL' : (liveMonomials f Y' ℱ).Nonempty
    · have hcard_lt : #Y < #Y' := by
        rw [Finset.card_union_of_disjoint hBdisj.symm]
        have hBpos : 0 < #B := Finset.card_pos.mpr hBne
        omega
      have hcard_le : #Y' ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ Y'
      obtain ⟨Bs', Ks', hBs'ne, hlen', hnodup', hKs', hempty', hdrop'⟩ :=
        ih (n - #Y') (by omega) Y' rfl hL'
      have hKnotin : K ∉ Ks' := fun hmem => (hKs' K hmem).2 hKY'
      refine ⟨B :: Bs', K :: Ks', List.cons_ne_nil _ _, by simp [hlen'],
        List.nodup_cons.mpr ⟨hKnotin, hnodup'⟩, ?_, ?_, ?_⟩
      · intro K' hK'
        rcases List.mem_cons.mp hK' with rfl | hK'mem
        · exact ⟨hKmem, hK_not_sub⟩
        · exact ⟨(hKs' K' hK'mem).1,
            fun hsub => (hKs' K' hK'mem).2 (hsub.trans Finset.subset_union_left)⟩
      · simpa [listUnion_cons, Y', Finset.union_assoc] using hempty'
      · intro j hj
        cases j with
        | zero =>
          simpa [listUnion_nil] using And.intro hdrop_r hdrop_lt
        | succ j' =>
          have hj' : j' < Bs'.length := by simp at hj; omega
          have hmono : #(liveMonomials f Y' ℱ) ≤ #(liveMonomials f Y ℱ) :=
            card_liveMonomials_mono_Y f Finset.subset_union_left ℱ
          have h12b : 0 ≤ 1 - (2 * b)⁻¹ := by
            have hnc : ∃ x y, f x ≠ f y := by
              by_contra hconst
              push Not at hconst
              have h0 := (sparsity_eq_zero_iff f).mpr hconst
              have hle := monomialSparsity_restrictOnes_le Y fun x => bitVal ℝ (f x)
              obtain ⟨S, hS⟩ := hL
              have hpos : 0 < monomialSparsity (restrictOnes Y fun x => bitVal ℝ (f x)) :=
                Finset.card_pos.mpr ⟨S, (Finset.mem_filter.mp hS).1⟩
              change monomialSparsity (fun x => bitVal ℝ (f x)) = 0 at h0
              omega
            have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hnc
            have hinv : (2 * b)⁻¹ ≤ 1 / 2 := by
              rw [one_div]
              exact inv_anti₀ (by norm_num) (by linarith)
            linarith
          obtain ⟨hd_r, hd_lt⟩ := hdrop' j' hj'
          have hYj : Y ∪ listUnion ((B :: Bs').take (j' + 1)) = Y' ∪ listUnion (Bs'.take j') := by
            simp [listUnion_cons, Y', Finset.union_assoc]
          have hget : (B :: Bs')[j' + 1] = Bs'[j'] := rfl
          simp only [hYj, hget]
          refine ⟨hd_r.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hmono) h12b),
            hd_lt.trans_le hmono⟩
    · have hempty' : liveMonomials f Y' ℱ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL'
      refine ⟨[B], [K], List.cons_ne_nil _ _, rfl, List.nodup_singleton K, ?_, ?_, ?_⟩
      · intro K' hK'
        rw [List.mem_singleton.mp hK']
        exact ⟨hKmem, hK_not_sub⟩
      · simpa [listUnion, Y'] using hempty'
      · intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simpa [listUnion_nil] using And.intro hdrop_r hdrop_lt

/-- Recursive AND-decision tree construction by strong induction on the live-monomial count
`L = #(liveMonomials f Y ℱ)` ([McGuire2026], Section 4). -/
private theorem exists_andTree_of_liveMonomials (f : BooleanFunction n) (hnc : ∃ x y, f x ≠ f y) :
    let b := fractionalMonotoneBlockSensitivity f
    let s := sparsity f
    let t := Nat.ceil (24 * b * Real.log (16 * (s : ℝ)))
    let C := 1 + Nat.clog 2 (s * (s + 1) ^ t)
    ∀ (L : ℕ) (Y : Block n) (ℱ : Finset (Block n)),
      #(liveMonomials f Y ℱ) = L →
      ∃ tree : AndDecisionTree (Fin n) Bool,
        (∀ x : BitString n, Y ⊆ supportEquiv x → (∀ F ∈ ℱ, ¬ F ⊆ supportEquiv x) →
          tree.eval x = f x) ∧
        (tree.depth : ℝ) ≤ if L = 0 then 0 else (C : ℝ) * (1 + 2 * b * Real.log (L : ℝ)) := by
  classical
  intro b s t C L
  have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hnc
  have hbpos : 0 < b := by linarith
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro Y ℱ hL
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have hempty : liveMonomials f Y ℱ = ∅ := Finset.card_eq_zero.mp hL
      refine ⟨.leaf (f fun i => decide (i ∈ Y)), fun x hY hℱ => ?_, by simp⟩
      exact (eval_of_liveMonomials_eq_empty f hY hℱ hempty).symm
    · have hLne : (liveMonomials f Y ℱ).Nonempty := Finset.card_pos.mp (hL ▸ hLpos)
      obtain ⟨Bs, Ks, hBsne, hlen, hnodup, hKs, hempty, hdrop⟩ :=
        exists_round_blocks f ℱ Y hLne
      have hBs_le : Bs.length ≤ s * (s + 1) ^ t := by
        have hcard_eq : Bs.length = #Ks.toFinset := by
          rw [← hlen, List.toFinset_card_of_nodup hnodup]
        have hsub :
            Ks.toFinset ⊆ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) := by
          intro K hK
          exact (hKs K (List.mem_toFinset.mp hK)).1
        exact hcard_eq ▸ (Finset.card_le_card hsub).trans (card_diffFamilyLe_le t _)
      have hclog_le : Nat.clog 2 Bs.length ≤ Nat.clog 2 (s * (s + 1) ^ t) :=
        Nat.clog_mono_right 2 hBs_le
      have hLlog_nn : 0 ≤ Real.log (L : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hLpos)
      let D : ℕ := Nat.floor ((C : ℝ) * (2 * b * Real.log (L : ℝ)))
      have hD_le : (D : ℝ) ≤ (C : ℝ) * (2 * b * Real.log (L : ℝ)) :=
        Nat.floor_le (by positivity)
      let onFail (Y' B' : Block n) : AndDecisionTree (Fin n) Bool :=
        if h : #(liveMonomials f Y' (insert B' ℱ)) < L then
          Classical.choose (ih _ h Y' (insert B' ℱ) rfl)
        else
          .leaf false
      have honFail_spec (Y' B' : Block n) (hlt : #(liveMonomials f Y' (insert B' ℱ)) < L) :
          (∀ x : BitString n, Y' ⊆ supportEquiv x → (∀ F ∈ insert B' ℱ, ¬ F ⊆ supportEquiv x) →
            (onFail Y' B').eval x = f x) ∧
          ((onFail Y' B').depth : ℝ) ≤
            if #(liveMonomials f Y' (insert B' ℱ)) = 0 then 0
            else (C : ℝ) * (1 + 2 * b * Real.log (#(liveMonomials f Y' (insert B' ℱ)) : ℝ)) := by
        have htree : onFail Y' B' = Classical.choose (ih _ hlt Y' (insert B' ℱ) rfl) := by
          unfold onFail
          exact dite_eq_left hlt
        rw [htree]
        exact Classical.choose_spec (ih _ hlt Y' (insert B' ℱ) rfl)
      have honFail_depth (j : ℕ) (hj : j < Bs.length) :
          (onFail (Y ∪ listUnion (Bs.take j)) Bs[j]).depth ≤ D := by
        obtain ⟨hd_r, hd_lt⟩ := hdrop j hj
        rw [hL] at hd_r hd_lt
        have hsub_le := (honFail_spec (Y ∪ listUnion (Bs.take j)) Bs[j] hd_lt).2
        refine Nat.le_floor ?_
        rcases Nat.eq_zero_or_pos
            #(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) with hL'0 | hL'pos
        · simp only [hL'0, ↓reduceIte] at hsub_le
          have hnn : (0 : ℝ) ≤ (C : ℝ) * (2 * b * Real.log (L : ℝ)) := by positivity
          exact hsub_le.trans hnn
        · simp only [Nat.ne_of_gt hL'pos, ↓reduceIte] at hsub_le
          have h12b_pos : (0 : ℝ) < 1 - (2 * b)⁻¹ := by
            have : (2 * b)⁻¹ ≤ 1 / 2 := by
              rw [one_div]
              exact inv_anti₀ (by norm_num) (by linarith)
            linarith
          have hL'_pos_r :
              (0 : ℝ) < (#(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) : ℝ) := by
            exact_mod_cast hL'pos
          have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
          have hlog_step :
              Real.log (#(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) : ℝ) ≤
                -(2 * b)⁻¹ + Real.log (L : ℝ) := by
            calc Real.log (#(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) : ℝ)
                ≤ Real.log ((1 - (2 * b)⁻¹) * (L : ℝ)) := Real.log_le_log hL'_pos_r hd_r
              _ = Real.log (1 - (2 * b)⁻¹) + Real.log (L : ℝ) :=
                  Real.log_mul h12b_pos.ne' hL_pos_r.ne'
              _ ≤ ((1 - (2 * b)⁻¹) - 1) + Real.log (L : ℝ) := by
                  linarith [Real.log_le_sub_one_of_pos h12b_pos]
              _ = -(2 * b)⁻¹ + Real.log (L : ℝ) := by ring
          have hmul_step :
              1 + 2 * b *
                Real.log (#(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) : ℝ) ≤
                2 * b * Real.log (L : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hlog_step (by positivity : (0 : ℝ) ≤ 2 * b)
            have hcancel : 2 * b * -(2 * b)⁻¹ = -1 := by field_simp [hbpos.ne']
            linarith
          exact hsub_le.trans (mul_le_mul_of_nonneg_left hmul_step (Nat.cast_nonneg C))
      let tree : AndDecisionTree (Fin n) Bool :=
        .node (Y ∪ listUnion Bs)
          (binarySearchPrefix Y Bs onFail)
          (.leaf (f fun i => decide (i ∈ Y ∪ listUnion Bs)))
      refine ⟨tree, ?_, ?_⟩
      · intro x hY hℱ
        simp only [tree, eval_node]
        cases hq : andOn (Y ∪ listUnion Bs) x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ Y ∪ listUnion Bs ⊆ supportEquiv x := by
            rw [← andOn_eq_true_iff_subset_supportEquiv, hq]
            decide
          refine eval_binarySearchPrefix (f x) x onFail Bs Y hBsne hY hnot fun j hj hpre hfail => ?_
          obtain ⟨-, hd_lt⟩ := hdrop j hj
          rw [hL] at hd_lt
          refine (honFail_spec (Y ∪ listUnion (Bs.take j)) Bs[j] hd_lt).1 x hpre fun F hF => ?_
          rcases Finset.mem_insert.mp hF with rfl | hFold
          · exact hfail
          · exact hℱ F hFold
        · simp only [↓reduceIte, eval_leaf]
          have hYN : Y ∪ listUnion Bs ⊆ supportEquiv x :=
            (andOn_eq_true_iff_subset_supportEquiv _ _).mp hq
          exact (eval_of_liveMonomials_eq_empty f hYN hℱ hempty).symm
      · simp only [Nat.ne_of_gt hLpos, ↓reduceIte]
        have hd_nat : tree.depth ≤ C + D := by
          simp only [tree, depth_node, depth_leaf]
          have hbs := depth_binarySearchPrefix_le D onFail Bs Y hBsne honFail_depth
          omega
        have hd_r : (tree.depth : ℝ) ≤ (C : ℝ) + (D : ℝ) := by exact_mod_cast hd_nat
        linarith

end RoundConstruction

section MainTheorems

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem clog_two_le_logb_add_one {M : ℕ} (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
  rcases Nat.eq_or_lt_of_le hM with rfl | hM2
  · simp
  · have hpos : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by norm_num) hM2
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M := by
      by_contra hle
      have hle' : M ≤ 2 ^ (Nat.clog 2 M - 1) := not_lt.mp hle
      have hc := Nat.clog_le_of_le_pow hle'
      omega
    have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 M - 1)) < (M : ℝ) := by exact_mod_cast hlt
    have hlog : ((Nat.clog 2 M - 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hM),
        Real.rpow_natCast]
      exact hlt_r
    rw [Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

/-- **McGuire Theorem 2** ([McGuire2026], Section 4): for every Boolean function
`f : BooleanFunction n`, its deterministic AND-decision tree complexity satisfies the
dimension-free bound
`DT_∧(f) ≤ 300 · FMBS(f)² · (log₂(spar(f) + 2))³`. -/
theorem complexity_le_of_fmbs_sparsity {n : ℕ} (f : BooleanFunction n) :
    (complexity f : ℝ) ≤
      300 * (fractionalMonotoneBlockSensitivity f) ^ 2 *
        (Real.logb 2 ((sparsity f : ℝ) + 2)) ^ 3 := by
  by_cases hconst : ∀ x y : BitString n, f x = f y
  · have h0 : complexity f = 0 :=
      complexity_eq_zero_of_const ⟨f (fun _ => false), fun x => hconst x _⟩
    rw [h0, Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.logb 2 ((sparsity f : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (sparsity f)])
    positivity
  · push Not at hconst
    set b := fractionalMonotoneBlockSensitivity f
    set s := sparsity f
    set t := Nat.ceil (24 * b * Real.log (16 * (s : ℝ)))
    set C := 1 + Nat.clog 2 (s * (s + 1) ^ t)
    set L := Real.logb 2 ((s : ℝ) + 2)
    have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hconst
    have hs1 : 1 ≤ s := by
      by_contra h0
      have h0' : s = 0 := by omega
      obtain ⟨x, y, hxy⟩ := hconst
      exact hxy ((sparsity_eq_zero_iff f).mp h0' x y)
    have hL1 : 1 ≤ L := by
      rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        linarith)
    have hlog_le_logb (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
      have hlogb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
      have hmul : Real.log x = Real.logb 2 x * Real.log 2 := by
        rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      nlinarith [log_two_le_one]
    have h16s : Real.log (16 * (s : ℝ)) ≤ 4 * L := by
      have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hpow : 16 * (s : ℝ) ≤ ((s : ℝ) + 2) ^ (4 : ℕ) := by
        have hcube : (27 : ℝ) ≤ ((s : ℝ) + 2) ^ (3 : ℕ) := by
          calc (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ ((s : ℝ) + 2) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        rw [pow_succ]
        nlinarith
      calc Real.log (16 * (s : ℝ))
          ≤ Real.log (((s : ℝ) + 2) ^ (4 : ℕ)) := Real.log_le_log (by positivity) hpow
        _ = 4 * Real.log ((s : ℝ) + 2) := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * L := by linarith [hlog_le_logb ((s : ℝ) + 2) (by linarith)]
    have ht_le : (t : ℝ) ≤ 97 * b * L := by
      have hceil : (t : ℝ) < 24 * b * Real.log (16 * (s : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by
          have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          have : 0 ≤ Real.log (16 * (s : ℝ)) := Real.log_nonneg (by linarith)
          positivity)
      nlinarith
    have hM_pos : 1 ≤ s * (s + 1) ^ t := Nat.mul_pos hs1 (Nat.pow_pos (Nat.succ_pos s))
    have hC_le : (C : ℝ) ≤ 100 * b * L ^ 2 := by
      have hM_le : ((s * (s + 1) ^ t : ℕ) : ℝ) ≤ ((s : ℝ) + 2) ^ (t + 1) := by
        have hnat : s * (s + 1) ^ t ≤ (s + 2) ^ (t + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) t)
        exact_mod_cast hnat
      have hlogM : Real.logb 2 ((s * (s + 1) ^ t : ℕ) : ℝ) ≤ ((t : ℝ) + 1) * L := by
        calc Real.logb 2 ((s * (s + 1) ^ t : ℕ) : ℝ)
            ≤ Real.logb 2 (((s : ℝ) + 2) ^ (t + 1)) :=
              Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hM_pos) hM_le
          _ = ((t : ℝ) + 1) * L := by rw [Real.logb_pow, Nat.cast_add, Nat.cast_one]
      have hclog := clog_two_le_logb_add_one hM_pos
      have hCeq : (C : ℝ) = 1 + (Nat.clog 2 (s * (s + 1) ^ t) : ℝ) := by
        simp [C]
      nlinarith
    have hrounds_le : 1 + 2 * b * Real.log (s : ℝ) ≤ 3 * b * L := by
      have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hlogs : Real.log (s : ℝ) ≤ L :=
        (Real.log_le_log (by positivity) (by linarith)).trans
          (hlog_le_logb ((s : ℝ) + 2) (by linarith))
      nlinarith
    have hL0 : #(liveMonomials f ∅ ∅) = s := by
      rw [liveMonomials_empty_empty]
      rfl
    obtain ⟨tree, htree_eval, htree_depth⟩ :=
      exists_andTree_of_liveMonomials f hconst s ∅ ∅ hL0
    have hcomp : tree.Computes f := fun x =>
      htree_eval x (Finset.empty_subset _) (fun _ hF => (Finset.notMem_empty _ hF).elim)
    have hdt_le : (complexity f : ℝ) ≤ (tree.depth : ℝ) := by
      exact_mod_cast complexity_le_of_computes hcomp
    simp only [Nat.ne_of_gt hs1, ↓reduceIte] at htree_depth
    have hC_nn : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
    have h1_nn : 0 ≤ 1 + 2 * b * Real.log (s : ℝ) := by
      have : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs1)
      positivity
    calc (complexity f : ℝ)
        ≤ (C : ℝ) * (1 + 2 * b * Real.log (s : ℝ)) := hdt_le.trans htree_depth
      _ ≤ (100 * b * L ^ 2) * (3 * b * L) := mul_le_mul hC_le hrounds_le h1_nn (by positivity)
      _ = 300 * b ^ 2 * L ^ 3 := by ring

/-- **McGuire Theorem 1 (real `log₂` form)** ([McGuire2026], Theorem 1, proving
[KnopLovettMcGuireYuan2021b, Conjecture 6.1]): for any finite domain `ι` and any Boolean function
`f : (ι → Bool) → Bool`,
`DT_∧(f) ≤ 43200 · (log₂(spar(f) + 2))⁷`, with no dependence on `|ι|`. -/
theorem complexity_le_log_pow_seven_sparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (complexity f : ℝ) ≤
      43200 * (Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2)) ^ 7 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let fFin : BooleanFunction (Fintype.card ι) := fun y => f (y ∘ e)
  have hcomp_eq : complexity f = complexity fFin := by
    have h := complexity_comp_equiv e fFin
    have hfeq : (fun x => fFin (x ∘ e.symm)) = f := by
      funext x
      simp only [fFin, Function.comp_def, Equiv.symm_apply_apply]
    rw [hfeq] at h
    exact h
  have hspar_eq : monomialSparsity (fun x => bitVal ℝ (f x)) = sparsity fFin := by
    have h := monomialSparsity_comp_equiv e (fun y => bitVal ℝ (fFin y))
    have hfeq : (fun x => bitVal ℝ (fFin (x ∘ e.symm))) = fun x => bitVal ℝ (f x) := by
      funext x
      simp only [fFin, Function.comp_def, Equiv.symm_apply_apply]
    rw [hfeq] at h
    exact h
  rw [hcomp_eq, hspar_eq]
  set s := sparsity fFin
  set L := Real.logb 2 ((s : ℝ) + 2)
  have hL1 : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hnatlog_le : (Nat.log 2 s : ℝ) ≤ L := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · simp only [hs0, Nat.log_zero_right, Nat.cast_zero]
      linarith
    · rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity),
        Real.rpow_natCast]
      have hpow : (2 : ℝ) ^ Nat.log 2 s ≤ (s : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hspos.ne'
      linarith
  have hfmbs : fractionalMonotoneBlockSensitivity fFin ≤ 12 * L ^ 2 := by
    have h3 := fractionalMonotoneBlockSensitivity_le_log_sq_sparsity fFin
    have hsq : (Nat.log 2 s : ℝ) ^ 2 ≤ L ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 s)]
    nlinarith
  have hfmbs_nn : 0 ≤ fractionalMonotoneBlockSensitivity fFin :=
    fractionalMonotoneBlockSensitivity_nonneg fFin
  have hsq_fmbs : (fractionalMonotoneBlockSensitivity fFin) ^ 2 ≤ (12 * L ^ 2) ^ 2 := by
    nlinarith
  calc (complexity fFin : ℝ)
      ≤ 300 * (fractionalMonotoneBlockSensitivity fFin) ^ 2 * L ^ 3 :=
        complexity_le_of_fmbs_sparsity fFin
    _ ≤ 300 * (12 * L ^ 2) ^ 2 * L ^ 3 := by
        have hL3 : 0 ≤ L ^ 3 := by positivity
        nlinarith
    _ = 43200 * L ^ 7 := by ring

/-- **McGuire Theorem 1 (`Nat.log` form)** ([McGuire2026], Theorem 1, proving
[KnopLovettMcGuireYuan2021b, Conjecture 6.1]): for any finite domain `ι` and any Boolean function
`f : (ι → Bool) → Bool`,
`DT_∧(f) ≤ 5529600 · (⌊log₂ spar(f)⌋ + 1)⁷`, with no dependence on `|ι|`. -/
theorem complexity_le_natLog_pow_seven_sparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    complexity f ≤
      5529600 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7 := by
  set s := monomialSparsity fun x => bitVal ℝ (f x)
  have hlog_le : Real.logb 2 ((s : ℝ) + 2) ≤ 2 * ((Nat.log 2 s + 1 : ℕ) : ℝ) := by
    have hpow : (s : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * (Nat.log 2 s + 1)) := by
      have h1 : s + 2 ≤ 2 ^ (Nat.log 2 s + 2) := by
        rcases Nat.eq_zero_or_pos s with hs0 | hspos
        · simp [hs0]
        · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
          have hpow1 : 2 ≤ 2 ^ (Nat.log 2 s + 1) := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_pos _)
          rw [pow_succ]
          omega
      have h2 : 2 ^ (Nat.log 2 s + 2) ≤ 2 ^ (2 * (Nat.log 2 s + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1.trans h2
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    have hexp : (2 : ℝ) * ((Nat.log 2 s + 1 : ℕ) : ℝ) = ((2 * (Nat.log 2 s + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
    exact hpow
  have hlog_nn : 0 ≤ Real.logb 2 ((s : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hreal : (complexity f : ℝ) ≤
      ((5529600 * (Nat.log 2 s + 1) ^ 7 : ℕ) : ℝ) := by
    calc (complexity f : ℝ)
        ≤ 43200 * (Real.logb 2 ((s : ℝ) + 2)) ^ 7 := complexity_le_log_pow_seven_sparsity f
      _ ≤ 43200 * (2 * ((Nat.log 2 s + 1 : ℕ) : ℝ)) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 7) (by norm_num)
      _ = ((5529600 * (Nat.log 2 s + 1) ^ 7 : ℕ) : ℝ) := by
          push_cast
          ring
  exact_mod_cast hreal

/-- **Quasipolynomial monomial `ℓ₁`-norm bound (`Nat.log` form)** ([McGuire2026], Section 2):
every Boolean function `f : (ι → Bool) → Bool` has
`‖f‖₁ ≤ 3 ^ (5529600 · (⌊log₂ spar(f)⌋ + 1)⁷)`. -/
theorem monomialL1Norm_le_three_pow_natLog_pow_seven_sparsity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    monomialL1Norm (fun x => bitVal ℝ (f x)) ≤
      (3 : ℝ) ^ (5529600 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7) :=
  (monomialL1Norm_le_three_pow_complexity f).trans
    (pow_le_pow_right₀ (by norm_num) (complexity_le_natLog_pow_seven_sparsity f))

/-- **Quasipolynomial monomial `ℓ₁`-norm bound (real `log₂` form)** ([McGuire2026], Section 2):
every Boolean function `f : (ι → Bool) → Bool` has
`‖f‖₁ ≤ 3 ^ (43200 · (log₂(spar(f) + 2))⁷)`. -/
theorem monomialL1Norm_le_three_rpow_log_pow_seven_sparsity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    monomialL1Norm (fun x => bitVal ℝ (f x)) ≤
      (3 : ℝ) ^
        (43200 * (Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2)) ^ 7) := by
  calc monomialL1Norm (fun x => bitVal ℝ (f x))
      ≤ (3 : ℝ) ^ complexity f := monomialL1Norm_le_three_pow_complexity f
    _ = (3 : ℝ) ^ (complexity f : ℝ) := (Real.rpow_natCast 3 (complexity f)).symm
    _ ≤ (3 : ℝ) ^
          (43200 * (Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2)) ^ 7) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (complexity_le_log_pow_seven_sparsity f)

/-- Converse quadratic bound relating `FMBS(f)` and `DT_∧(f)` (combining [McGuire2026], Theorem 3
with `spar(f) ≤ 3 ^ DT_∧(f) ≤ 2 ^ (2 · DT_∧(f))`):
`FMBS(f) ≤ 32 · DT_∧(f)² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_andDecisionTree_sq {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ 32 * (complexity f : ℝ) ^ 2 + 4 := by
  have hs_le : sparsity f ≤ 2 ^ (2 * complexity f) :=
    (monomialSparsity_le_three_pow_complexity f).trans <|
      (Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) (complexity f)).trans_eq <| by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hlog : Nat.log 2 (sparsity f) ≤ 2 * complexity f :=
    (Nat.log_mono_right hs_le).trans_eq (Nat.log_pow (by norm_num) _)
  have hlog_r : (Nat.log 2 (sparsity f) : ℝ) ≤ 2 * (complexity f : ℝ) := by
    exact_mod_cast hlog
  have hsq : (Nat.log 2 (sparsity f) : ℝ) ^ 2 ≤ (2 * (complexity f : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (sparsity f))]
  have hfmbs := fractionalMonotoneBlockSensitivity_le_log_sq_sparsity f
  linarith

end MainTheorems

end Cslib.AndDecisionTree
